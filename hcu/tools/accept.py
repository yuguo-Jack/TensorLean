"""Build, test, regenerate and independently replay the selected offline profiles."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from hcu_verify import kernels, pipeline  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--deepgemm",
        action="store_true",
        help="also interpret and replay the public gfx938 fixture",
    )
    parser.add_argument(
        "--attention",
        action="store_true",
        help="also replay the archived FlashAttention, exchange, dot and main proofs",
    )
    parser.add_argument(
        "--upstream",
        action="store_true",
        help="also check the pinned NV inventory and KernelSpec adapters",
    )
    parser.add_argument(
        "--out",
        type=Path,
        help="new evidence directory (default: fresh directory under hygon_tmp)",
    )
    parser.add_argument(
        "--attention-isa",
        type=Path,
        help="also bind the main proofs to private main-*.asm disassemblies",
    )
    parser.add_argument("--wide-dot", action="store_true", help="also bind the D128 causal dot")
    parser.add_argument("--dot-root", type=Path,
                        help="add the private dense dot kernel to --attention-isa")
    parser.add_argument("--contiguous", type=Path,
                        help="verify the interior and data flow of the public gfx938 W16A16 CO")
    args = parser.parse_args()
    if args.wide_dot and args.dot_root is None:
        parser.error("--wide-dot needs --dot-root")
    if args.dot_root is not None and args.attention_isa is None:
        parser.error("--dot-root needs --attention-isa")
    if args.attention_isa is not None:
        args.attention = True
    if args.out:
        target = args.out.resolve()
        target.mkdir(parents=True)
    else:
        parent = ROOT / "hygon_tmp"
        parent.mkdir(exist_ok=True)
        target = Path(tempfile.mkdtemp(prefix="accept-", dir=parent))

    def call(*command):
        subprocess.run(command, cwd=ROOT, check=True)

    call("lake", "build")
    call(
        sys.executable, "-X", "utf8", "-m", "unittest", "discover", "-s", "tests", "-v"
    )
    results = {}
    for name in ("copy33", "pingpong", "tile"):
        image = bytes.fromhex(
            (ROOT / "tests" / (name + ".hex")).read_text(encoding="ascii")
        )
        run = target / name
        if name == "copy33":
            against = (image, "copy_words", 33, 64)
            pipeline.start(run, *against)
            report = pipeline.verify(run)
            again = pipeline.verify(run, against=against)
        else:
            report = kernels.verify(run, name, image)
            again = kernels.verify(run, name, image, replay=True)
        if report != again or report["status"] != "proved_in_model":
            raise SystemExit("failed replay: " + name)
        results[name] = report
    if args.deepgemm:
        from deepgemm import reproduce
        from examples.protocol.check import archived as protocol
        from hcu_verify.dispatch import verify
        from hcu_verify.round_bounds import archived

        results["deepgemm"] = reproduce(target / "deepgemm")
        results["dispatch"] = verify(target / "dispatch")
        if results["dispatch"] != verify(target / "dispatch", replay=True):
            raise SystemExit("dispatch replay mismatch")
        from examples.mmac import arithmetic, halves, order
        from hcu_verify import layout, spill

        spill_result = spill.archived(target / "spill")

        layout_result = layout.verify()

        numeric = archived()
        capture = arithmetic.archive()
        single = arithmetic.replay(capture)
        single["results_sha256"] = sha256(capture).hexdigest()
        single["order"] = order.replay(order.recorded())
        single["split"] = halves.replay(*halves.recorded())
        single["scope"] = "single-instruction finite samples, not an ISA bound"
        print("grouped rounding", numeric["mismatches"])
    if args.upstream:
        call(sys.executable, "-X", "utf8", "tools/inventory.py")
        call(sys.executable, "-X", "utf8", "tools/integrate.py")
    if args.contiguous is not None:
        from examples.protocol import bindex_check
        from hcu_verify import contiguous, contiguous_observations

        cases = ROOT / "examples/contiguous"
        results["contiguous_device_archive"] = contiguous_observations.replay(cases)
        results["contiguous_device_archive"]["b_index"] = bindex_check.archive(ROOT / "tests")
        labels = json.loads((cases / "switch128.json").read_bytes()) if args.upstream else None
        results["contiguous"] = contiguous.verify(args.contiguous.read_bytes(), upstream=args.upstream,
                                                  layout=labels)
        if results["contiguous"] != contiguous.verify(args.contiguous.read_bytes(), upstream=args.upstream,
                                                       layout=labels):
            raise SystemExit("contiguous replay mismatch")
        if args.upstream:
            report = results["contiguous"]["routing"]
            if report["conflicting_rows"] != list(range(128, 256)):
                raise SystemExit("expected active-row counterexample missing")
            counts = results["contiguous"]["layout_tolerance"]
            if (counts["failing_elements"], counts["active_elements"], counts["padded_elements"]) != (
                    128*4096, 256*4096, 0):
                raise SystemExit("incorrect conditional diagnostic footprint")
            scaled = counts["nonunit_scales"]
            tag = results["contiguous_device_archive"]["scale_switch"]
            first = scaled["first"]
            if not (scaled["exists_for_every_initial_memory"] and scaled["padded_exact_zero"]
                    and scaled["outside_row_band"] == tag["wrong_row"] == 128*4096
                    and [first["row"], first["column"]] == tag["first"]
                    and first["selected"] == dict(center=tag["first_value"], radius=3800)
                    and first["reference"] == dict(center=tag["first_expected"], radius=125400)):
                raise SystemExit("scale-only diagnostic missing or inconsistent with gfx938 archive")
            byte_run = counts["finite_queue"]
            if not (byte_run["requests"] == 256*4096 and byte_run["exists_for_every_initial_memory"]
                    and byte_run["padded_exact_zero"] and results["contiguous"]["write_queue"]["byte_refinement"]):
                raise SystemExit("missing diagnostic byte-memory proof")
            print("REFUTED in projection: W16A16 switch at row 128", report["first"])
    if args.attention:
        from examples.attention.exchange import archived as exchange
        from examples.protocol.dense_check import archive as dense_stream
        from hcu_verify.attention_archive import verify as attention

        observations = exchange()
        results["attention"] = attention(target / "attention")
        if results["attention"] != attention(target / "attention", replay=True):
            raise SystemExit("attention replay mismatch")
        results["attention"]["exchange"] = observations
        results["attention"]["dense_stream_words"] = dense_stream(ROOT / "tests/dense-stream")
        if args.attention_isa is not None:
            from hcu_verify import attention_archive, main_isa

            fixture = json.loads(attention_archive.DATA.read_bytes())
            opts = dict(upstream=args.upstream, dot_root=args.dot_root, wide_dot=args.wide_dot)
            private = main_isa.with_words(args.attention_isa, fixture, **opts)
            if private != main_isa.with_words(args.attention_isa, fixture, **opts):
                raise SystemExit("private word replay mismatch")
            selected = private["store_cells"]["selected_score"]
            if not (selected["uses"] == dict(dq=64, dk=32, dv=32)
                    and selected["predicate_swap"] == 972 and selected["wrong_visible"] == [0, 64]
                    and selected["wrong_hidden"] == [0, 0]
                    and selected["nv_bound"] == bool(args.upstream and args.dot_root is not None)):
                raise SystemExit("missing mask-to-FMA connection or reversed selection")
            query = private["store_cells"]["query_mask"]
            panel = private["store_cells"]["query_panel"]
            if not (query["branches"] == [928, 2818] and query["vector_steps"] == 105
                    and query["trips"] == [2, 3] and query["slots"] == panel["slots"] == 64
                    and query["nv_visible"] == bool(args.upstream and args.dot_root is not None)
                    and query["diagonal_edit"] == 970 and panel["lds_edit"] == 896
                    and panel["issues"] == 8 and panel["consumers"] == ["QK", "dP"]):
                raise SystemExit("missing dQ visibility, B read or mutation checks")
            mask = private["store_cells"]["kv_mask"]
            if not (mask["vector_steps"] == 63 and mask["distances"] == 192
                    and mask["lane_edit"] == 794
                    and mask["nv_visible"] == bool(args.upstream and args.dot_root is not None)
                    and mask["diagonal_edit"] == 1196 and mask["branches"] == [1185,3087]):
                raise SystemExit("missing dK/dV visibility projection or diagonal edit")
            score = private["store_cells"]["logit_path"]
            if not (score["move_edits"] == [942,1266] and score["conditional_mask"]
                    and score["bypass"] == 928 and score["dq_join"] == 1034
                    and score["nv_error_terms"] == bool(args.upstream and args.dot_root is not None)):
                raise SystemExit("missing score origins, masked branch or move edits")
            direct = private["store_cells"]["direct_gradient"]
            if not (direct["issues"] == 8 and direct["products"] == 128 and direct["register_stream"]
                    and direct["nv_error_terms"] == bool(args.upstream and args.dot_root is not None)):
                raise SystemExit("missing dP product stream or gradient error terms")
            gain = private["store_cells"]["backward_gain"]
            if not (gain["offset"] == 0xdc and gain["edited_offset"] == 0xd8 and gain["same_graph"]
                    and gain["nv_score_bound"] == bool(args.upstream and args.dot_root is not None)
                    and results["attention"]["observed_abi"]["gain_words_observed"]):
                raise SystemExit("missing backward gain provenance, launch evidence or offset fault")
            if args.upstream and args.dot_root is not None:
                norm = private["store_cells"]["causal_lse"]["normalization"]
                fault = norm["offline_edit"]
                if not (norm["numerical_bridge"] and norm["source_if_null"] == 1536
                        and norm["exchange_xor"] == [32,16] and fault["same_graph"]
                        and fault["log_separation"] and (fault["first_sum"], fault["edited_sum"]) == (5,4)):
                    raise SystemExit("missing conditional causal LSE or exchange fault result")
            if args.wide_dot:
                consumers = private["store_cells"]["delta_consumers"]
                if not (consumers["checked_vm_history"] and consumers["every_transposed_half"]
                        and (consumers["query_slots"], consumers["kv_slots"]) == (64, 32)
                        and consumers["wrong_row_mutations"] == [1212, 1581]
                        and consumers["numerical_bridge"] == args.upstream
                        and consumers["local_bf16_after_redirect"] == ([0, 128] if args.upstream else None)):
                    raise SystemExit("missing dynamic delta consumer, numerical bridge or wrong-row fault")
                reverse = private["store_cells"]["kv_statistics"]
                if not (reverse["scheduled_writers"] and reverse["trips"] == [[3, 1], [2, 2]]
                        and reverse["same_graph_cross_head"] == 1387 and reverse["same_turn_statistics"]
                        and reverse["paired_users"] == 32 and reverse["adjacent_row_edit"] == [1300, 1331]
                        and reverse["second_visit"] == 1346
                        and reverse["adjacent_separation"] == args.upstream
                        and reverse["scheduled_probability"] == args.upstream):
                    raise SystemExit("missing dK/dV statistic prefetch or cross-head displacement fault")
                readers = private["store_cells"]["query_statistics"]
                if not (readers["scalar_replay"] and readers["scheduled_writers"]
                        and (readers["lse_rows"], readers["dot_rows"]) == (129,256)
                        and readers["wrong_row_if_pc651_offset_zero"] == 64):
                    raise SystemExit("missing dQ proof of row statistics or displacement fault")
                if not (readers["checked_waits_and_vcc"] and readers["bias_inputs"] == 64
                        and (readers["changed_sign_pc"], readers["changed_fma"]) == (706, 1035)
                        and readers["sign_separation"] == args.upstream
                        and readers["scheduled_probability"] == args.upstream):
                    raise SystemExit("missing dQ LSE propagation or sign fault")
            results["attention"]["private"] = private
    if args.upstream and args.deepgemm:
        bounds = target / "bounds"
        call(
            sys.executable,
            "-X",
            "utf8",
            "examples/masked/grid_bounds.py",
            "--out",
            str(bounds),
        )
    # The same generated statement may import different definitions after
    # an upgrade. Bind the receipt to the source of the checker as well.
    roots = ("Hcu", "hcu_verify", "tools") + (("integration",) if args.upstream else ())
    sources = [ROOT / name for name in ("Hcu.lean", "lean-toolchain", "lakefile.toml")]
    for folder in roots:
        sources.extend(
            path
            for path in (ROOT / folder).rglob("*")
            if path.suffix in (".lean", ".py")
        )
    sources.extend((ROOT / "examples/protocol/offsets.hip", ROOT / "tests/offsets.txt",
                    ROOT / "tests/test_preflight.py"))
    if args.attention:
        sources.extend(ROOT / "examples/protocol" / name
                       for name in ("check.py", "dense_check.py", "dense.hip", "dense.sh"))
        sources.extend(ROOT / "examples/attention" / name for name in ("abi.cpp", "abi.py"))
        sources.extend(ROOT / "tests" / name for name in
                       ("attention_launch.json", "attention_causal_launch.json"))
        sources.extend(ROOT / "tests/dense-stream" / name
                       for name in ("hip.asm", "gfx938.hex", "run.txt"))
    if args.attention or args.contiguous is not None:
        sources.extend(ROOT / "tests" / name for name in ("gfx938_protocol.json", "test_device_protocol.py"))
    if args.attention_isa is not None:
        sources.extend(ROOT / "tests" / name for name in
                       ("test_reconverge.py", "test_wide_pack.py", "kv_visit.txt"))
        sources.extend(ROOT / "examples/protocol" / name for name in ("kv_visit.hip", "kv_visit.sh"))
    if args.contiguous is not None:
        sources.extend(ROOT / "examples/protocol" / name
                       for name in ("rotate.hip", "rotate.sh", "quotient.hip", "quotient.sh",
                          "bindex.hip", "bindex.sh", "bindex_check.py"))
        sources.extend(ROOT / "tests" / name for name in ("test_bindex.py", "bindex.text.hex", "bindex.run.txt"))
        sources.extend([ROOT / "tests/contiguous.widths", ROOT / "tests/test_contiguous.py"])
        sources.extend(ROOT / "examples/contiguous" / name for name in
                       ("group_probe.cpp", "dispatch_probe.py", "scale_probe.py", "run.sh",
                        "direct.txt", "dispatch.json", "scales.json",
                        "switch128.json", "aligned.json"))
    if args.deepgemm:
        sources.extend(ROOT / "examples/masked" / name for name in ("run.cpp", "run.sh"))
        sources.extend((ROOT / "examples/layout/layout.hip", ROOT / "examples/mmac/order.py",
                        ROOT / "examples/mmac/halves.py", ROOT / "tests/mmac_halves.json",
                        ROOT / "tests/mmac_order.json", ROOT / "tests/test_mmac_order.py"))
        sources.extend(
            ROOT / "examples/mmac" / ("arithmetic." + ext)
            for ext in ("py", "cpp", "sh")
        )
    if args.deepgemm and args.upstream:
        sources.append(ROOT / "examples/masked/grid_bounds.py")
    manifest = {
        path.relative_to(ROOT).as_posix(): sha256(path.read_bytes()).hexdigest()
        for path in sources
    }
    receipt = {
        "checker_sha256": sha256(pipeline.encode(manifest)).hexdigest(),
        "profiles": results,
        "upstream_adapters": args.upstream,
        "scope": "offline only; no device execution or production certification",
    }
    if args.deepgemm:
        receipt["cancellation"] = numeric
        receipt["mmac_fp32"] = single
        receipt["spill"] = spill_result
        receipt["layout"] = layout_result
        receipt["protocol"] = protocol()
        if args.upstream:
            receipt["grid_bounds"] = {
                name: sha256((bounds / name).read_bytes()).hexdigest()
                for name in ("GridBounds.lean", "grid-bounds.txt")
            }
    dest = target / "acceptance.json"
    dest.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
    print("PASS: independent replay of", list(results), "Receipt:", dest)


if __name__ == "__main__":
    main()
