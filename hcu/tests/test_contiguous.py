import unittest

from hcu_verify import Unsupported, contiguous
from hcu_verify.pipeline import check_lean


class FullTile(unittest.TestCase):
    def test_import(self):
        with self.assertRaises(Unsupported):
            contiguous.split(b"not the reviewed image")
        widths = bytes.fromhex((contiguous.machine.ROOT / "tests/contiguous.widths").read_text())
        self.assertEqual(len(widths)*8, 11400)
        self.assertEqual(sum(byte.bit_count() for byte in widths), 7634)
        self.assertEqual(contiguous.sha256(widths).hexdigest(), contiguous.WIDTHS)
        self.assertEqual(len(set(pc for pc, _ in contiguous.EDITS)), 22)
        self.assertTrue(all(0 <= pc < 2634 and mask for pc, mask in contiguous.EDITS))

    def test_tail(self):
        self.assertEqual(len(set(contiguous.TAIL_EDITS)), 28)
        check_lean("""import Hcu.Check.Interior
open Hcu.Contiguous.Interior
theorem result :
    (owner 255 255,source 255 255) = (511,127) ∧ pc 127 = 2631 ∧
    (idx 0 64,col 0 64) = (16,0) ∧
    location 0 0 0 0 256 511 127 = 131070 ∧
    location 0 0 0 1 256 0 0 = 131072 ∧
    location 4096 8 1 1 512 0 0 = 266768 ∧
    pack 0x3f808000 false = 0x3f80 ∧ pack 0x3f818000 false = 0x3f82 ∧
    pack 0x7fc10001 true = 0x7fff ∧ check #[] = false := by decide +kernel
#print axioms _root_.result
""")

    def test_conversion_trace(self):
        src = contiguous.source([])
        for name in ("Trace", "WrongTie", "check", "flipped"):
            self.assertIn("CastReplay." + name, src)
        check_lean("""import Hcu.Check.CastReplay
open Hcu.Contiguous.CastReplay Hcu.Attention.Raw
theorem result :
    decode (two 0x7ff802ff 32767) = some (.mov 252 32767) ∧
    decode (two 0xd0480062 0x00020100) = some (.unordered 0 0) ∧
    decode (two 0xd1c800fd 0x02052100) = some (.bfe 253 0 16 1) ∧
    decode (two 0xd1ff00fd 0x07f3fb00) = some (.add3 253 0 253 252) ∧
    decode (two 0xd1000000 0x018bf7fd) = some (.choose 0 253 251) ∧
    decode 0x20000090 = some (.shr 0 0 16) ∧
    decode (two 0xd1000000 0x018ff7fd) = none ∧
    decode (two 0xd1c800fd 0x0a052100) = none ∧
    decode (two 0x20000090 0) = none ∧ decode 0xd1ff00fd = none ∧
    convert 0x7fc10001 = 0x7fff ∧ convert 0x7f800000 = 0x7f80 ∧
    convert 0x80000000 = 0x8000 ∧ convert 0xff800001 = 0x7fff := by decide +kernel
#print axioms _root_.result
""")

    def test_short_in_flight(self):
        self.assertIn("WriteQueue.Certified code", contiguous.source([]))
        check_lean("""import Hcu.Check.WriteQueue
open Hcu.Contiguous.WriteQueue
def s : State 1 Nat := init 1 (fun i => i)
def j : Job 1 := (0,0,0)
def k : Job 1 := (1,0,1)
def inFlight := start (start s j 2 (8,9)) k 4 (6,7)
def last := commit inFlight k 4 (6,7)
theorem result :
    peek inFlight.mem 2 = (2,3) ∧ peek inFlight.mem 4 = (4,5) ∧
    peek last.mem 2 = (2,3) ∧ peek last.mem 4 = (6,7) ∧
    peek (commit last j 2 (8,9)).mem 2 = (8,9) ∧
    peek (commit last j 2 (8,9)).mem 4 = (6,7) ∧
    peek (put (put s.mem 2 (8,9)) 3 (6,7)) 2 = (8,6) ∧
    peek (put (put s.mem 3 (6,7)) 2 (8,9)) 2 = (8,9) := by decide +kernel
#print axioms _root_.result
""")

    def test_writeback(self):
        src = contiguous.source([])
        for term in ("GridWrite.Certified", "GridWrite.Aliased", "GridWrite.check", "GridWrite.changed"):
            self.assertIn(term, src)
        check_lean("""import Hcu.Check.GridWrite
open Hcu.Contiguous Hcu.Contiguous.GridWrite
def lane := init 15 511
def resultOf (w r : Nat) := (step lane w).bind fun f => get f r 0
theorem result :
    resultOf 0x2701ecbf 384 = some 63 ∧
    resultOf 0x2103ec86 385 = some 7 ∧
    resultOf (Hcu.Attention.Raw.two 0x923602ff 256) 54 = some 3840 ∧
    resultOf 0x923602ff 54 = none ∧
    resultOf 0x92182088 24 = some 32768 ∧
    resultOf (Hcu.Attention.Raw.two 0x92182088 0) 24 = none ∧
    Interior.pc 63 = 2497 ∧ Interior.pc 64 = 2508 ∧
    (model 10 1).base + Interior.voff 15 4096 511 127 + 2 =
      Entry.output+2*2816*4096 ∧
    buffers #[] seed = none ∧ vector #[] 0 0 = none ∧ changed #[] = false := by
  decide +kernel
#print axioms result
""")

    def test_producer(self):
        src = contiguous.source([])
        for term in ("GridProducer.Mapped", "GridProducer.Supplied", "GridProducer.Altered",
                     "GridProducer.hazard", "GridProducer.check", "GridProducer.controls"):
            self.assertIn(term, src)
        check_lean("""import Hcu.Check.GridProducer
open Hcu.Contiguous Hcu.Contiguous.GridProducer
theorem result :
    (model 0 0 0 0).base = Entry.weight-16 ∧
    (model 0 0 0 1).base = Entry.weight+112 ∧
    (pages 3 63)[7]? = some 457728 ∧
    dest 457728 57 = 65520 ∧ dest 457728 58 = 64512 ∧
    dest 65536 0 = 65536 ∧ dest 0 63 = 1008 ∧
    request (model 3 15 3 63) (Feed.aOffset 4096 3 7 63) =
      some (Entry.weight+4*33554432-16) ∧
    request (model 3 15 3 63) (Feed.aOffset 4096 3 7 63 + 1) = none ∧
    request {model 0 0 0 0 with format := 1} 16 = none ∧
    cmp (file (model 1 3 1 63)) 0xbf040551 = some true ∧
    cmp (file (model 1 3 1 64)) 0xbf040551 = some false ∧
    cmp (file (model 1 3 1 64)) 0xbf048051 = some false ∧
    initial #[] seed = none ∧ replay #[] seed 1 = none ∧
    check #[] = false ∧ hazard #[] = false := by decide +kernel
#print axioms _root_.result
""")

    def test_b_descriptor(self):
        for term in ("GridBuffer.Core", "GridBuffer.Supplied", "GridBuffer.Edited",
                     "GridBuffer.Ordered", "GridBuffer.extra", "GridBuffer.negative"):
            self.assertIn(term, contiguous.source([]))
        check_lean("""import Hcu.Check.GridBuffer
open Hcu.Contiguous Hcu.Contiguous.GridBuffer
theorem result :
    Port.changeIndex 4 = (0,4) ∧ Port.changeIndex 5 = (1,0) ∧
    Port.changeIndex 388 = (64,5) ∧
    Port.changeAt 0 1 3 = (106,809,0xbeb20280) ∧
    Port.changeAt 1 63 3 = (10460,1172,0xbeb20280) ∧
    Port.changeAt 1 64 5 = (10693,1424,0x80858105) ∧
    request (model 1 0 0) 0 16 = some Entry.token ∧
    request (model 1 0 63) 510 128 = some (Entry.token+2097152-16) ∧
    request (model 11 10 63) 510 128 = some (Entry.token+11*2097152-16) ∧
    request (model 11 10 63) 512 16 = none ∧
    request (model 1 0 64) 0 16 = none ∧
    request {model 1 0 64 with bound := 512} (index 7 2 15) (off 2 15) =
      some (Entry.token+2097152) ∧
    request {model 1 0 0 with format := 0} 0 16 = none ∧
    request {model 1 0 0 with base := 2^48-31} 0 16 = none ∧
    request {model 1 0 0 with base := 2^48-32} 0 16 = some (2^48-16) ∧
    check #[] = false ∧ negative #[] = false := by decide +kernel
#print axioms _root_.result
""")

    def test_roles(self):
        check_lean("""import Hcu.Check.Contiguous
open Hcu.Contiguous
theorem result :
    (expected 8 2).barriers = #[497,512,497,512,516] ∧
    (expected 7 2).barriers = #[689,691,1082,1175,1263,1356,1446,1496,1504,1538] ∧
    (expected 3 3).barriers = #[689,691,785,878,966,1059,785,878,1446,1496,1504,1538] ∧
    (expected 0 64).macs = 8192 ∧ (expected 11 64).feeds = 512 ∧
    mac 0 ≠ mac 128 ∧ mac 0 = mac 256 ∧
    layout #[1,4294967296,3] = #[0,1,3,4] ∧
    accepted #[] 1 = false ∧ (play #[] 4 1).toOption = none := by
  decide +kernel
#print axioms _root_.result
""")

    def test_lds_reuse(self):
        emitted = contiguous.source([])
        for term in ("GridLDS.Certified", "GridLDS.Delivery", "GridLDS.rejects"):
            self.assertIn(term, emitted)
        check_lean("""import Hcu.Check.GridLDS
open Hcu.Contiguous Hcu.Contiguous.GridLDS
theorem result :
    (phase early,readPC early,waitPC early,offset early) = (3,786,811,64) ∧
    (phase reused,readPC reused,waitPC reused,offset reused) = (7,786,811,64) ∧
    offset ⟨0,0,96,0⟩ = 32832 ∧ offset ⟨0,0,96,1⟩ = 32833 ∧
    (points 8 2).getLast? = some (3,511) ∧
    (points 0 2).getLast? = some (5,992) ∧
    (points 7 2).getLast? = some (5,1355) ∧
    Last (serial 3) early (src early) ∧
    LastAt (serial 3) early lateTime (src reused) ∧
    ¬Last (serial 3) early (src reused) := by
  obtain ⟨hx,_,_,_,onTime,late,ne⟩ := delayed
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    onTime,late,fun seen => ne (forced _ hx seen).symm⟩
#print axioms _root_.result
""")

    def test_register_schedule(self):
        emitted = contiguous.source([])
        for term in ("GridRegs.Delivered", "GridFold.Audited", "GridRegs.WrongBank",
                     "GridRegs.rejects", "GridRegs.aliasWitness"):
            self.assertIn(term, emitted)
        check_lean("""import Hcu.Check.GridFold
open Hcu.Contiguous Hcu.Contiguous.Port Hcu.Contiguous.GridLDS
open Hcu.Contiguous.GridRegs Hcu.Contiguous.GridFold
theorem result :
    (macAt early,selB early,bAt 1 1) = (107,196,95) ∧
    event 95 = .load 1 1 ∧ loadTouches (word (event 95)) 196 = false ∧
    loadTouches (word (event 95) ^^^ 2^44) 196 = true ∧
    event 106 = .lg ∧ event 171 = .vm ∧ event 172 = .ds 1 0 0 ∧
    update 0 (event 107) = some 2 ∧ update 4 (event 107) = none ∧
    count 127 (size 64) = 256 ∧ count 0 (macAt early) = 2 ∧
    count 0 (macAt early+1) = 3 ∧
    (∀ clk : Completion 3, Visible clk 107 17 1) ∧
    ¬Run 127 2 (fun _ (v w : Nat) => w = v+1) 0 7 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,?_,?_⟩
  · intro clk
    exact visibleB (g:=0) (h:=1) (s:=1) (j:=0) clk (by decide) (by decide) (by decide) (by decide)
  intro path
  obtain ⟨v,base,last,step⟩ := chain (by decide) path
  have exactCount (k : Nat) (hk : k ≤ 8) : v k = k := by
    induction k with
    | zero => exact base
    | succ k ih => rw [step k (by omega),ih (by omega)]
  exact (by decide : (8:Nat) ≠ 7) ((exactCount 8 (by decide)).symm.trans last)
#print axioms _root_.result
""")

    def test_feed(self):
        self.assertEqual(len(set(contiguous.FEED_EDITS)), 46)
        check_lean("""import Hcu.Check.Feed
open Hcu.Contiguous Hcu.Contiguous.Feed
theorem result :
    la 15 8 = 47 ∧ origin 47 1 0 = 58 ∧
    ds 47 1 0 = 3072 ∧ packet 3 0 58 = 3072 ∧
    ds 45 1 1 = packet 1 0 62 ∧
    ds 15 1 0 = 4064 ∧
    dsPC 1 1 1 15 = 1349 ∧ macPC 1 1 1 63 = 1421 ∧
    bSlot 127 63 = 3 ∧
    addresses 4096 8192 256 257 512 511 127 127 =
      (4096+2*(256*255+127),8192+2*(257*255+127)) ∧
    operands 0 0 4 = (0,8,0,8) ∧ operands 0 0 16 = (0,4,0,4) ∧
    operands 511 127 128 = (255,128,255,128) ∧
    projection #[] 0 = false ∧
    (ALU.run #[0x2601ecbf] 765 [(0,1)]).isSome := by
  decide +kernel
#print axioms _root_.result
""")

    def test_affine(self):
        check_lean("""import Hcu.Check.Feed
open Hcu.Contiguous Hcu.Contiguous.ALU Hcu.Attention.Raw
def ops : Code := #[0x2601ecbf,0x8e448124,two 0xd285000a 0x20044]
def exampleRun (t : Nat) := (run ops t [(0,3)]).bind fun f => f[266]!
theorem result : exampleRun 767 = some (Expr.mk 0 63 0 0) ∧
    exampleRun 512 = some (val 0) ∧
    run ops 767 [(2,3)] = none ∧
    run ops 767 [(0,4)] = none := by decide +kernel
#print axioms _root_.result
""")

    def test_grid(self):
        self.assertEqual(len(set(contiguous.GRID_EDITS)), 29)
        check_lean("""import Hcu.Check.Dispatch
open Hcu.Contiguous.Dispatch
-- m is the number of 256-row tiles. With 11 tiles, the last
-- 48 workgroups are split across 16 columns and 3 rows.
theorem result :
    (x 11 127, y 11 127) = (15,7) ∧ (x 11 128,y 11 128) = (0,8) ∧
    (x 11 131,y 11 131) = (1,8) ∧ (x 11 175,y 11 175) = (15,10) ∧
    block 11 10 15 = 175 ∧ writer 11 2815 4095 = (175,511,127) ∧
    select 11 131 0 = (1,8) ∧ select 11 131 1 = (1,8) ∧
    select 11 131 2 ≠ (1,8) ∧
    addr 0 4096 11 175 511 127 = 2*(2816*4096-1) ∧
    guards #[] = false := by decide +kernel
#print axioms _root_.result
""")

    def test_inverse_flat_image(self):
        self.assertIn("GridMemory.Supplied", contiguous.source([]))
        check_lean("""import Hcu.Check.GridMemory
open Hcu.Contiguous
open Hcu.Contiguous.Entry
def buf : GridMemory.Inputs Nat 1 :=
  ⟨fun i k => 100000000 + i.val*4096+k.val,
   fun e j k => e.val*16777216+j.val*4096+k.val⟩
theorem result :
    GridMemory.read buf (weight-2) = none ∧
    GridMemory.read buf weight = some 0 ∧
    GridMemory.read buf (weight+1) = none ∧
    GridMemory.read buf (weight+2) = some 1 ∧
    GridMemory.read buf (weight+8192) = some 4096 ∧
    GridMemory.read buf (weight+33554432) = some 16777216 ∧
    GridMemory.read buf (weight+134217726) = some 67108863 ∧
    GridMemory.read buf (weight+134217728) = none ∧
    GridMemory.read buf (token-2) = none ∧
    GridMemory.read buf token = some 100000000 ∧
    GridMemory.read buf (token+1048576) = some 100524288 ∧
    GridMemory.read buf (token+2097150) = some 101048575 ∧
    GridMemory.read buf (token+2097152) = none ∧
    GridMemory.read buf output = none ∧
    GridMemory.operands #[] #[] true buf (fun _ => 1) 0 0 0 = none := by
  decide +kernel
#print axioms result
""")

    def test_float_layout_statement(self):
        rows = [3]*256
        rows[1] = -1
        rows[37] = 2
        self.assertEqual(contiguous.routing(rows)["conflicting_rows"], [37])
        src = contiguous.source([], True, rows)
        self.assertIn("Budget.Audit code groups conflicts blocks", src)
        self.assertIn("GridBytes.AuditBytes code groups conflicts blocks", src)
        self.assertIn("GridBytes.audited bytes", src)
        self.assertIn("Scaled.Audit code groups conflicts blocks", src)
        self.assertIn("Scaled.audited scaled yes.2", src)
        self.assertIn("Scaled.Certified code", contiguous.source([], True))
        self.assertNotIn("Scaled.Audit code groups", contiguous.source([], True))
        self.assertIn("RunsToEnd l a", src)
        self.assertIn("CastReplay.Emits c r w z", src)
        self.assertIn("Budget.audited reads written yes.2", src)
        self.assertIn("def conflicts : List Nat := [37]", src)
        self.assertIn("def groups : Array Nat := #[3, 4294967295, 3", src)
        self.assertNotIn("Budget.Audit code groups", contiguous.source([], True))

    def test_entry(self):
        self.assertEqual(len(set(contiguous.ENTRY_EDITS)), 47)
        self.assertIn("Entry.Whole code", contiguous.source([]))
        src = contiguous.source([], True)
        self.assertIn("Budget.certify", src)
        self.assertIn("Budget.readResult", src)
        self.assertIn("Budget.gridResult", src)
        self.assertIn("Budget.GridResult code", src)
        self.assertIn("GridWrite.location", src)
        self.assertIn("GridProducer.operands", src)
        self.assertIn("inhabitedRun", src)
        self.assertIn("NV.joined", src)
        self.assertIn("Alignment.trace", src)
        self.assertIn("GemmIn.abs", src)
        check_lean("""import Hcu.Check.GridEntry
open Hcu.Contiguous.Entry
open Hcu.Attention.Raw
def start : File := both {} 0 args
def init := scalar start false 11 (two 0xc00206c0 0)
def extInit := scalar start true 11 (two 0xc0060180 4)
def read (f : Option File) (r : Nat) := f.bind fun g => rd g r
def waitFor (f : Option File) := f.bind fun g => scalar g false 11 0xbf8cc07f
def dec := scalar (both {} 28 weight) false 1 0x809c901c
def decHi := dec.bind fun g => scalar g false 1 0x829d801d
def advance := scalar (put (both {} 44 (weight-16)) 101 128) true 1 0x802c652c
def advanced := advance.bind fun g => scalar g true 1 0x822d802d
theorem result :
    read init 27 = none ∧ read (waitFor init) 27 = some 1 ∧
    read extInit 6 = none ∧ read (waitFor extInit) 6 = some table ∧
    read (waitFor (scalar start true 11 (two 0xc0060180 3))) 6 = none ∧
    (decHi.bind fun f => pair f 28) = some (weight-16) ∧
    (advanced.bind fun f => pair f 44) = some (weight+112) ∧
    (dec.bind fun f => pair f 28) ≠ some (weight-16) ∧
    (advance.bind fun f => pair f 44) ≠ some (weight+112) ∧
    readFirst (-1) (fun k => k.val) = some 0 ∧
    readFirst 256 (fun k => k.val) = some 8 ∧
    corrected 45 3 (fun k => if k = 0 then 14 else 4294967295) = (some 15,some 0) ∧
    split24 45 3 14 = (15,0) ∧ split24 47 3 15 = (15,2) ∧
    split24 45 3 13 ≠ (15,0) ∧ split24 45 3 16 ≠ (15,0) ∧
    check #[] = false := by decide +kernel
#print axioms _root_.result
""")

    def test_label_request(self):
        check_lean("""import Hcu.Check.GridEntry
open Hcu.Contiguous.Entry Hcu.Attention.Raw
def sg (n : Nat) := put (put (both {} 44 layout) 46 n) 47 0x20000
def readReq (n imm v wait barrier tr : Nat) :=
  issue (sg n) (0x7e140280+v) (two (0xe0501000+imm) 0x800bfa0a) wait barrier tr
def atOffset (n imm v : Nat) :=
  readReq n imm v 0xbf8c0f70 0xbf8a0000 0x7ec005fa
def tableRead (q : Option Request) :=
  q.bind fun r => memory 1 (fun i => if i < 128 then 3 else 1) r.addr
theorem result :
    atOffset 4 0 0 = some ⟨layout,250,96⟩ ∧
    tableRead (atOffset 1024 508 0) = some 3 ∧
    tableRead (atOffset 1024 508 4) = some 1 ∧
    tableRead (atOffset 1024 1020 0) = some 1 ∧
    tableRead (atOffset 1028 1024 0) = none ∧
    atOffset 1024 1024 0 = none ∧ atOffset 1024 2 0 = none ∧
    atOffset 3 0 0 = none ∧ memory 1 id (layout-4) = none ∧
    memory 1 id (layout+2) = none ∧
    readReq 4 0 0 0xbf8c0f71 0xbf8a0000 0x7ec005fa = none ∧
    readReq 4 0 0 0xbf8c0f70 0xbf800000 0x7ec005fa = none ∧
    readReq 4 0 0 0xbf8c0f70 0xbf8a0000 0x7ec005fb = none := by decide +kernel
#print axioms _root_.result
""")

    def test_expert_selection(self):
        from pathlib import Path
        import json

        folder = Path(__file__).resolve().parents[1] / "examples" / "contiguous"
        def read(name):
            return json.loads((folder / name).read_text(encoding="utf8"))
        self.assertEqual(contiguous.routing(read("aligned.json"))["status"],
                         "proved_active_routing")
        switch = read("switch128.json")
        self.assertEqual(switch, [0]*128+[1]*128)
        conflict = contiguous.routing(switch)
        self.assertEqual(conflict["status"], "refuted_in_projection")
        self.assertEqual(conflict["conflicting_rows"], list(range(128,256)))
        self.assertEqual(conflict["first"], dict(
            row=128, column=0, block_expert=0, row_expert=1, projected=4096, reference=8192))
        # Deliberately move the boundary and use other experts.
        ids = [2]*2816
        ids[512:768] = [3]*256
        ids[513] = -1
        ids[577] = 2
        self.assertEqual(contiguous.routing(ids)["conflicting_rows"], [577])
        for unsupported in ([], [0]*255, [0]*513, [0]*3072, [-1]*256, [4]*256, [True]*256,
                            [0]*255+["0"], [0]*255+[-2], [0]*255+[1.5]):
            with self.assertRaises(Unsupported):
                contiguous.routing(unsupported)

    def test_expert_probe_observations(self):
        from pathlib import Path

        folder = Path(__file__).resolve().parents[1] / "examples" / "contiguous"
        cases = {}
        for raw in (folder / "direct.txt").read_text().splitlines():
            name, *pairs = raw.split()
            fields = dict(p.split("=") for p in pairs)
            self.assertNotIn(name, cases)
            cases[name] = fields
            self.assertEqual(fields["guard"], "0")
            self.assertEqual(fields["wrong_head"], "0")
            self.assertEqual(fields["pad_old"], "0")
            self.assertEqual(fields["pad_other"], "0")
            bad = name in {"switch128", "reverse128"}
            self.assertEqual(int(fields["wrong_row"]), 128*4096 if bad else 0)
            self.assertEqual(int(fields["first"]), 128*4096 if bad else -1)
            self.assertEqual(int(fields["pad_zero"]),
                             {"padding1":4096, "tail128":128*4096}.get(name, 0))
        self.assertEqual(set(cases), {"uniform0", "uniform1", "aligned256",
                                      "padding1", "tail128", "switch128", "reverse128"})
        self.assertEqual(cases["switch128"]["r128"], "4580")
        self.assertEqual(cases["reverse128"]["r128"], "4600")

    def test_scale_sources(self):
        check_lean("""import Hcu.Check.GridScale
open Hcu.Contiguous.GridScale
open Hcu.Contiguous.Entry
def descriptor := put (put (both {} 44 scaleA) 46 1024) 47 0x20000
def pred : Hcu.Attention.Raw.Code :=
  (Array.replicate 1541 0).set! 1539 (Hcu.Attention.Raw.two 0xd0ca0032 0x183b0)
def selectCode := pred.set! 1540 (Hcu.Attention.Raw.two 0xd10000a8 0xc901a8)
theorem result :
    place 0 255 = 1020 ∧ place 0 256 = 1024 ∧ place 2 128 = 8704 ∧
    dword descriptor 44 1020 = some (scaleA+1020) ∧ dword descriptor 44 1024 = none ∧
    dword descriptor 44 2 = none ∧ dword (put descriptor 47 0) 44 0 = none ∧
    untouched 0x8060652c = false ∧ untouched 0x802c652c = true ∧
    choose selectCode 0 1 37 0 = some 37 ∧ choose selectCode 0 0xffffffff 37 0 = some 0 ∧
    choose pred 0 0xffffffff 37 0 = none ∧ choose selectCode 8 0 37 0 = none ∧
    scaledWord (ws 0 0) (xs 128) = 0x4720 ∧
    scaledWord (ws 1 0) (xs 128) = 0x49a5 ∧
    scaledWord (ws 3 0) (xs 255) = 0x48c2 := by decide +kernel
#print axioms result
""")

    def test_scale_bands(self):
        import json
        from pathlib import Path
        folder = Path(__file__).resolve().parents[1] / "examples" / "contiguous"
        archive = json.loads((folder / "scales.json").read_bytes())["cases"]
        cases = dict(uniform3=[3]*256, aligned256=[2]*256+[1]*256,
                     switch128=[0]*128+[1]*128, reverse128=[1]*128+[0]*128,
                     last=[0]*255+[3], padding1=[2,-1]+[2]*254)
        self.assertEqual(set(archive), set(cases))
        for name, labels in cases.items():
            r = contiguous.scale_diagnostic(contiguous.routing(labels))
            obs = archive[name]
            self.assertEqual(r["outside_row_band"], obs["wrong_row"])
            first = r["first"]
            if not obs["first"]:
                self.assertIsNone(first)
                continue
            self.assertEqual([first["row"], first["column"]], obs["first"])
            a, b = first["selected"], first["reference"]
            self.assertEqual(a["center"], obs["first_value"])
            self.assertEqual(b["center"], obs["first_expected"])
            self.assertGreater(abs(a["center"]-b["center"]), a["radius"]+b["radius"])
        for m in range(1,12):
            for e in range(4):
                rows = [e]*(256*m)
                rows[-2] = -1
                self.assertIsNone(contiguous.scale_diagnostic(contiguous.routing(rows))["first"])
                rows[-1] = (e+1)%4
                r = contiguous.scale_diagnostic(contiguous.routing(rows))
                self.assertEqual(r["outside_row_band"], 4096)
                self.assertEqual(r["first"]["row"], 256*m-1)

    def test_dispatch_archive(self):
        from copy import deepcopy
        import json
        from pathlib import Path
        from hcu_verify import contiguous_observations as observations
        folder = Path(__file__).resolve().parents[1] / "examples" / "contiguous"
        receipt = observations.replay(folder)
        self.assertEqual(receipt["unit_switch"]["wrong_row"], 524288)
        self.assertEqual(receipt["scale_switch"]["first_expected"], 1351680)
        self.assertEqual(receipt["scale_switch"]["first_value"], 40960)
        direct = (folder / "direct.txt").read_text()
        dispatch = json.loads((folder / "dispatch.json").read_bytes())
        scales = json.loads((folder / "scales.json").read_bytes())
        for target, field, value in [
                (dispatch, "wrong_row", 0), (dispatch, "first", None),
                (dispatch, "guard", 1), (scales, "first_value", 1351680),
                (scales, "wrong_head", 1)]:
            bad = deepcopy(target)
            bad["cases"]["switch128"][field] = value
            with self.assertRaises(Unsupported):
                observations.validate(direct, bad if target is dispatch else dispatch,
                                      bad if target is scales else scales)
        with self.assertRaises(Unsupported):
            observations.validate(direct.replace("4580", "4600", 1), dispatch, scales)
