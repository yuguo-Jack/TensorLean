"""Generate candidate control-flow labels; the Lean checker re-derives the
graph from the private words. Zero denotes halt, i+1 an observable node.
"""


def classify(ops, succ):
    # Cut a possible silent cycle at a conditional branch. Leave the
    # remaining acyclic regions free to diverge internally.
    force = {i for i, vs in enumerate(succ) if len(vs) == 2 and min(vs) <= i}
    while True:
        labels = {}
        for i, op in enumerate(ops):
            if op == "s_endpgm":
                labels[i] = (0, 0)
            elif op == "s_barrier" or i in force:
                labels[i] = (i + 1, 0)
        while True:
            before = len(labels)
            for i in reversed(range(len(ops))):
                if i in labels:
                    continue
                vs = succ[i]
                if all(j in labels for j in vs):
                    ids = {labels[j][0] for j in vs}
                    if len(ids) == 1:
                        labels[i] = (next(iter(ids)), max(labels[j][1] for j in vs) + 1)
                    else:
                        labels[i] = (i + 1, 0)
            if before == len(labels):
                break
        if len(labels) == len(ops):
            return [labels[i] for i in range(len(ops))]
        # Retain a conditional edge inside a remaining strongly connected region.
        i = next(
            (
                i
                for i, vs in enumerate(succ)
                if i not in labels and len(vs) == 2 and any(j <= i for j in vs)
            ),
            None,
        )
        if i is None:
            i = next(
                (
                    i
                    for i in reversed(range(len(ops)))
                    if i not in labels and len(succ[i]) == 2
                ),
                None,
            )
        if i is None:
            raise ValueError("unconditional cycle without barrier")
        force.add(i)


def schedule(lines, parents):
    ops = [line.split()[0] for line in lines]
    succ = [[] for _ in lines]
    for j, vs in enumerate(parents):
        for i in vs:
            succ[i].append(j)
    labels = classify(ops, succ)
    guards = [
        (i, ops[i])
        for i, (key, _) in enumerate(labels)
        if key == i + 1 and len(succ[i]) == 2
    ]
    return labels, dict(
        guards=guards,
        branches=sum(len(v) == 2 for v in succ),
        barriers=ops.count("s_barrier"),
        max_silent=max(d for _, d in labels),
    )
