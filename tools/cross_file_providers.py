"""Nominate cross-file providers for a named target in a workflow.py rooted graph.

The graph contains project type/value dependencies. Providers outside the graph
and similarities with no shared direct reference are invisible to this search.
"""
import argparse
from collections import defaultdict
import gzip
import json
import math
from pathlib import Path

from root_paths import closure


def rank(graph, targets, limit):
    edges = {name: set(refs) for name, (_, refs) in graph.items()}
    users = defaultdict(list)
    for name, refs in edges.items():
        for ref in refs:
            users[ref].append(name)

    for target in targets:
        module = graph[target][0]
        used = closure([target], edges)
        used_modules = {graph[name][0] for name in used}
        needs_target = closure([target], users)
        matches = defaultdict(list)
        for ref in sorted(edges[target]):
            for name in users[ref]:
                if graph[name][0] != module and not name.startswith("_private.") and "._" not in name:
                    matches[name].append(ref)

        rows = []
        excluded = 0
        for name, shared in matches.items():
            if name in needs_target:
                excluded += 1
                continue
            score = sum(math.log(len(graph) / len(users[ref])) for ref in shared)
            rows.append(dict(provider=name, module=graph[name][0], score=score, shared=shared,
                             alreadyReferenced=name in used, moduleInTargetClosure=graph[name][0] in used_modules))
        rows.sort(key=lambda row: (-row["score"], row["provider"]))
        yield dict(target=target, needs_target_excluded=excluded, eligible_matches=len(rows),
                   candidates=rows[:limit])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path, help="graph.jsonl.gz from the matching workflow report")
    parser.add_argument("--target", action="append", required=True, help="proof to simplify (repeatable)")
    parser.add_argument("--limit", type=int, default=10, help="number of providers to show per target")
    args = parser.parse_args()
    with gzip.open(args.graph, "rt") as stream:
        graph = dict(map(json.loads, stream))
    if missing := set(args.target) - graph.keys():
        parser.error("targets absent from rooted graph: " + ", ".join(sorted(missing)))
    if args.limit < 1:
        parser.error("--limit must be positive")
    for result in rank(graph, dict.fromkeys(args.target), args.limit):
        print(json.dumps(result, ensure_ascii=False))
