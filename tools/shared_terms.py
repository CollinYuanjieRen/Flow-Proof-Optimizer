"""Nominate substantial let expressions repeated in different Lean declarations."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re


binding = re.compile(r"^( +)let\s+[\w']+\s*(?::(?![=]).*?)?\s*:=\s*(.*)$")


def construction_at(lines, index, stop):
    """Return the exclusive end and a comparison string for an explicit let RHS."""
    match = binding.match(lines[index])
    if not match:
        return None
    indent = len(match[1])
    end = index + 1
    while end < stop and lines[end].strip() and len(lines[end]) - len(lines[end].lstrip()) > indent:
        end += 1
    rhs = " ".join([match[2], *lines[index + 1:end]])
    expression = " ".join(rhs.split())
    if len(expression) < 70 or " by " in f" {expression} " or "--" in expression or "/-" in expression:
        return None
    return end, expression


def shared_terms(sites):
    grouped = defaultdict(list)
    for site in sites:
        grouped[site["module"], site["expression"]].append(site)
    groups = [g for g in grouped.values() if len({s["owner"] for s in g}) > 1
              and len({s["first"] for s in g}) > 1]
    return sorted(groups, key=lambda g: (-len(g[0]["expression"]) * (len(g) - 1),
                                         g[0]["module"], g[0]["expression"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("ilean", type=Path, help="compiler index from the same source revision")
    args = parser.parse_args()
    lines = args.source.read_text().splitlines()
    sites = []
    for owner, (first, _, last, _, *_) in json.loads(args.ilean.read_text())["decls"].items():
        for index in range(first, min(last + 1, len(lines))):
            match = construction_at(lines, index, min(last + 1, len(lines)))
            if match:
                end, expression = match
                sites.append(dict(owner=owner, module=str(args.source), first=index, end=end, expression=expression))
    groups = shared_terms(sites)
    for group in groups:
        for site in group:
            site["line"] = site.pop("first") + 1
            site["end_line"] = site.pop("end")
    print(json.dumps(groups, ensure_ascii=False))


if __name__ == "__main__":
    main()
