---
name: flow-proof-optimizer
description: Simplify Lean proofs with Flow Proof Optimizer when pruning an unused declaration family, reusing an existing theorem, or sharing repeated derivations across callers. Compare complete rewrites against named theorem roots.
---

# Flow Proof Optimizer

Run the commands below from a [Flow-Proof-Optimizer checkout](https://github.com/CollinYuanjieRen/Flow-Proof-Optimizer). Its README has a runnable four-module example and the supported toolchain. Use compiled artifacts from the target revision.

## Choose the mathematical change

1. Identify the target commit and fully qualified theorem roots. On a contribution branch, start from the current upstream default branch. Run `python3 tools/workflow.py PROJECT NEW_REPORT --root THEOREM`. Repeat `--root` for additional roots. Supply `--root-module` when their common importing module differs from `Main`.
2. Inspect whole unused modules and declaration families first. A missing path establishes absence from the selected proof. Before deleting a declaration, check its other callers, registrations, exports and independent mathematical use. After a large rewrite, use `--before OLD_REPORT` on the same roots to find newly disconnected declarations.
3. In a surviving long proof, locate the intermediate conclusion that an existing lemma could already supply. Try `tools/provider_site.py` at that block. For a cross-file lead, run `python3 tools/cross_file_providers.py NEW_REPORT/graph.jsonl.gz --target THEOREM`, naming the proof to simplify. It skips candidates that depend on the target. An `alreadyReferenced` lemma can still replace the intervening argument. Check its statement and replay the proposed application under the original imports and hypotheses. If two callers construct the same result after proving different premises, test that specific common suffix with `tools/share_construction.py --suffix-group`. Inspect paths from the same root to both uses. Work on individual bindings after settling the enclosing change. Resume an exhausted search when the inputs or the mathematical idea change.
4. Replay replacements in their actual modules. Record net source lines, UTF-8 bytes, and the union of reachable proof nodes. For a reported saving, take reachability and declaration ownership from independently linked before/after builds with the same roots. Name the measured modules, count any new helper once across all changed callers and account for newly reached dependencies. A splice into the old graph gives a triage estimate. Read the resulting proof for its main argument. Keep a change when it compresses the complete derivation and leaves the mathematics easy to follow. Use model review for unresolved mathematical or design questions. Routine discovery, replay and measurement use the deterministic tools.

## Measure and deliver

- For a patch ready for submission or revision, record Lean elaboration heartbeats locally with Mathlib’s `#count_heartbeats in` around each complete affected declaration, preserving imports, options and toolchain. Count a new helper on the after side and a deletion on the before side. Record both totals and their difference alongside the revisions. Reuse matching results while exploring smaller edits.
- For upstream work, run `python3 tools/upstream.py OWNER/REPO PATH [PATH ...]` at selection and again before submission. Save its JSON. Compare the base and PR heads, including pending batches. Use `--hunks-only` to triage touched ranges. Inspect actual diffs for suspected overlap, including a moved proof if the same change appears elsewhere.
- Batch edits to the same module. Parallelize independent candidates and build a changed provider before its callers. Follow the destination’s author checks once on the finished patch. For RH, retrieve the cache first, then run the full author build. RH’s documented cache-miss message directs the author to build locally. For a red hosted check, read the failing step or annotation to distinguish author work from a runner outage.
