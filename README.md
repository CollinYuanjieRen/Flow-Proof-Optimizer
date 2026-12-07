# Flow Proof Optimizer

**Author: Yuanjie (Collin) Ren from Atomic Inference Inc.**

Flow Proof Optimizer finds unused and repeated derivations in Lean 4 projects. Give it a built project and the names of the theorems you care about. It traces their dependencies, locates candidate changes in the source, and gives you evidence to decide which changes to make. For supported patterns it can extract a shared lemma, compile the replacements at their original call sites, and replay their proof terms.

The scanners, patch generator, replay checks, and size measurements run locally with Python and Lean. An optional model interface supports mathematical review when a candidate needs an insight, such as recognizing that one implication follows from the other by an involution. In upstream work, reading a related proof or a recent change has also supplied the key lemma, and a model has helped draft the replacement.

The [Flow Proof Optimizer skill](skills/flow-proof-optimizer/SKILL.md) guides an agent through candidate selection, whole-patch measurement and upstream delivery. To install it for Codex, link the `skills/flow-proof-optimizer` directory from this checkout into your Codex skills directory.

## Try it on a four-module project

Install elan with Lake and Python 3.11 or newer. The repository pins Lean 4.37.0-rc1, the version used for the examples below. Compile the scanner with the toolchain that produced the target project's artifacts. Other Lean releases may require changes to the expression or reference readers.

```sh
lake build proof-pairs
(cd examples/tiny && lake build)
python3 tools/workflow.py examples/tiny .flow/tiny --root Demo.result
```

Open `.flow/tiny/report.json`. The result depends on both `Demo.first` and `Demo.second`. The scanner finds two matching lines separated by a different first branch and records a dependency path to each proof. The fourth module, `Demo.Spare`, lies outside the root module's imports. Its theorem `Demo.unused` is a deletion candidate. You can inspect the compiled edges directly:

```sh
.lake/build/bin/proof-pairs examples/tiny/.lake/build/lib/lean/Main.olean --edges
```

For a larger checkout, build or restore its matching `.olean`, private module data, and `.ilean` files first. Pass `--root` once per theorem and `--root-module` for their common importing module. The source directory defaults to `src`. Each run writes to a new output directory. The compressed JSONL graph retains the declaration, its owning project module, and its direct dependencies. In the report, `outside_roots` includes theorems with a recognized source header and compiler range. A missing range leaves that theorem outside the source-level inventory.

In this example the typed scanner reports `same-statement`: the second proof introduces a local binding, so the two proofs have different stored bodies. Compare them with:

```sh
.lake/build/bin/proof-pairs examples/tiny/.lake/build/lib/lean/Demo/Left.olean \
  examples/tiny/.lake/build/lib/lean/Demo/Right.olean
```

On the [RH m41 revision](https://github.com/leanprover-community/riemann-hypothesis/tree/5cbb17ac392eed2932c2d29cb78c49112895a11d), the public workflow scanned 801 project modules and traced 49,293 declarations from five roots. Its gapped search screened 14,447 located tactic proofs, seeded 2,420 pairs, and nominated 163 for further inspection. Those numbers describe the search space and its output. Each proposed merge still needs verification.

## Why search from coarse to fine?

Suppose a 300-line construction is absent from every selected proof. Factoring three lines out of each of its lemmas first would create work that disappears when the construction is removed. Conversely, two essential proofs may each spend 30 lines constructing the same object. A reachability pass keeps both proofs, but comparing their intermediate conclusions can expose the shared construction.

| Order | What the optimizer looks for | What decides the next step |
| --- | --- | --- |
| 1. Modules and declaration families | Start at the named roots and follow constants in each declaration's type and value. Group disconnected imports and look for declarations used only inside a candidate family. | Check incoming references from retained declarations, source-level commands, registrations, and public interfaces. A lemma can be useful independently of the chosen theorem. |
| 2. Whole proofs | Bucket candidates by statement and proof fingerprints. Resolve names against compiler metadata and compare normalized terms inside a bucket. | The comparison retains binder kinds, dependencies, and argument order. Equal statements may have quite different derivations. A path from the same root to both occurrences establishes where sharing would matter. |
| 3. Shared intermediate derivations | Search for repeated runs of source lines and typed subterms. Work backward from a common conclusion. When the proof below a premise differs, try passing that premise as a lemma argument. | Check that the arguments are in scope at both calls and that the helper is visible through the imports. Count the helper, its arguments, and every replacement. Repeated tactic text alone is only a lead. |
| 4. Local bindings and steps | On the surviving source, look for unused local facts, duplicate hypotheses, forwarding lemmas, and administrative equality steps. | Check elaborated uses, including implicit arguments and instances. Revisit these sites after settling an enclosing change so the same savings are counted once. |

Within each level, prefer the largest credible **net** saving. A useful extraction can grow temporarily while the new lemma and old proofs coexist. Evaluate the complete patch. Source lines and bytes describe the human-facing change. The union of distinct expressions across affected proof bodies measures structural sharing and can move differently. Record the modules and roots used for a measurement. For a proposed or revised proof, we also compare elaboration heartbeats for the complete changed declarations with Mathlib’s `#count_heartbeats in`, using the same Lean toolchain, dependencies, imports and options. Patch totals include added helpers and removed declarations. We keep the comparison in the research record and report it upstream when requested. A local reduction by itself gives no timing result or whole-library size bound.

### Search, rewriting, and validation

- **Find candidates cheaply.** The declaration census caches compiled artifacts by content. Contiguous duplicate search uses a rolling fingerprint and a rightmost minimum in each window. The gapped search separately uses lines specific to a pair of reachable proofs to seed a sequence comparison. It can find two matching runs on opposite sides of a different intermediate step. Both prefilters have limited recall. [Census](tools/census.py) · [Contiguous runs](tools/long_duplicates.py) · [Gapped runs](tools/gapped_runs.py)
- **Verify the boundary.** The linked graph follows references in the imported Lean environment. The source index additionally resolves named uses, including uses that disappear during elaboration. Compute both witnesses for a proposed same-root extraction. Check retained interfaces and registrations separately before deleting anything. [Linked roots](tools/LinkedRoots.lean) · [Root witnesses](tools/root_paths.py) · [Exclusive families](tools/unreferenced_family.py)
- **Try a replacement at its original sites.** The extractor closes a local conclusion over its dependencies, places a helper where its callers can see it, and compiles edited modules in an isolated directory. The strict replay path unfolds the new helper and permitted auxiliaries, reduces administrative applications and lets, and compares the resulting expressions against the originals. It emits an accepted patch only after the whole change reduces source lines, bytes, and the measured proof DAG. A size-rejected construction trial leaves the proposed sources in its trial directory and the signed savings in `report.json` (before minus after). More ambitious mathematical rewrites can pass Lean and preserve the argument without satisfying strict replay; report their evidence separately. [Source extractor](tools/share_construction.py) · [Compiled comparison and replay](tools/ProofPairs.lean) · [Parameterized subterm search](tools/ReverseShare.lean)
- **Check the contribution against its destination.** Start with the current upstream default branch. Inspect the actual diffs of open PRs and pending merge batches for overlap. Batch related edits and locally build the affected modules. Read the finished mathematical argument before submitting it. A shorter proof that hides a useful construction or removes a useful independent lemma can be a poor contribution. Upstream CI and maintainer review remain part of the target project's process.

For an extraction experiment, run from the **target project's** directory, using its source, matching compiled library and Lake environment. Set `FLOW` to the optimizer checkout and provide the candidate modules in import order:

```sh
lake env python3 "$FLOW/tools/share_construction.py" src .lake/build/lib/lean \
  .flow/extraction MyProject.Provider MyProject.Consumer --helper MyProject.sharedStep
```

Pass each project-specific Lean option with a repeated `--lean-arg=...` so compilation uses the same settings as the baseline. The output directory must be new. An experiment can finish with no accepted patch. Inspect its trial results to distinguish a source-size rejection, an unavailable premise, and a failed replay. To see a provably canonical fragment, run `lake env lean theory/EqualityCleanup.lean` in this repository. For labelled equality certificates with fixed endpoints, four rules remove left and right reflexivity units, double symmetry, and symmetry of reflexivity. The Lean development proves that the normal form is reachable and minimizes constructor count in its rule-generated equivalence class. It also gives two distinct terminal results for a different pair of rules. The general RH optimizer makes no global minimality claim. [Checked development](theory/EqualityCleanup.lean)

When a merged change makes a library lemma available, inspect how the surrounding proof uses it. This query lists the direct callers of a declaration that are reachable from one theorem root in the checked graph:

```sh
python3 tools/root_paths.py direct-callers .flow/report/graph.jsonl.gz MyProject.Provider --root MyProject.Main
```

A direct caller gives a place to read. Check whether the lemma supplies a whole derivation there or makes a premise redundant. When generalizing a public statement, check all its callers, including those outside the selected root. Record the source and proof-graph change for the complete rewrite.

To inspect possible upstream overlap, run the read-only command below with GitHub CLI access. The JSON includes same-file patches, every open PR head on the default branch, and the numbers of open `batch/` branches. Use `--hunks-only` for a compact view of touched ranges. Refresh the snapshot before pushing.

```sh
python3 tools/upstream.py OWNER/REPO src/MyProject/Provider.lean --author GITHUB_LOGIN
```

A matching file with a null patch or hunk list still needs inspection. When GitHub omits the patch or lists unexpected files, use the base commit (`base.target.oid`) and the matching PR’s `head` from the report. In the upstream checkout, fetch the PR head if needed. If the fetched SHA differs from the recorded head, refresh the report. With both recorded commits available, compare from their common ancestor, limiting the diff to the relevant path. For a rename, include both filenames.

```sh
git fetch UPSTREAM_REMOTE pull/PR_NUMBER/head
git rev-parse FETCH_HEAD
git diff BASE_SHA...HEAD_SHA -- PATH
```

### Reuse an existing proof at a selected cut

Choose a complete tactic block inside a surviving declaration. At that location, the local hypotheses, instances and imports determine which providers Lean can actually use. The following command tries instance synthesis and then Lean’s library search. It compiles the module again with the explicit suggestion in place of the original block. On the example it replaces four tactic lines with `exact ⟨hp, hq⟩`, saving three lines and 50 UTF-8 bytes.

```sh
python3 tools/provider_site.py examples/tiny Demo.Right examples/tiny/src/Demo/Right.lean 8 11
```

The range is inclusive. Use `--term` for a complete term on separate lines after `:=`, and pass the project's Lean options with `--lean-arg`. A replayed suggestion has a checked call site. A claim that two proofs share the same derivation still requires structural comparison. Before proposing the change, read the diff and measure the affected reachable proof bodies. After a miss, search the documentation of the imported modules using the mathematical names of the construction. A name found in a docstring is a lead to try at the original site. [Provider probe](tools/provider_site.py) · [Result-symbol search](tools/result_providers.py)

For cross-file suggestions, name the proof you want to simplify in an existing rooted report:

```sh
python3 tools/cross_file_providers.py .flow/tiny/graph.jsonl.gz --target Demo.result
```

The command ranks declarations from other modules by the inverse frequency of shared direct references in the graph. It skips private names and internal `._` names as potential providers. It excludes candidates that depend transitively on the target before applying the display limit. An `alreadyReferenced` candidate can shorten an indirect argument. `moduleInTargetClosure` records whether the target already reaches a declaration in that module. Inspect the proposed lemma's statement and try the application at the original site. A library lemma outside the rooted graph can still be found by local Lean search. The tiny example returns an empty list because neither branch cites either of the project declarations used by `Demo.result`. [Cross-file search](tools/cross_file_providers.py)

A retrospective check at the original first proper-action binding in RH #7797 recovered `inferInstance` and replayed the surrounding module, saving seven lines and 520 bytes in that block. The experiment supplied the site. On RH m42b the same library-search strategy failed to close the 25-line Schur monomial surjectivity argument and the 21-line openness argument in the global norm theorem. Both contain substantive intermediate constructions. [Merged coset-integral proof](https://github.com/leanprover-community/riemann-hypothesis/pull/7797/files) · [Schur matrix proof](https://github.com/leanprover-community/riemann-hypothesis/blob/61d870d08d5f6f5cc12f31fe40f5689024ea15ab/src/Lib/GLn/SchurModule/SchurMatrix.lean#L921-L946) · [Global norm proof](https://github.com/leanprover-community/riemann-hypothesis/blob/61d870d08d5f6f5cc12f31fe40f5689024ea15ab/src/Lib/ClassField/Global/NormTheorems.lean#L194-L215)

For a local binding whose source extent is ambiguous, the cascade can ask Lean for tactic ranges and the goals before and after a tactic in the selected declaration. It then removes only the binding, preserving a sibling tactic after a semicolon. The strict checker still recompiles the module and compares the resulting proof term. On RH, removing `hrow` from a line shared with `hcol` made a later `lia` fail. The original proof was kept. [Tactic spans](tools/TacticSpans.lean) · [Local cascade](tools/local_cascade.py)

Repeated constructions can also occur in data terms. Run `python3 tools/shared_terms.py SOURCE.lean COMPILED.ilean` to find long explicit let expressions shared by different declarations in one file. The compiler index identifies their owners. The text comparison ignores whitespace and the name assigned to the expression. A match can still refer to different local variables. Check each original caller for an existing named construction before extracting a helper, then compare the complete patch on the selected theorem roots. [Shared term search](tools/shared_terms.py)


After a larger rewrite, pass `--before PREVIOUS_REPORT_DIRECTORY` to the workflow with the same roots. The `newly_outside_roots` list contains each former owner and name once. Use it on corresponding before/after builds, then check surviving callers and registrations before considering deletion. Independent candidates can run in separate temporary directories with the same imported build products. Compile modules that depend on one another in import order.

For a batch of proposed binding deletions, `check_local_haves.py --jobs N` groups all sites in a module into one scanner call, unpacks the matching artifacts in parallel, and writes the results in a stable order. On 15 newly nominated sites across 12 RH m42b modules, the one-worker and twelve-worker reports were byte-identical. All 15 bindings had a compiled use. Independent module checks can share the same read-only artifact cache and keep temporary products separate. [Batch checker](tools/check_local_haves.py)

A separate m42b application replaced a seven-line derivation of measurable multiplication on the Bessel graph with a single instance binding. This removed six lines and 445 bytes. The affected module’s 42 reachable proof bodies used 37,354 distinct expression nodes before the change and 37,105 after it. The target declaration used 5,256 and 4,086 elaboration heartbeats respectively. This is a module-local measurement. [RH application #8074](https://github.com/leanprover-community/riemann-hypothesis/pull/8074)

### Running the RH workflow across two machines

1. **Pin the inputs.** Read the official default branch and commit from GitHub. Use the same source revision, Lean build inputs and optimizer revision on both workers. Review open PRs and merge batches for edits to the proposed proof. Repeat the overlap check if the upstream head changes. [Upstream comparison](tools/upstream.py)
2. **Choose the next proof.** After checking whole families for removal, start at the final Lean goal of a surviving long derivation. Try an existing lemma at that site under its actual imports and local hypotheses. Cross-file matches on the result symbol or rare shared dependencies can suggest a lemma already used indirectly. If two proofs have different premises but appear to share their remaining steps, test that specific suffix with `share_construction.py --suffix-group`. For a hand-written extraction, draft the helper with its documentation and all caller replacements, including the statements readers need. Compare their total line and UTF-8 byte counts with the base before compiling callers. A draft that grows on both measures can be revised or set aside here. [Provider replay](tools/provider_site.py) · [Suffix extraction](tools/share_construction.py)
3. **Divide independent work.** One machine coordinates candidates and upstream checks. Both compile disjoint candidate batches using separate output directories and compatible read-only build products. A free worker can take the next ready module. Compile a changed provider before its callers, then measure their combined reachable proof bodies. The five-minute RH check-in collects finished work, checks for author requests and replenishes the queue. The check-in and worker dispatch are configured by the operator. [Compilation overlay](tools/module_overlay.py) · [Root paths](tools/root_paths.py)
4. **Submit a complete change.** Review the mathematical argument and the net change in source and proof bodies. Record paired Lean heartbeats for complete changed declarations, including each new or removed helper on its respective side. Keep the comparison local unless the destination requests it. Run the upstream author checks on the finished patch. RH currently asks authors to run `lake exe cache get` followed by `lake build` before opening a PR. Hosted CI, reviewer approval and merging run upstream. Track requests on the current PR head so a queued check or a superseded change does not trigger duplicate work. For a revision, compare with the reviewed head to check its scope and with the PR base to measure the complete simplification. [Revision guidance](skills/flow-proof-optimizer/SKILL.md#measure-and-deliver) · [RH contribution instructions](https://github.com/leanprover-community/riemann-hypothesis/blob/main/AGENTS.md)

## Optional LLM interface

Use a model when the open question is mathematical. For example, do two constructions share a useful invariant, which hypothesis should become an argument, or would the proposed helper make the proof harder to follow? The interface sends one selected candidate through standard input and returns the reviewer's text on standard output. The packet contains theorem names, common roots, and matched line ranges. The optional `--source` flag includes the source between the first and last match on each side.

```sh
# Inspect the exact packet locally.
python3 tools/review.py .flow/tiny/report.json 0 --source examples/tiny/src

# Exercise the adapter contract locally by echoing the packet.
python3 tools/review.py .flow/tiny/report.json 0 --command cat

# Example with a separately installed and configured Claude CLI.
python3 tools/review.py .flow/tiny/report.json 0 --source examples/tiny/src \
  --command claude -p --output-format text --tools "" --no-session-persistence
```

A provider wrapper can use the same contract. Model output is advisory text. When describing a result, credit the search with the candidate it actually found. If reading the source supplied the decisive lemma or a model helped choose it or write the proof, say so when reporting that assistance. Local Lean replay and size measurements check the resulting patch. Use the packet preview to see what you would share with a provider. [Adapter](tools/review.py)

## Bibliography and connections to the implementation

1. **Backward trimming.** Marijn J. H. Heule, Warren A. Hunt Jr., and Nathan Wetzler, *Trimming while Checking Clausal Proofs*, FMCAD 2013, §IV. Their checker starts at the empty clause and marks premises needed to justify it. Our analogous question is which declarations a fixed Lean theorem actually uses. Lean provides elaborated type and value references, while clausal trimming reconstructs reasons by unit propagation. [Paper](https://www.cs.cmu.edu/~mheule/publications/druptrim.pdf)
2. **Finding partial copies.** Saul Schleimer, Daniel S. Wilkerson, and Alex Aiken, *Winnowing: Local Algorithms for Document Fingerprinting*, SIGMOD 2003, Definition 1. Our contiguous-run scanner uses their rightmost-minimum selection rule on sequences of source-line identifiers. Mathematical equivalence and the recall of our complete pipeline require separate evidence. [Paper](https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf)
3. **Sharing proof DAGs.** Simone Fulvio Rollini, Roberto Bruttomesso, Natasha Sharygina, and Aliaksei Tsitovich, *Resolution Proof Transformation for Compression and Interpolation*, Algorithms 8–9. They merge resolution nodes with identical parents and show how transformations can expose further sharing. Our typed comparison must also account for Lean binders, universes, and proof bodies. Coarse-to-fine scheduling here is an engineering choice, with no imported optimality guarantee. [Paper](https://arxiv.org/pdf/1307.2028)
4. **Parameterizing the differences.** Frank Pfenning, *Unification and Anti-Unification in the Calculus of Constructions*, LICS 1991. A least general generalization can describe what two proofs share in the paper's higher-order pattern fragment. Our extractor searches a restricted set of local constructions and tests the proposed parameters at the call sites. It does not compute a general higher-order anti-unifier. [Paper](https://www.cs.cmu.edu/~fp/papers/lics91.pdf)
5. **The scope of a canonical form.** Aaron Stump and Li-Yang Tan, *The Algebra of Equality Proofs*, RTA 2005, study a restricted equality-proof algebra and the role of independent assumptions. Arthur F. Ramos, Ruy J. G. B. de Queiroz, and Anjolina G. de Oliveira, *On the Identity Type as the Type of Computational Paths*, §4, give explicit reductions involving symmetry, transitivity, and reflexivity. These are precedents for stating the generators and the cost model when claiming a canonical result. [Stump and Tan](https://cshub.bc.edu/stumpaa/papers/rta05.pdf) · [Ramos et al.](https://arxiv.org/pdf/1504.04759)
6. **Checking proposals.** Leonardo de Moura and Sebastian Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE 2021. Lean's elaborator and kernel let a search procedure propose a readable replacement and have Lean check its type. Flow adds the separate structural comparison and net-size measurements described above. [Paper](https://lean-lang.org/papers/lean4.pdf)

7. **Tactic-state pruning and replay.** Daniel Selsam’s Lean 3 cleaner in OpenAI’s lean-gym tracks the continuation goals when deleting a tactic region. Meta’s Evariste documents how a hypothesis can guide later tactics even when it disappears from the final term. Flow uses Lean 4 tactic information and its own replay implementation. [lean-gym source](https://github.com/openai/lean-gym/blob/1585ac4d2e56a1ceb72243ce859645b9d0069d34/src/tools/shrink_proof.lean) · [Evariste source](https://github.com/facebookresearch/Evariste/blob/ef43511f2d234bcb28e380388b8fe0d06a4d93a7/formal/runtime_loaded_lean_files/cleaning_utils/v1/useless_tactics_removal.lean)
8. **Dependency restructuring and retrieval.** The LeanLean study of 64 repositories distinguishes source compression from elaboration cost. Anthropic’s FLT report describes the Columbia team’s Prove2Me interface for navigating statements and their descriptions. Flow uses documentation for discovery and Lean’s own library search to test a candidate in context. [LeanLean](https://www.sri.inf.ethz.ch/publications/rognvaldsson2026leanlean) · [FLT report](https://www.anthropic.com/research/formalizing-fermats-last-theorem) · [Lean library search](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/Lean/Meta/Tactic/LibrarySearch.lean)

## Accepted applications in the Riemann Hypothesis project

Four examples show why the useful unit of work varies. Removing an unused Fock pairing block saved **372 source lines** while retaining the public theorem. In partial Hecke duality, applying the forward implication twice with swapped indices and the dual-lattice involution removed the separate converse calculation. In the Hodge–Tate cup projections, two results share the same objectwise splitting. The Fock vacuum refactor provides an example with structural replay: specializing a single proof at both call sites removed 82 source lines and reduced the union of the two measured proof bodies from 32,151 to 24,207 expression nodes. [#1337](https://github.com/leanprover-community/riemann-hypothesis/pull/1337) · [#7344](https://github.com/leanprover-community/riemann-hypothesis/pull/7344) · [#7709](https://github.com/leanprover-community/riemann-hypothesis/pull/7709) · [#4575](https://github.com/leanprover-community/riemann-hypothesis/pull/4575)

As of December 4, 2026 (UTC), GitHub records **400 merged upstream PRs** from this workflow. We checked their merge commits against both histories. The earlier default-branch history is now preserved on `alpoge`, so the base label displayed by GitHub alone would give a misleading breakdown. These are tool-assisted contributions across successive versions. The list includes proposals that needed mathematical review or an individually written replacement.

<details>
<summary>Current main history · 337 merged PRs</summary>

| PR | Accepted change |
| --- | --- |
| [#5628](https://github.com/leanprover-community/riemann-hypothesis/pull/5628) | Infer the step function properties in TopFloor |
| [#5650](https://github.com/leanprover-community/riemann-hypothesis/pull/5650) | Remove unused steps from the Eigenspace proofs |
| [#5658](https://github.com/leanprover-community/riemann-hypothesis/pull/5658) | Reuse the reduction of a matrix at a split place |
| [#5662](https://github.com/leanprover-community/riemann-hypothesis/pull/5662) | Use the transposed lift definition in the first path |
| [#5962](https://github.com/leanprover-community/riemann-hypothesis/pull/5962) | Share the monic integrality argument in CrystallineRings |
| [#6086](https://github.com/leanprover-community/riemann-hypothesis/pull/6086) | Remove the unused proof of discreteness for quotient modules |
| [#6183](https://github.com/leanprover-community/riemann-hypothesis/pull/6183) | Share the generator induction for the exterior algebra functor |
| [#6249](https://github.com/leanprover-community/riemann-hypothesis/pull/6249) | Use the Bessel stabilizer factor directly in the frame proofs |
| [#6287](https://github.com/leanprover-community/riemann-hypothesis/pull/6287) | Reuse Ext naturality in long exact sequence comparisons |
| [#6339](https://github.com/leanprover-community/riemann-hypothesis/pull/6339) | Derive the raising and lowering coefficient identities together |
| [#6368](https://github.com/leanprover-community/riemann-hypothesis/pull/6368) | Deduce right-block unitary membership by swapping the summands |
| [#6404](https://github.com/leanprover-community/riemann-hypothesis/pull/6404) | Share the plane descent argument for the two cone integrals |
| [#6446](https://github.com/leanprover-community/riemann-hypothesis/pull/6446) | Share the point mass factorization for block kernels |
| [#6470](https://github.com/leanprover-community/riemann-hypothesis/pull/6470) | Share the support argument for nonzero frame pivots |
| [#6504](https://github.com/leanprover-community/riemann-hypothesis/pull/6504) | Reuse the inverse law for the hyperbolic frame matrices |
| [#6513](https://github.com/leanprover-community/riemann-hypothesis/pull/6513) | Reuse continuity of characteristic polynomial coefficients |
| [#6543](https://github.com/leanprover-community/riemann-hypothesis/pull/6543) | Use the star involution for the reverse Weyl matrix product |
| [#6638](https://github.com/leanprover-community/riemann-hypothesis/pull/6638) | Share nonvanishing of the denominator in the holomorphic minor formulas |
| [#6649](https://github.com/leanprover-community/riemann-hypothesis/pull/6649) | Share the pole bound for deep points in the cup coboundary proofs |
| [#6701](https://github.com/leanprover-community/riemann-hypothesis/pull/6701) | Reuse coefficient-map powers in the polynomial twisted norm |
| [#6716](https://github.com/leanprover-community/riemann-hypothesis/pull/6716) | Use the Levi action on frames in the two rank-one scaling identities |
| [#6775](https://github.com/leanprover-community/riemann-hypothesis/pull/6775) | Reuse the target-parameter gap on both sides of a grid centre |
| [#6796](https://github.com/leanprover-community/riemann-hypothesis/pull/6796) | Deduce the multinomial exponent bound from the defect threshold estimate |
| [#6825](https://github.com/leanprover-community/riemann-hypothesis/pull/6825) | Apply the square laws directly to the expanded triangle lifts |
| [#6896](https://github.com/leanprover-community/riemann-hypothesis/pull/6896) | Derive deep points for nonpositive jumps from the gap lemma |
| [#6912](https://github.com/leanprover-community/riemann-hypothesis/pull/6912) | Share the conjugate tame generator in split-prime reciprocity |
| [#6923](https://github.com/leanprover-community/riemann-hypothesis/pull/6923) | Share the monomial lowering identity across lift-ideal levels |
| [#7038](https://github.com/leanprover-community/riemann-hypothesis/pull/7038) | Share the basis-entry form of the survival identity |
| [#7056](https://github.com/leanprover-community/riemann-hypothesis/pull/7056) | Share the archimedean estimate for frame indices |
| [#7068](https://github.com/leanprover-community/riemann-hypothesis/pull/7068) | Apply the four-block pairing formula in the class sum |
| [#7083](https://github.com/leanprover-community/riemann-hypothesis/pull/7083) | Share basis coordinates in the two theta decay bounds |
| [#7145](https://github.com/leanprover-community/riemann-hypothesis/pull/7145) | Share the generator formulas for the perfect-line projection |
| [#7185](https://github.com/leanprover-community/riemann-hypothesis/pull/7185) | Share the coefficient scaling calculation in Hecke transfer |
| [#7251](https://github.com/leanprover-community/riemann-hypothesis/pull/7251) | Use adelic unfolding directly after factoring the tent integrand |
| [#7274](https://github.com/leanprover-community/riemann-hypothesis/pull/7274) | Use the explicit integral representative in the trace limit proof |
| [#7311](https://github.com/leanprover-community/riemann-hypothesis/pull/7311) | Give the monomial exponent map explicitly for one-row Schur matrices |
| [#7325](https://github.com/leanprover-community/riemann-hypothesis/pull/7325) | Specialize the split basis to one hyperbolic pair |
| [#7344](https://github.com/leanprover-community/riemann-hypothesis/pull/7344) | Use involutivity for the converse in partial Hecke duality |
| [#7377](https://github.com/leanprover-community/riemann-hypothesis/pull/7377) | Share the matrix products for opposite line shifts |
| [#7409](https://github.com/leanprover-community/riemann-hypothesis/pull/7409) | Simplify the rank calculations in hyperbolic plane descent |
| [#7479](https://github.com/leanprover-community/riemann-hypothesis/pull/7479) | Share the scaled discriminant bound for near pairs |
| [#7519](https://github.com/leanprover-community/riemann-hypothesis/pull/7519) | Use the individual Galois restriction lemmas at single-result callers |
| [#7544](https://github.com/leanprover-community/riemann-hypothesis/pull/7544) | Share the level-zero step calculation for deep points |
| [#7563](https://github.com/leanprover-community/riemann-hypothesis/pull/7563) | Remove the unused reflection identity for the matrix logarithm integrand |
| [#7622](https://github.com/leanprover-community/riemann-hypothesis/pull/7622) | Use the Bessel frame-column criterion for the simple-root sum |
| [#7640](https://github.com/leanprover-community/riemann-hypothesis/pull/7640) | Read the Bessel frame coefficients directly from the isotropic rows |
| [#7690](https://github.com/leanprover-community/riemann-hypothesis/pull/7690) | Share the monic residue evaluation for opposite nodes |
| [#7709](https://github.com/leanprover-community/riemann-hypothesis/pull/7709) | Share the objectwise splitting in the two Hodge–Tate cup projections |
| [#7752](https://github.com/leanprover-community/riemann-hypothesis/pull/7752) | Use the open character kernel in the local norm criterion |
| [#7797](https://github.com/leanprover-community/riemann-hypothesis/pull/7797) | Reuse the proper-action instances in the coset integral |
| [#7826](https://github.com/leanprover-community/riemann-hypothesis/pull/7826) | Use the zero-section retraction and functoriality of evaluation |
| [#7899](https://github.com/leanprover-community/riemann-hypothesis/pull/7899) | Share the pair-indexed sum estimate for remaining terms |
| [#8074](https://github.com/leanprover-community/riemann-hypothesis/pull/8074) | Use measurable multiplication on the Bessel graph in the integral |
| [#8132](https://github.com/leanprover-community/riemann-hypothesis/pull/8132) | Share the middle and reversed-index facts for string frames |
| [#8210](https://github.com/leanprover-community/riemann-hypothesis/pull/8210) | Share the entrywise second-moment calculation |
| [#8218](https://github.com/leanprover-community/riemann-hypothesis/pull/8218) | Share the block-column identity for the position stabilizer |
| [#8233](https://github.com/leanprover-community/riemann-hypothesis/pull/8233) | Share the dot-product calculation for congruent frame lifts |
| [#8254](https://github.com/leanprover-community/riemann-hypothesis/pull/8254) | Compute the Bessel graph action on the definite frame |
| [#8313](https://github.com/leanprover-community/riemann-hypothesis/pull/8313) | Apply the Rallis kernel criterion directly to the single lift |
| [#8330](https://github.com/leanprover-community/riemann-hypothesis/pull/8330) | Use the radical parameter directly in splitting projector recovery |
| [#8344](https://github.com/leanprover-community/riemann-hypothesis/pull/8344) | Evaluate the diagonal determinant in partial Hecke duality |
| [#8346](https://github.com/leanprover-community/riemann-hypothesis/pull/8346) | Share the finite-place integrality argument for hermitian pairings |
| [#8386](https://github.com/leanprover-community/riemann-hypothesis/pull/8386) | Share the sign-case calculation in the Frobenius cycle root lemma |
| [#8408](https://github.com/leanprover-community/riemann-hypothesis/pull/8408) | refactor(Lib/PadicComparison/HodgeTate): share the Yoneda composition step |
| [#8434](https://github.com/leanprover-community/riemann-hypothesis/pull/8434) | refactor(Lib/Adelic/QuotientMeasure): share the coset measure unfolding in integration in stages |
| [#8492](https://github.com/leanprover-community/riemann-hypothesis/pull/8492) | refactor(New/Spanning/Bessel): share the open-cell determinant bound |
| [#8510](https://github.com/leanprover-community/riemann-hypothesis/pull/8510) | refactor(Lib/Shimura/Eigenspace): reuse the tower model instances |
| [#8526](https://github.com/leanprover-community/riemann-hypothesis/pull/8526) | refactor(New/Spanning/Bessel): reuse the Bessel graph measure instances |
| [#8579](https://github.com/leanprover-community/riemann-hypothesis/pull/8579) | refactor(ClassField): use the local Galois lemma for decomposition groups |
| [#8589](https://github.com/leanprover-community/riemann-hypothesis/pull/8589) | refactor(ClassField): use the existence and density lemmas for Frobenius |
| [#8640](https://github.com/leanprover-community/riemann-hypothesis/pull/8640) | refactor(New/Spanning): choose the block data directly in FixedLines |
| [#8653](https://github.com/leanprover-community/riemann-hypothesis/pull/8653) | refactor(Lib/Weil): use the integral and convolution witnesses directly |
| [#8658](https://github.com/leanprover-community/riemann-hypothesis/pull/8658) | refactor: use the double-coset transporter lemma directly |
| [#8682](https://github.com/leanprover-community/riemann-hypothesis/pull/8682) | Share the integral factorization for orthogonal sums in the model inner product and the Weil action |
| [#8707](https://github.com/leanprover-community/riemann-hypothesis/pull/8707) | refactor(Lib/PadicComparison): reuse exactness of the split product sequence |
| [#8721](https://github.com/leanprover-community/riemann-hypothesis/pull/8721) | refactor(Lib/General/Groups): factor entrywise descent for unitary matrices |
| [#8728](https://github.com/leanprover-community/riemann-hypothesis/pull/8728) | refactor(Lib): use component formulas for the standard rational embedding |
| [#8748](https://github.com/leanprover-community/riemann-hypothesis/pull/8748) | refactor(Lib/Adelic): use the Galois action on finite adeles for powers and inverses |
| [#8761](https://github.com/leanprover-community/riemann-hypothesis/pull/8761) | refactor(Lib): share the unit-lifting argument for integral matrices and finite ideles |
| [#8790](https://github.com/leanprover-community/riemann-hypothesis/pull/8790) | refactor(Lib/Adelic): share the infinite-place Gram identity for adelic frames |
| [#8847](https://github.com/leanprover-community/riemann-hypothesis/pull/8847) | refactor(New/Congruences): share the common-denominator argument for Selmer and Ribet cocycles |
| [#8867](https://github.com/leanprover-community/riemann-hypothesis/pull/8867) | refactor(Lib/GaloisRep/BaseChange): share the Bézout inverse calculation in the global root proof |
| [#8873](https://github.com/leanprover-community/riemann-hypothesis/pull/8873) | refactor(Lib/GaloisRep/BaseChange): use the finite-adele presentations in global root gluing |
| [#8903](https://github.com/leanprover-community/riemann-hypothesis/pull/8903) | refactor(New/Congruences): reuse division by E in the power series expansion |
| [#8929](https://github.com/leanprover-community/riemann-hypothesis/pull/8929) | refactor(New/Congruences): reuse the determinant identity in the Ribet argument |
| [#8937](https://github.com/leanprover-community/riemann-hypothesis/pull/8937) | refactor(New): share the Gaussian integral formula for polynomial jets |
| [#8990](https://github.com/leanprover-community/riemann-hypothesis/pull/8990) | refactor(New/UpperBound): use Mathlib’s ring homomorphism lemmas in Depth |
| [#9058](https://github.com/leanprover-community/riemann-hypothesis/pull/9058) | refactor(Lib/Shimura): share the level criterion for translated moduli points |
| [#9092](https://github.com/leanprover-community/riemann-hypothesis/pull/9092) | refactor(Lib/Cohomology/Etale): share restriction laws for cohomology comparisons |
| [#9105](https://github.com/leanprover-community/riemann-hypothesis/pull/9105) | refactor(DecompositionCompletion): identify the common fixed subfield |
| [#9106](https://github.com/leanprover-community/riemann-hypothesis/pull/9106) | refactor(PerfectLine): evaluate sections uniformly on generators |
| [#9110](https://github.com/leanprover-community/riemann-hypothesis/pull/9110) | refactor(PeriodMatrixBasis): lift the adjugate row identity once |
| [#9111](https://github.com/leanprover-community/riemann-hypothesis/pull/9111) | refactor(RealTheta): derive the coordinate pairing from the splitting identity |
| [#9113](https://github.com/leanprover-community/riemann-hypothesis/pull/9113) | refactor(IsotropicSplitting): exchange frames in the dual coordinate identities |
| [#9116](https://github.com/leanprover-community/riemann-hypothesis/pull/9116) | refactor(IsotropicSplitting): reuse the inverse action on a frame |
| [#9129](https://github.com/leanprover-community/riemann-hypothesis/pull/9129) | refactor(UnimodularCoefficients): specialize the closure identity to the center |
| [#9152](https://github.com/leanprover-community/riemann-hypothesis/pull/9152) | refactor: share the translated theta-square identity |
| [#9160](https://github.com/leanprover-community/riemann-hypothesis/pull/9160) | refactor: prove compact support in frame coordinates |
| [#9171](https://github.com/leanprover-community/riemann-hypothesis/pull/9171) | refactor: read the adjugate identity through the scalar algebra map |
| [#9175](https://github.com/leanprover-community/riemann-hypothesis/pull/9175) | refactor: share the opposite-row formula for split Gram products |
| [#9191](https://github.com/leanprover-community/riemann-hypothesis/pull/9191) | refactor: compute the orthogonal lift pairings through the link |
| [#9196](https://github.com/leanprover-community/riemann-hypothesis/pull/9196) | refactor: share the integral change of saturated lattice basis |
| [#9213](https://github.com/leanprover-community/riemann-hypothesis/pull/9213) | refactor: derive the Flensted-Jensen shift from triangular equivariance |
| [#9260](https://github.com/leanprover-community/riemann-hypothesis/pull/9260) | refactor(New/Congruences): use the generator span in Ribet’s construction |
| [#9303](https://github.com/leanprover-community/riemann-hypothesis/pull/9303) | refactor(Lib/Adelic): share the class integral formula for archimedean averages |
| [#9318](https://github.com/leanprover-community/riemann-hypothesis/pull/9318) | refactor(New/Derivatives/Sharpness): reuse integral rescaling for bounded p-adic linear forms |
| [#9328](https://github.com/leanprover-community/riemann-hypothesis/pull/9328) | refactor(New/Spanning): share rank–nullity for frame orthogonal complements |
| [#9438](https://github.com/leanprover-community/riemann-hypothesis/pull/9438) | refactor(DiscreteSeries): use the support of the signed adjoint in the highest-vector argument |
| [#9456](https://github.com/leanprover-community/riemann-hypothesis/pull/9456) | refactor: use the maximal compact block construction for isotropic frames |
| [#9476](https://github.com/leanprover-community/riemann-hypothesis/pull/9476) | refactor(New/Derivatives): share the cyclotomic derivative calculation |
| [#9483](https://github.com/leanprover-community/riemann-hypothesis/pull/9483) | refactor(Lib/Cohomology): share the Nakayama step for reduced coincidences |
| [#9491](https://github.com/leanprover-community/riemann-hypothesis/pull/9491) | refactor: share the idelic description of the trace dual |
| [#9510](https://github.com/leanprover-community/riemann-hypothesis/pull/9510) | refactor(Lib/GaloisRep): share the support argument for local translates |
| [#9527](https://github.com/leanprover-community/riemann-hypothesis/pull/9527) | refactor: use unbounded integer multiples in the pro-Iwahori intersection |
| [#9530](https://github.com/leanprover-community/riemann-hypothesis/pull/9530) | refactor: share the integral hyperbolic pairs in two Gram bases |
| [#9536](https://github.com/leanprover-community/riemann-hypothesis/pull/9536) | refactor(New/OneLift): share the integral matrix of a divided lattice |
| [#9552](https://github.com/leanprover-community/riemann-hypothesis/pull/9552) | refactor(New/Spanning): share the coordinate pairing in Bessel orthogonality |
| [#9579](https://github.com/leanprover-community/riemann-hypothesis/pull/9579) | refactor(Lib/GaloisRep): share the semiprime span projection argument |
| [#9590](https://github.com/leanprover-community/riemann-hypothesis/pull/9590) | refactor(Lib/SiegelWeil): use the open support of the vacuum coefficient |
| [#9597](https://github.com/leanprover-community/riemann-hypothesis/pull/9597) | refactor(New/OneLift): apply the test column criterion at every place |
| [#9608](https://github.com/leanprover-community/riemann-hypothesis/pull/9608) | refactor(New/Spanning): use orthonormal basis columns for the Bessel frame |
| [#9614](https://github.com/leanprover-community/riemann-hypothesis/pull/9614) | refactor(New/Spanning): share the Gram matrix of the Bessel frame |
| [#9619](https://github.com/leanprover-community/riemann-hypothesis/pull/9619) | refactor(New/Derivatives): factor the tight-frame geometric sum using Tau Ceti |
| [#9630](https://github.com/leanprover-community/riemann-hypothesis/pull/9630) | refactor: share volume preservation for changes of Gram coordinates |
| [#9651](https://github.com/leanprover-community/riemann-hypothesis/pull/9651) | refactor(New/Spanning): share the support argument for lower-floor integrals |
| [#9662](https://github.com/leanprover-community/riemann-hypothesis/pull/9662) | refactor(Determinant): share the change of basis for equal inverse rows |
| [#9745](https://github.com/leanprover-community/riemann-hypothesis/pull/9745) | refactor(Lib/Weil): use the scalar action on the lattice quotient |
| [#9750](https://github.com/leanprover-community/riemann-hypothesis/pull/9750) | refactor: use adjoin_le in the Stickelberger bound |
| [#9756](https://github.com/leanprover-community/riemann-hypothesis/pull/9756) | refactor(New/UpperBound): use base change for the letter representation |
| [#9765](https://github.com/leanprover-community/riemann-hypothesis/pull/9765) | refactor(Lib/ClassField): identify the kernel of Galois restriction |
| [#9782](https://github.com/leanprover-community/riemann-hypothesis/pull/9782) | refactor(OneLift): recover integral coordinates from the Gram matrix |
| [#9785](https://github.com/leanprover-community/riemann-hypothesis/pull/9785) | refactor(Lib/Adelic/Witt): share the Gram identity for isotropic frames |
| [#9793](https://github.com/leanprover-community/riemann-hypothesis/pull/9793) | refactor: use the endpoint power bound in Mellin integrals |
| [#9796](https://github.com/leanprover-community/riemann-hypothesis/pull/9796) | refactor: share the Frobenius trace limit for attached representations |
| [#9803](https://github.com/leanprover-community/riemann-hypothesis/pull/9803) | refactor(Lib/LocalGL): use the hyperplane subgroup in the label character proof |
| [#9806](https://github.com/leanprover-community/riemann-hypothesis/pull/9806) | refactor(Lib/GLn): share the coordinate lift for the two hook numbers |
| [#9813](https://github.com/leanprover-community/riemann-hypothesis/pull/9813) | refactor: use scalar residue equality in the primitivity proof |
| [#9815](https://github.com/leanprover-community/riemann-hypothesis/pull/9815) | refactor: reuse the evaluation formula for integral matrix lifts |
| [#9819](https://github.com/leanprover-community/riemann-hypothesis/pull/9819) | refactor(New/Spanning): share the frame coordinate scaling identity |
| [#9823](https://github.com/leanprover-community/riemann-hypothesis/pull/9823) | refactor(Lib/Weil/Fock): use the equalizer of the vacuum functionals |
| [#9829](https://github.com/leanprover-community/riemann-hypothesis/pull/9829) | refactor(Lib/Weil/DualPair): share the product rule for sign-block minors |
| [#9837](https://github.com/leanprover-community/riemann-hypothesis/pull/9837) | refactor: reuse the block left inverse in a kernel extension |
| [#9840](https://github.com/leanprover-community/riemann-hypothesis/pull/9840) | refactor: use degree bounds for Bessel string-map agreement |
| [#9877](https://github.com/leanprover-community/riemann-hypothesis/pull/9877) | refactor(Adelic): share the projection identity for supported elements |
| [#9906](https://github.com/leanprover-community/riemann-hypothesis/pull/9906) | refactor(New/Spanning/Frames): share the pivot integral bound |
| [#10127](https://github.com/leanprover-community/riemann-hypothesis/pull/10127) | refactor(Lib/Adelic/QuotientMeasure): reuse the proper-action orbit cutoff |
| [#10130](https://github.com/leanprover-community/riemann-hypothesis/pull/10130) | refactor(Lib/DiscreteSeries/Holomorphic): use upper half-plane periodicity for transvections |
| [#10170](https://github.com/leanprover-community/riemann-hypothesis/pull/10170) | refactor(Lib/PadicHodge): map matrix-vector products in Hodge coordinates |
| [#10208](https://github.com/leanprover-community/riemann-hypothesis/pull/10208) | refactor(Lib/Shimura/Uniformisation): use the affine dominance criterion for valuative arcs |
| [#10302](https://github.com/leanprover-community/riemann-hypothesis/pull/10302) | refactor(Lib/PadicHodge): share the Galois action on tilt coordinates |
| [#10330](https://github.com/leanprover-community/riemann-hypothesis/pull/10330) | refactor(Lib/Weil/Periods): deduce Bessel row additivity from graded multiplication |
| [#10360](https://github.com/leanprover-community/riemann-hypothesis/pull/10360) | refactor(Lib/General/LinearAlgebra): clear columns by transposing row reduction |
| [#10388](https://github.com/leanprover-community/riemann-hypothesis/pull/10388) | refactor(New/Congruences): use the matrix polynomial equivalence on scalar matrices |
| [#10425](https://github.com/leanprover-community/riemann-hypothesis/pull/10425) | refactor(Lib/PadicHodge/Kisin): transport separatedness along the chart algebra map |
| [#10502](https://github.com/leanprover-community/riemann-hypothesis/pull/10502) | refactor(Lib/PadicComparison/Descent): use the Witt ideal criterion for the Fontaine kernel |
| [#10606](https://github.com/leanprover-community/riemann-hypothesis/pull/10606) | refactor(Lib/SiegelWeil): descend properness through polar coordinates |
| [#10629](https://github.com/leanprover-community/riemann-hypothesis/pull/10629) | refactor(Lib/General/NumberTheory): commute conjugation with polynomial evaluation |
| [#10656](https://github.com/leanprover-community/riemann-hypothesis/pull/10656) | refactor(New/Spanning): use the affine coordinate embedding in the Bessel integral |
| [#10679](https://github.com/leanprover-community/riemann-hypothesis/pull/10679) | refactor(Lib/Adelic): read the norm of a local idele off its local factors |
| [#10696](https://github.com/leanprover-community/riemann-hypothesis/pull/10696) | refactor(Lib/SiegelWeil): use the Levi block formula for continuity |
| [#10771](https://github.com/leanprover-community/riemann-hypothesis/pull/10771) | refactor(New/UpperBound): share the monomial expansion under a ring map |
| [#10809](https://github.com/leanprover-community/riemann-hypothesis/pull/10809) | refactor(Lib/Adelic): share the integrality test at a single place |
| [#10859](https://github.com/leanprover-community/riemann-hypothesis/pull/10859) | refactor(Lib/PadicHodge): use adic completeness of the tilt |
| [#10868](https://github.com/leanprover-community/riemann-hypothesis/pull/10868) | refactor(Lib/GaloisRep): use disjoint support for integral translations |
| [#10872](https://github.com/leanprover-community/riemann-hypothesis/pull/10872) | refactor(New/Derivatives): simplify the linear form on one copy |
| [#10895](https://github.com/leanprover-community/riemann-hypothesis/pull/10895) | refactor(Lib/GaloisRep/BaseChange): use disjoint supports for the remaining places |
| [#10896](https://github.com/leanprover-community/riemann-hypothesis/pull/10896) | refactor(Lib/GaloisRep/BaseChange): simplify the inertia argument on integral adeles |
| [#10923](https://github.com/leanprover-community/riemann-hypothesis/pull/10923) | refactor(New/Congruences): identify the idempotent of the empty block |
| [#10931](https://github.com/leanprover-community/riemann-hypothesis/pull/10931) | refactor(Lib/SiegelWeil): read the skew adele bound from single-place integrality |
| [#10933](https://github.com/leanprover-community/riemann-hypothesis/pull/10933) | refactor(New/Spanning/Bessel): derive coefficient reproduction from Schur orthogonality |
| [#10935](https://github.com/leanprover-community/riemann-hypothesis/pull/10935) | refactor(New/Spanning/Unfolding): use the local Bessel formulas directly |
| [#10975](https://github.com/leanprover-community/riemann-hypothesis/pull/10975) | refactor(Lib/General/Algebra): embed a field in its perfect closure |
| [#10990](https://github.com/leanprover-community/riemann-hypothesis/pull/10990) | refactor(Lib/DiscreteSeries/Bruhat): use the split Gram column in the Heisenberg pairing |
| [#11024](https://github.com/leanprover-community/riemann-hypothesis/pull/11024) | refactor(Lib/General/NumberTheory): use the valuation homomorphism for multiset products |
| [#11031](https://github.com/leanprover-community/riemann-hypothesis/pull/11031) | refactor(Lib/Adelic/Witt): use the dual frame action in the radical center formula |
| [#11036](https://github.com/leanprover-community/riemann-hypothesis/pull/11036) | refactor(Lib/GaloisRep): check eventual eigenspace membership on finite generators |
| [#11066](https://github.com/leanprover-community/riemann-hypothesis/pull/11066) | refactor(Lib/GLn/Dual): apply the Cartan intertwining identity directly |
| [#11071](https://github.com/leanprover-community/riemann-hypothesis/pull/11071) | refactor(New): reuse scale_grind for four exponent bounds |
| [#11094](https://github.com/leanprover-community/riemann-hypothesis/pull/11094) | refactor(Lib/Adelic/TraceFormula): state the finite part of the conjugate directly in charpoly_atPlace_conj_ratEmbed |
| [#11106](https://github.com/leanprover-community/riemann-hypothesis/pull/11106) | refactor(New/Spanning/Bessel): use the one-sided inverse for the lattice basis |
| [#11108](https://github.com/leanprover-community/riemann-hypothesis/pull/11108) | refactor(New/Spanning): use dense range induction for the column lattice span |
| [#11116](https://github.com/leanprover-community/riemann-hypothesis/pull/11116) | refactor(Lib/Cyclotomic): state the fractional-part distribution in closed form |
| [#11120](https://github.com/leanprover-community/riemann-hypothesis/pull/11120) | refactor(Lib/SiegelWeil): compare the central translation place by place |
| [#11126](https://github.com/leanprover-community/riemann-hypothesis/pull/11126) | refactor(New/Spanning): compose the chart maps for the top floor quadric |
| [#11137](https://github.com/leanprover-community/riemann-hypothesis/pull/11137) | refactor(New/Spanning): apply the box bounds directly to both depth weights |
| [#11236](https://github.com/leanprover-community/riemann-hypothesis/pull/11236) | refactor(Lib/Adelic/TraceFormula): evaluate the lifted residue coefficient directly |
| [#11299](https://github.com/leanprover-community/riemann-hypothesis/pull/11299) | refactor(New/UpperBound): evaluate scalar invariance of the source form directly |
| [#11352](https://github.com/leanprover-community/riemann-hypothesis/pull/11352) | refactor(New/Spanning/Bessel): share conjugation of matrix coefficients |
| [#11387](https://github.com/leanprover-community/riemann-hypothesis/pull/11387) | refactor(New/OneLift): deduce integrality by evaluating the integral measure |
| [#11399](https://github.com/leanprover-community/riemann-hypothesis/pull/11399) | refactor(Lib/Weil): obtain the frame identity by inverting its Gram matrix |
| [#11413](https://github.com/leanprover-community/riemann-hypothesis/pull/11413) | refactor(New/Spanning): realize the column lattice by linear combinations |
| [#11433](https://github.com/leanprover-community/riemann-hypothesis/pull/11433) | refactor(Lib/General/Algebra): define Ribet cocycles by relation kernels |
| [#11478](https://github.com/leanprover-community/riemann-hypothesis/pull/11478) | refactor(Lib/General/Algebra): share the torsion range argument for Selmer and Ribet cocycles |
| [#11498](https://github.com/leanprover-community/riemann-hypothesis/pull/11498) | refactor(Lib/PadicComparison/HodgeTate): use naturality of scaling on forms |
| [#11504](https://github.com/leanprover-community/riemann-hypothesis/pull/11504) | refactor(Lib/PadicHodge/Crystalline): detect jumps among the spanning forms |
| [#11522](https://github.com/leanprover-community/riemann-hypothesis/pull/11522) | refactor(Lib/DiscreteSeries/Bruhat): share the dual column of a Heisenberg element |
| [#11544](https://github.com/leanprover-community/riemann-hypothesis/pull/11544) | refactor(Lib/PadicHodge): share Tate vanishing for open-image groups |
| [#11547](https://github.com/leanprover-community/riemann-hypothesis/pull/11547) | refactor(Lib/ClassField): share integrality of a localization at a place |
| [#11553](https://github.com/leanprover-community/riemann-hypothesis/pull/11553) | refactor(Lib/Shimura): share the charting of the model base |
| [#11556](https://github.com/leanprover-community/riemann-hypothesis/pull/11556) | refactor(Lib/LocalGL): share commutativity of the Iwahori Hecke operators |
| [#11566](https://github.com/leanprover-community/riemann-hypothesis/pull/11566) | refactor(New/Spanning/Bessel): name the coordinate map defining Bessel Haar measure |
| [#11573](https://github.com/leanprover-community/riemann-hypothesis/pull/11573) | refactor(New/Spanning): cancel the basis matrix in Gram index invariance |
| [#11607](https://github.com/leanprover-community/riemann-hypothesis/pull/11607) | refactor: share the degree formula for lattice endomorphisms |
| [#11643](https://github.com/leanprover-community/riemann-hypothesis/pull/11643) | refactor(New/Derivatives): use the Taylor formula for monomial sections |
| [#11656](https://github.com/leanprover-community/riemann-hypothesis/pull/11656) | refactor(Lib/Weil): share the weighted integral box for adelic translations |
| [#11685](https://github.com/leanprover-community/riemann-hypothesis/pull/11685) | refactor(New/Spanning/RemainingTerms): prove sublattice discriminants positive from their chosen basis |
| [#11688](https://github.com/leanprover-community/riemann-hypothesis/pull/11688) | refactor(New/Derivatives/Vacuum): use linearity of the resolution form on CM scalar multiples |
| [#11710](https://github.com/leanprover-community/riemann-hypothesis/pull/11710) | refactor(Lib/Weil): construct rational adelic points from the subgroup image |
| [#11728](https://github.com/leanprover-community/riemann-hypothesis/pull/11728) | refactor(New/Spanning/SecondMoment): use finite-dimensional Frobenius estimates |
| [#11729](https://github.com/leanprover-community/riemann-hypothesis/pull/11729) | refactor(Lib/Adelic): share rational matrix membership for rational points |
| [#11730](https://github.com/leanprover-community/riemann-hypothesis/pull/11730) | refactor(Floors): use the adjoint formula for the hyperbolic Gram matrix |
| [#11739](https://github.com/leanprover-community/riemann-hypothesis/pull/11739) | refactor(Lib/Adelic/Adeles): use library criteria for single and integral finite adeles |
| [#11754](https://github.com/leanprover-community/riemann-hypothesis/pull/11754) | refactor(Lib/ClassField): use the finite idele divisor in Tate's integral |
| [#11779](https://github.com/leanprover-community/riemann-hypothesis/pull/11779) | refactor(Lib/Adelic): use the ring of S-integral finite adeles |
| [#11782](https://github.com/leanprover-community/riemann-hypothesis/pull/11782) | refactor(New/OneLift/HeckeValues): evaluate the theta lifts through the class sum |
| [#11783](https://github.com/leanprover-community/riemann-hypothesis/pull/11783) | refactor(New/Spanning/SecondMoment): transport near isometry through the range inclusion |
| [#11802](https://github.com/leanprover-community/riemann-hypothesis/pull/11802) | refactor(Lib/General/Geometry): choose a smooth chart over the whole affine base |
| [#11810](https://github.com/leanprover-community/riemann-hypothesis/pull/11810) | refactor(Lib/General/Measure): use continuity of the action on L¹ |
| [#11826](https://github.com/leanprover-community/riemann-hypothesis/pull/11826) | refactor(Lib/Adelic): share conjugate disjointness of level places |
| [#11829](https://github.com/leanprover-community/riemann-hypothesis/pull/11829) | refactor(Lib/Shimura): cancel opposite phases in the theta multiplier |
| [#11832](https://github.com/leanprover-community/riemann-hypothesis/pull/11832) | refactor(Lib/Adelic): use the completion map to compare local norms |
| [#11837](https://github.com/leanprover-community/riemann-hypothesis/pull/11837) | refactor(DiscreteSeries): share the last-column norm equation |
| [#11851](https://github.com/leanprover-community/riemann-hypothesis/pull/11851) | refactor(Lib/Adelic/Witt): extend integral columns of a unitary matrix |
| [#11865](https://github.com/leanprover-community/riemann-hypothesis/pull/11865) | refactor(Lib/General/Geometry): use the coordinate transition identity directly |
| [#11870](https://github.com/leanprover-community/riemann-hypothesis/pull/11870) | refactor(New/Derivatives): evaluate cyclotomic divisibility directly |
| [#11871](https://github.com/leanprover-community/riemann-hypothesis/pull/11871) | refactor(Lib/Shimura): share scaling of the Riemann form |
| [#11874](https://github.com/leanprover-community/riemann-hypothesis/pull/11874) | refactor(New/Derivatives): share the area formula for the CM curve |
| [#11883](https://github.com/leanprover-community/riemann-hypothesis/pull/11883) | refactor(Spanning): use anisotropy of the standard CM form |
| [#11892](https://github.com/leanprover-community/riemann-hypothesis/pull/11892) | refactor(Lib/GaloisRep): use the uniformiser formula to compare Hecke characters |
| [#11893](https://github.com/leanprover-community/riemann-hypothesis/pull/11893) | refactor(Lib/General): reuse symmetry of Hermitian orthogonality |
| [#11895](https://github.com/leanprover-community/riemann-hypothesis/pull/11895) | refactor(Lib/Weil): share nonvanishing of Frobenius values |
| [#11901](https://github.com/leanprover-community/riemann-hypothesis/pull/11901) | refactor(Lib/SiegelWeil): use the Levi block formula in rank-one scaling |
| [#11906](https://github.com/leanprover-community/riemann-hypothesis/pull/11906) | refactor(Lib/Shimura): group the formal sum by its image subspace |
| [#11920](https://github.com/leanprover-community/riemann-hypothesis/pull/11920) | refactor(Lib/Weil): share the split-place determinant character formula |
| [#11926](https://github.com/leanprover-community/riemann-hypothesis/pull/11926) | refactor(Lib/Cyclotomic): use the core factor of the Stickelberger witness |
| [#11931](https://github.com/leanprover-community/riemann-hypothesis/pull/11931) | refactor(Lib/Shimura): reduce theta chart coordinates along the residue map |
| [#11935](https://github.com/leanprover-community/riemann-hypothesis/pull/11935) | refactor(Lib/Weil): identify theta functions with the span of the vacuum |
| [#11936](https://github.com/leanprover-community/riemann-hypothesis/pull/11936) | refactor(Lib/ClassField): use the restriction kernel in the Chebotarev proof |
| [#11944](https://github.com/leanprover-community/riemann-hypothesis/pull/11944) | refactor(New/Spanning/Frames): prove continuity of fiber integrals in real coordinates |
| [#11945](https://github.com/leanprover-community/riemann-hypothesis/pull/11945) | refactor(Lib/CM): use the kernel of squaring on the class group |
| [#11951](https://github.com/leanprover-community/riemann-hypothesis/pull/11951) | refactor(Lib/Weil/Unramified): transfer Hecke polynomials by equivariance |
| [#11955](https://github.com/leanprover-community/riemann-hypothesis/pull/11955) | refactor(New/Congruences): exclude the conjugate closure of the bad places directly |
| [#11964](https://github.com/leanprover-community/riemann-hypothesis/pull/11964) | refactor(New/Appendix): apply the adjoint identities of a position |
| [#11966](https://github.com/leanprover-community/riemann-hypothesis/pull/11966) | refactor(New/OneLift): reuse the conjugate embedding transpose in the gauge bound |
| [#11975](https://github.com/leanprover-community/riemann-hypothesis/pull/11975) | refactor(New/Appendix): use the form adjoint for the column bound |
| [#11986](https://github.com/leanprover-community/riemann-hypothesis/pull/11986) | refactor(New/Spanning): obtain the second frame cross term by adjunction |
| [#11983](https://github.com/leanprover-community/riemann-hypothesis/pull/11983) | refactor(New/Spanning): share Gram change of basis in lattice discriminants |
| [#11989](https://github.com/leanprover-community/riemann-hypothesis/pull/11989) | refactor(New/Spanning): share division by a rational lattice modulus |
| [#12001](https://github.com/leanprover-community/riemann-hypothesis/pull/12001) | refactor: use the product norm in adelic volume and lattice index calculations |
| [#12009](https://github.com/leanprover-community/riemann-hypothesis/pull/12009) | refactor(New/UpperBound): use the graded lattice criterion for the odd string |
| [#12016](https://github.com/leanprover-community/riemann-hypothesis/pull/12016) | refactor: apply the local-level indicator in the vanishing lift integral |
| [#12017](https://github.com/leanprover-community/riemann-hypothesis/pull/12017) | refactor: conjugate the Bessel kernel row identity directly |
| [#12044](https://github.com/leanprover-community/riemann-hypothesis/pull/12044) | refactor: reindex the submodule zeta sum using the range order isomorphism |
| [#12047](https://github.com/leanprover-community/riemann-hypothesis/pull/12047) | Use bounded inner products in two Schur integrals |
| [#12052](https://github.com/leanprover-community/riemann-hypothesis/pull/12052) | Share the column comparison for unitriangular matrices |
| [#12053](https://github.com/leanprover-community/riemann-hypothesis/pull/12053) | Take a single remainder in the Kummer different bound |
| [#12055](https://github.com/leanprover-community/riemann-hypothesis/pull/12055) | Use nonvanishing of a near isometry for the range bound |
| [#12056](https://github.com/leanprover-community/riemann-hypothesis/pull/12056) | Use the adic divisibility criterion in the root lemma |
| [#12061](https://github.com/leanprover-community/riemann-hypothesis/pull/12061) | Share the integral adjoint of a divided lattice |
| [#12073](https://github.com/leanprover-community/riemann-hypothesis/pull/12073) | refactor: reuse free coordinates in unitriangular reduction |
| [#12075](https://github.com/leanprover-community/riemann-hypothesis/pull/12075) | refactor: factor the scalar weight in the Bessel column bound |
| [#12079](https://github.com/leanprover-community/riemann-hypothesis/pull/12079) | refactor: reuse cut kernel support for leading minors |
| [#12080](https://github.com/leanprover-community/riemann-hypothesis/pull/12080) | refactor: count Bessel free entries using the binomial formula |
| [#12087](https://github.com/leanprover-community/riemann-hypothesis/pull/12087) | Share the right multiplication formula for floor orbit points |
| [#12121](https://github.com/leanprover-community/riemann-hypothesis/pull/12121) | refactor: share the coefficient norm calculation for finite means |
| [#12133](https://github.com/leanprover-community/riemann-hypothesis/pull/12133) | refactor(New/OneLift): reuse the smooth pairing defining innerAt |
| [#12140](https://github.com/leanprover-community/riemann-hypothesis/pull/12140) | refactor(New/Congruences): reuse the product formula for tame label roots |
| [#12152](https://github.com/leanprover-community/riemann-hypothesis/pull/12152) | refactor: use monotonicity of uniform closure for Weyl coefficients |
| [#12156](https://github.com/leanprover-community/riemann-hypothesis/pull/12156) | Recognize the stabilizer using the orbit action |
| [#12163](https://github.com/leanprover-community/riemann-hypothesis/pull/12163) | Reuse the orbit pairing for diagonal frame Gram entries |
| [#12178](https://github.com/leanprover-community/riemann-hypothesis/pull/12178) | Share the admissibility proof for finite means |
| [#12189](https://github.com/leanprover-community/riemann-hypothesis/pull/12189) | Use compactness for the relative index of a translated lattice |
| [#12196](https://github.com/leanprover-community/riemann-hypothesis/pull/12196) | refactor: derive the finite local norm from an idele norm coordinate |
| [#12200](https://github.com/leanprover-community/riemann-hypothesis/pull/12200) | refactor: reuse inertia vanishing for the chosen Kummer character |
| [#12201](https://github.com/leanprover-community/riemann-hypothesis/pull/12201) | refactor: cite the circle conjugation identity in the weight-minor average |
| [#12204](https://github.com/leanprover-community/riemann-hypothesis/pull/12204) | Use the composite valuation ring in the valuative criterion |
| [#12367](https://github.com/leanprover-community/riemann-hypothesis/pull/12367) | Share the fixed-field case of Tate–Sen |
| [#12395](https://github.com/leanprover-community/riemann-hypothesis/pull/12395) | Identify the descended point by cancelling the closed immersion |
| [#12408](https://github.com/leanprover-community/riemann-hypothesis/pull/12408) | Cancel the nonzero sum of theta translates |
| [#12418](https://github.com/leanprover-community/riemann-hypothesis/pull/12418) | Reuse the reduction coset criterion for terms in the Poincaré series |
| [#12441](https://github.com/leanprover-community/riemann-hypothesis/pull/12441) | Conjugate the block matrix directly |
| [#12466](https://github.com/leanprover-community/riemann-hypothesis/pull/12466) | Reuse the inner product transfer for the Brauer lift |
| [#12472](https://github.com/leanprover-community/riemann-hypothesis/pull/12472) | Use the finite-field root criterion to choose a root of the irreducible polynomial |
| [#12483](https://github.com/leanprover-community/riemann-hypothesis/pull/12483) | Share the Frobenius congruence at the place below |
| [#12484](https://github.com/leanprover-community/riemann-hypothesis/pull/12484) | Use invariance of the maximal ideal under a ring automorphism |
| [#12542](https://github.com/leanprover-community/riemann-hypothesis/pull/12542) | Use ideal factorization in the quadratic splitting criterion |
| [#12600](https://github.com/leanprover-community/riemann-hypothesis/pull/12600) | Share the domination argument for termwise right convolution |
| [#12661](https://github.com/leanprover-community/riemann-hypothesis/pull/12661) | Deduce invertibility from the adelic norm |
| [#12686](https://github.com/leanprover-community/riemann-hypothesis/pull/12686) | Identify the fixed-string stabilizer by its columns |
| [#12695](https://github.com/leanprover-community/riemann-hypothesis/pull/12695) | Reuse the lowest-term criterion for the theta product |
| [#12703](https://github.com/leanprover-community/riemann-hypothesis/pull/12703) | Use the cyclic submodule equivalence for the torsion embedding |
| [#12711](https://github.com/leanprover-community/riemann-hypothesis/pull/12711) | Share the choice of a lattice in each ideal class |
| [#12726](https://github.com/leanprover-community/riemann-hypothesis/pull/12726) | Compose the substitutions in the jet scaling formula |
| [#12729](https://github.com/leanprover-community/riemann-hypothesis/pull/12729) | Apply the unit criterion to the scaled theta product |
| [#12736](https://github.com/leanprover-community/riemann-hypothesis/pull/12736) | Deduce closure under rescaling from closure under substitution |
| [#12741](https://github.com/leanprover-community/riemann-hypothesis/pull/12741) | Evaluate doubling forms over the valuation ring |
| [#12761](https://github.com/leanprover-community/riemann-hypothesis/pull/12761) | Use the class mass in quotient unfolding |
| [#12806](https://github.com/leanprover-community/riemann-hypothesis/pull/12806) | Use the double coset sum formula for Iwahori degrees |
| [#12813](https://github.com/leanprover-community/riemann-hypothesis/pull/12813) | Factor the second character out of the theta integrals |
| [#12819](https://github.com/leanprover-community/riemann-hypothesis/pull/12819) | Reuse the two-sided Borel transformation law for weighted minors |
| [#12866](https://github.com/leanprover-community/riemann-hypothesis/pull/12866) | Use the quotient sup norm in the adelic smoothing estimates |
| [#12874](https://github.com/leanprover-community/riemann-hypothesis/pull/12874) | Use the right stabilizer of a test function in the fibre integral |
| [#12899](https://github.com/leanprover-community/riemann-hypothesis/pull/12899) | Reindex orbit-block sums on their stable index set |
| [#12930](https://github.com/leanprover-community/riemann-hypothesis/pull/12930) | Use a product of witnesses for simultaneous character conditions |
| [#12946](https://github.com/leanprover-community/riemann-hypothesis/pull/12946) | Normalize the Hecke polynomial over the valuation ring |
| [#12951](https://github.com/leanprover-community/riemann-hypothesis/pull/12951) | Separate characters with the nodal polynomial |
| [#12978](https://github.com/leanprover-community/riemann-hypothesis/pull/12978) | Evaluate the averaged theta operator once |
| [#12995](https://github.com/leanprover-community/riemann-hypothesis/pull/12995) | Use tensor composition for the Shintani torus action |
| [#13017](https://github.com/leanprover-community/riemann-hypothesis/pull/13017) | Reuse the fixed frame columns of the Bessel unipotent group |
| [#13046](https://github.com/leanprover-community/riemann-hypothesis/pull/13046) | Use the order of the local invariant generator |
| [#13061](https://github.com/leanprover-community/riemann-hypothesis/pull/13061) | Share the integral basis at the infinite places |
| [#13213](https://github.com/leanprover-community/riemann-hypothesis/pull/13213) | Use the residue cardinality norm identity to bound uniformizer powers |
| [#13482](https://github.com/leanprover-community/riemann-hypothesis/pull/13482) | Cancel the idele norm before applying Kronecker’s theorem |
| [#13520](https://github.com/leanprover-community/riemann-hypothesis/pull/13520) | Move the gluing inner product inside the class sum using additivity |
| [#13616](https://github.com/leanprover-community/riemann-hypothesis/pull/13616) | Compute reduced orders from a leading unit coefficient |
| [#13667](https://github.com/leanprover-community/riemann-hypothesis/pull/13667) | Apply the adelic product formula to the real Bessel character |
| [#13962](https://github.com/leanprover-community/riemann-hypothesis/pull/13962) | Share the pole bound at a plain cut |
| [#13978](https://github.com/leanprover-community/riemann-hypothesis/pull/13978) | Remove the unused Hilbert–Schmidt norm comparison wrapper |
| [#13980](https://github.com/leanprover-community/riemann-hypothesis/pull/13980) | Reuse invariance of the Gram pairing in the corank calculation |
| [#13989](https://github.com/leanprover-community/riemann-hypothesis/pull/13989) | Sum the per-lift valuation bounds once |
| [#14047](https://github.com/leanprover-community/riemann-hypothesis/pull/14047) | Reuse the graded sign rule for connecting classes |
| [#14075](https://github.com/leanprover-community/riemann-hypothesis/pull/14075) | Reuse the finite-field bound for nonprimitive polynomials |
| [#14092](https://github.com/leanprover-community/riemann-hypothesis/pull/14092) | Reuse the kernel chase for relative chains |
| [#14102](https://github.com/leanprover-community/riemann-hypothesis/pull/14102) | Reuse vacuum-translate extensionality for adelic operators |
| [#14108](https://github.com/leanprover-community/riemann-hypothesis/pull/14108) | Use disjoint support in the proof of Hecke stability |
| [#14330](https://github.com/leanprover-community/riemann-hypothesis/pull/14330) | Reuse the orbit density formula for both quotient-measure actions |
| [#14387](https://github.com/leanprover-community/riemann-hypothesis/pull/14387) | Bound the depth integral directly on the Heisenberg group |
| [#14424](https://github.com/leanprover-community/riemann-hypothesis/pull/14424) | Use continuity closure for the Bessel integrand |
| [#14455](https://github.com/leanprover-community/riemann-hypothesis/pull/14455) | Apply the characteristic-polynomial coprimality criterion directly |
| [#14475](https://github.com/leanprover-community/riemann-hypothesis/pull/14475) | Remove unused local bindings and names from the discrete-series proofs |
| [#14486](https://github.com/leanprover-community/riemann-hypothesis/pull/14486) | Use the monomial coefficient bound for power series substitutions |
| [#14504](https://github.com/leanprover-community/riemann-hypothesis/pull/14504) | Reuse the cyclotomic root lemma in the Kummer line-chart argument |
| [#14515](https://github.com/leanprover-community/riemann-hypothesis/pull/14515) | Reuse polynomial lemmas for tensor duals in the averaging map |
| [#14520](https://github.com/leanprover-community/riemann-hypothesis/pull/14520) | Reuse the Hodge–Tate span lemma |
| [#14544](https://github.com/leanprover-community/riemann-hypothesis/pull/14544) | Share the Witt reduction witnesses |
| [#14546](https://github.com/leanprover-community/riemann-hypothesis/pull/14546) | Reuse the matrix-vector map formula in Bloch–Kato |
| [#14551](https://github.com/leanprover-community/riemann-hypothesis/pull/14551) | Reduce the frame length sum modulo a prime |

</details>

<details>
<summary>Earlier history preserved on alpoge · 63 merged PRs</summary>

| PR | Accepted change |
| --- | --- |
| [#1327](https://github.com/leanprover-community/riemann-hypothesis/pull/1327) | Reuse the wave-grid bound on the sum of absolute weights |
| [#1337](https://github.com/leanprover-community/riemann-hypothesis/pull/1337) | Remove the unused Fock block pairing proofs |
| [#1407](https://github.com/leanprover-community/riemann-hypothesis/pull/1407) | Share the theta reading and orthogonality proofs |
| [#1420](https://github.com/leanprover-community/riemann-hypothesis/pull/1420) | Remove unused divided-power augmentation lemmas |
| [#1424](https://github.com/leanprover-community/riemann-hypothesis/pull/1424) | Remove unused adic approximation lemmas |
| [#1430](https://github.com/leanprover-community/riemann-hypothesis/pull/1430) | Remove unused mixed discriminant expansion lemmas |
| [#1487](https://github.com/leanprover-community/riemann-hypothesis/pull/1487) | Share tensor factorization helpers with the eigenspace bound |
| [#1499](https://github.com/leanprover-community/riemann-hypothesis/pull/1499) | Share level operator proofs in the dense threshold cases |
| [#1519](https://github.com/leanprover-community/riemann-hypothesis/pull/1519) | Share the five theta identities in the divisor proofs |
| [#1542](https://github.com/leanprover-community/riemann-hypothesis/pull/1542) | Reuse the Hecke and level trace lemmas in the integrability argument |
| [#1555](https://github.com/leanprover-community/riemann-hypothesis/pull/1555) | Reuse the local span criterion for full lattices |
| [#1643](https://github.com/leanprover-community/riemann-hypothesis/pull/1643) | Share the descent and direct sum proofs for Galois representations |
| [#1677](https://github.com/leanprover-community/riemann-hypothesis/pull/1677) | Remove unused bounds in the divisibility proofs |
| [#1683](https://github.com/leanprover-community/riemann-hypothesis/pull/1683) | Remove unused local facts from the Hermitian curvature proofs |
| [#1690](https://github.com/leanprover-community/riemann-hypothesis/pull/1690) | Remove repeated theta-function closure proofs |
| [#1696](https://github.com/leanprover-community/riemann-hypothesis/pull/1696) | Remove the unused top-level cut germ proof and its helper |
| [#1704](https://github.com/leanprover-community/riemann-hypothesis/pull/1704) | Remove unused local facts from the global interpolation proofs |
| [#1708](https://github.com/leanprover-community/riemann-hypothesis/pull/1708) | Remove the unused cut germ mean proof and its local lemmas |
| [#1712](https://github.com/leanprover-community/riemann-hypothesis/pull/1712) | Remove the unused cover elements existence proof and its auxiliary lemmas |
| [#1776](https://github.com/leanprover-community/riemann-hypothesis/pull/1776) | Remove the unused divisor basis existence proof and its auxiliary lemmas |
| [#1791](https://github.com/leanprover-community/riemann-hypothesis/pull/1791) | Remove the unused finite determinant order proof and its auxiliary lemmas |
| [#1804](https://github.com/leanprover-community/riemann-hypothesis/pull/1804) | Use the existing full-lattice lemma for self-dual lattices |
| [#1816](https://github.com/leanprover-community/riemann-hypothesis/pull/1816) | Remove unused proofs in EntAtD |
| [#1837](https://github.com/leanprover-community/riemann-hypothesis/pull/1837) | Remove unused proofs in WAKummerEps |
| [#1843](https://github.com/leanprover-community/riemann-hypothesis/pull/1843) | Reuse the addition and scalar multiplication lemmas for theta functions |
| [#1871](https://github.com/leanprover-community/riemann-hypothesis/pull/1871) | Remove unused proofs in InvMulMemIntegralGLOfMem |
| [#1927](https://github.com/leanprover-community/riemann-hypothesis/pull/1927) | Share the parabolic matrix construction in the theta lift proofs |
| [#2178](https://github.com/leanprover-community/riemann-hypothesis/pull/2178) | Remove unused proofs in CrystallineDeRham |
| [#2184](https://github.com/leanprover-community/riemann-hypothesis/pull/2184) | Reuse the local-field absolute value formula |
| [#2208](https://github.com/leanprover-community/riemann-hypothesis/pull/2208) | Share finite-dimensional orbit constructions |
| [#2220](https://github.com/leanprover-community/riemann-hypothesis/pull/2220) | Remove unused proofs in CellConv |
| [#2222](https://github.com/leanprover-community/riemann-hypothesis/pull/2222) | Reuse closure of oriented theta functions |
| [#2228](https://github.com/leanprover-community/riemann-hypothesis/pull/2228) | Remove unused twisted theta translation proofs |
| [#2264](https://github.com/leanprover-community/riemann-hypothesis/pull/2264) | Remove unused invariant vector field lemmas |
| [#2346](https://github.com/leanprover-community/riemann-hypothesis/pull/2346) | Share continuity of the differentiated Bessel integrand |
| [#2373](https://github.com/leanprover-community/riemann-hypothesis/pull/2373) | Remove unused Fock bottom-weight lemmas |
| [#2399](https://github.com/leanprover-community/riemann-hypothesis/pull/2399) | Remove unused central shift lemmas |
| [#2413](https://github.com/leanprover-community/riemann-hypothesis/pull/2413) | Remove unused determinant expansion lemmas |
| [#2422](https://github.com/leanprover-community/riemann-hypothesis/pull/2422) | Remove unused level-cover chart proofs |
| [#2868](https://github.com/leanprover-community/riemann-hypothesis/pull/2868) | Remove unused lattice covolume lemmas |
| [#2889](https://github.com/leanprover-community/riemann-hypothesis/pull/2889) | Remove unused definite unitary Casimir lemmas |
| [#3024](https://github.com/leanprover-community/riemann-hypothesis/pull/3024) | Remove unused lemmas on Lagrangian frames |
| [#3031](https://github.com/leanprover-community/riemann-hypothesis/pull/3031) | Remove unused local hypotheses in sharp restriction proofs |
| [#3227](https://github.com/leanprover-community/riemann-hypothesis/pull/3227) | Remove unused standard lattice covolume lemmas |
| [#3242](https://github.com/leanprover-community/riemann-hypothesis/pull/3242) | Share the Dirac inequality proof for the two core modules |
| [#3292](https://github.com/leanprover-community/riemann-hypothesis/pull/3292) | Share the lattice argument in the moved datum step |
| [#3671](https://github.com/leanprover-community/riemann-hypothesis/pull/3671) | Share the construction of pullback SAB map data |
| [#3683](https://github.com/leanprover-community/riemann-hypothesis/pull/3683) | Remove unused embedding and intersection proofs |
| [#3701](https://github.com/leanprover-community/riemann-hypothesis/pull/3701) | Remove unused small section count lemmas |
| [#3724](https://github.com/leanprover-community/riemann-hypothesis/pull/3724) | Remove unused twist intersection lemmas |
| [#3741](https://github.com/leanprover-community/riemann-hypothesis/pull/3741) | Remove unused finite fibre lemmas |
| [#3961](https://github.com/leanprover-community/riemann-hypothesis/pull/3961) | Remove six unused ConvGrp lemmas |
| [#3993](https://github.com/leanprover-community/riemann-hypothesis/pull/3993) | Remove unused continuous evaluation lemmas |
| [#4001](https://github.com/leanprover-community/riemann-hypothesis/pull/4001) | Remove unused auxiliary reciprocity lemmas |
| [#4082](https://github.com/leanprover-community/riemann-hypothesis/pull/4082) | Remove unused norm compatibility lemmas |
| [#4116](https://github.com/leanprover-community/riemann-hypothesis/pull/4116) | Remove unused Hecke sum lemmas |
| [#4140](https://github.com/leanprover-community/riemann-hypothesis/pull/4140) | Remove unused chart constants and their proposition |
| [#4151](https://github.com/leanprover-community/riemann-hypothesis/pull/4151) | Remove unused big cell lemmas |
| [#4218](https://github.com/leanprover-community/riemann-hypothesis/pull/4218) | Share the segment-block weight proof |
| [#4283](https://github.com/leanprover-community/riemann-hypothesis/pull/4283) | Remove unused balanced projective rank lemmas |
| [#4307](https://github.com/leanprover-community/riemann-hypothesis/pull/4307) | Remove the unused Levi functional equation lemma |
| [#4575](https://github.com/leanprover-community/riemann-hypothesis/pull/4575) | Share the Fock vacuum entire-function proof |
| [#4697](https://github.com/leanprover-community/riemann-hypothesis/pull/4697) | Remove the unused Kummer epsilon module |

</details>
