# Checking the Lean proofs

The version dated 14 December 2026 uses Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json). Each paper has its own verification guide. The local sources for all three are also collected in [Proofs/NumberTheory](Proofs/NumberTheory). The proof archives omit Mathlib and compiled files.

| Paper | Starting points | Scope |
| --- | --- | --- |
| [Critical arcs](Research/critical-arcs/README.md) | [Theorem 1.1](Proofs/NumberTheory/CriticalArc.lean), [logarithmic bound](Proofs/NumberTheory/ArcConsequences.lean), [metric estimate](Proofs/NumberTheory/LiftEntropy.lean) | 59 modules. The sharper tolerance and the algebraic-coefficient remark are separate written observations. |
| [Finite tails](Research/finite-tails/README.md) | [Simultaneous criterion](Proofs/NumberTheory/TailCharacterization.lean), [morphic criterion](Proofs/NumberTheory/MorphicTails.lean), [block images](Proofs/NumberTheory/MorphicBlockImages.lean) | 72 modules. The word-level results apply under their stated hypotheses. Identifications of example systems in the paper draw on the literature. |
| [Finite records](Research/quantitative-records/README.md) | [Finite and infinite conclusions](Proofs/NumberTheory/RecordResults.lean), [definitions and reports](Research/quantitative-records/Extensions.txt) | 81 modules. The number field is fixed and the length in the prescribed window may depend on the input. |

Two source comments in `Cobham.lean` and `CobhamCriterion.lean` use the earlier filename `Papers/cobham.tex`. The current argument and Theorem 2.1 appear in [Finite tails and transcendence in algebraic bases](Papers/finite-tails.pdf).

## Release checks

The [kernel replay](Research/Replay.txt) covers 119 different local modules and 10,631 declaration entries after shared modules are counted once. It uses existing Lean object files and starts the replay with external imports alone. The [replay program](Scratch/ReplaySupplements.lean) rejects unexpected local axioms and missing prior imports. It replays declarations that are neither unsafe nor partial. The statement reports contain 499 axiom inspections including repeated declarations. They report only subsets of `propext`, `Classical.choice` and `Quot.sound`.

To inspect one paper, unpack its ZIP and follow its README. To reproduce the joint check, start in the repository root with the pinned toolchain and Mathlib available to `lake env`. The following commands process individual files in [dependency order](modules.txt) and compare the transcripts against the release records. The output directory is temporary.

~~~sh
(
  set -eu
  out="$(mktemp -d)"
  mkdir -p "$out/Proofs/NumberTheory"
  # Put the newly checked local files ahead of all other imports.
  while IFS= read -r file; do
    lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -o "$1/$2.olean" "$2.lean"' sh "$out" "$file" </dev/null
  done < modules.txt
  # Check the combined import and replay the declarations using only external prerequisites.
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean Proofs.lean' sh "$out"
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --run Scratch/ReplaySupplements.lean modules.txt' sh "$out" > "$out/replay.txt"
  cmp "$out/replay.txt" Research/Replay.txt
  # Check each printed statement and its transitive axiom use.
  for pair in Scratch/ArcAudit.lean:critical-arcs/ArcStatements Review.lean:finite-tails/CobhamStatements Scratch/FiniteTailAudit.lean:finite-tails/FiniteTailAxioms Scratch/MorphicAudit.lean:finite-tails/MorphicStatements; do
    lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -j2 "$2"' sh "$out" "${pair%:*}" > "$out/report.txt"
    cmp "$out/report.txt" "Research/${pair#*:}.txt"
  done
  for paper in critical-arcs finite-tails quantitative-records; do
    lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -j2 --stdin' sh "$out" < "Research/$paper/Inspection.txt" > "$out/extensions.txt"
    cmp "$out/extensions.txt" "Research/$paper/Extensions.txt"
  done
)
~~~

These commands compare Lean declarations and their dependencies. Readers can use the statement guides to compare assumptions, quantifiers and conventions with the mathematical text. The replay does not assess originality or independently referee the written proofs.
