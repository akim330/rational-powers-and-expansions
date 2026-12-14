# Rational powers and expansions in algebraic bases

14 December 2026

[One-page reading guide](Papers/reading-guide.pdf) · [Checking the proofs](VERIFY.md) · [Kernel replay record](Research/Replay.txt)

The three preprints can be read independently. The first page of each PDF links to the main Lean declarations and a paper-specific guide. These links point to the [14 December edition](https://github.com/akim330/rational-powers-and-expansions/tree/v2026.12.14). Each ZIP contains a PDF, LaTeX source, the Lean files for that paper, a statement guide and instructions for reproducing the checks.

## Critical arcs for powers of rational numbers

[PDF](Papers/critical-arcs.pdf) · [LaTeX](Papers/critical-arcs.tex) · [Statement guide](Research/critical-arcs/README.md) · [Download ZIP](https://raw.githubusercontent.com/akim330/rational-powers-and-expansions/v2026.12.14/docs/2026-12-14/critical-arcs.zip)

**Lean proofs** · [Theorem 1.1](Proofs/NumberTheory/CriticalArc.lean#L2096) · [Corollary 1.2](Proofs/NumberTheory/ArcConsequences.lean#L43)

For coprime integers $p>q\ge2$ and every nonzero real $\xi$, the sequence $\xi(p/q)^j$ modulo one leaves every closed arc of length $1/p$ infinitely often. The number of escapes in the first $N$ terms is at least $c_{p,q}\log N$ for sufficiently large $N$, uniformly in the arc. Sections 1–2 address the [question of Flatto, Lagarias and Pollington](https://doi.org/10.4064/aa-70-2-125-147). At base $3/2$ the width is $1/3$. Mahler's question at width $1/2$ remains open.

## Finite tails and transcendence in algebraic bases

[PDF](Papers/finite-tails.pdf) · [LaTeX](Papers/finite-tails.tex) · [Statement guide](Research/finite-tails/README.md) · [Download ZIP](https://raw.githubusercontent.com/akim330/rational-powers-and-expansions/v2026.12.14/docs/2026-12-14/finite-tails.zip)

**Lean proofs** · [Theorem 1.1](Proofs/NumberTheory/TailCharacterization.lean#L113) · [Theorem 1.2](Proofs/NumberTheory/MorphicTails.lean#L106)

Let $\beta$ be algebraic with $|\beta|>1$, and let $u$ be a word on a finite algebraic alphabet. Write $T_j=\sum_{k\ge0}u_{j+k}\beta^{-k}$. Under the low-complexity hypothesis of Theorem 1.1, $T_0$ is algebraic exactly when the $T_j$ take finitely many values. Theorem 1.2 gives the same criterion for codings of morphic fixed points when the incidence matrix on the occurring letters has spectral radius greater than one. Sections 5–7 include greedy expansions, dendric shifts, Arnoux–Rauzy words, Sturmian words and nonempty block images.

## Factor complexity in finite records of rational powers and greedy expansions

[PDF](Papers/quantitative-records.pdf) · [LaTeX](Papers/quantitative-records.tex) · [Statement guide](Research/quantitative-records/README.md) · [Download ZIP](https://raw.githubusercontent.com/akim330/rational-powers-and-expansions/v2026.12.14/docs/2026-12-14/quantitative-records.zip)

**Lean proofs** · [Theorem 1.1](Proofs/NumberTheory/RecordResults.lean#L626) · [Theorem 1.2](Proofs/NumberTheory/RecordResults.lean#L660)

Fix $0<a<b<1$. In every sufficiently long admissible record of length $T$, some $T^a\le k\le T^b$ gives more than $ck\sqrt{\log T}/\log\log T$ distinct blocks of length $k$. Theorems 1.1–1.2 specify the allowed records, bases and height bounds. The successful length may depend on the record. The proof uses [Stephan's simultaneous interval theorem](https://arxiv.org/abs/2611.16536).

## Attribution and review

I used GPT-6.3 Astra in developing the arguments, formalizing proofs and writing the papers. I welcome corrections and references to related work. The verification records are author-reported. The [Subspace Theorem](Research/SubspacePort.md) and [interval theorem](Research/IntervalPort.md) use adaptations of Ralf Stephan's Lean development.

The [manuscripts and guide](Papers/LICENSE.md) are licensed under CC BY 4.0. The [Lean code](LICENSE) is licensed under Apache 2.0. See [NOTICE](NOTICE) for attribution.
