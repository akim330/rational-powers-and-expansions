# Simultaneous interval theorem in Lean 4.36

The quantitative proof uses the work of **Ralf Stephan**. The pinned source is
[rwst/Subspace-Theorems, revision 30cdebcd](https://github.com/rwst/Subspace-Theorems/tree/30cdebcd87e4d990b3f08e1b3828b3bda7883c06).
The paper gives [Theorem 2.1 and Proposition 4.1](https://arxiv.org/pdf/2611.16536#page=4).
The local adaptation preserves the original copyright notices at each source boundary and uses the [Apache 2.0 license](../Proofs/NumberTheory/Subspace-LICENSE.txt).

## Scope and provenance

The earlier [qualitative port](SubspacePort.md) ends with a finite cover by proper subspaces. Its conclusion alone provides no interval count. The additional import chain reuses that port and adapts 134 upstream sources or source sections in 17 modules. Its terminal source, FormSystemFamily, ends here at the approximation-domain version. The later base-change application to normalized systems is unused. No external binary proof objects are distributed with the adaptation.

| Local modules under Proofs/NumberTheory | Content |
|---|---|
| EFTwists, EFMinima | Extension formulas, twisted heights and minima |
| EFAuxiliary, EFFiltrations, EFQuotient | Auxiliary polynomial, weights, quotient systems and wedge points |
| EFPolynomials, EFIntersection, EFBezout | Multigraded polynomials, intersection and multiplicity estimates |
| EFRoth, EFElimination, EFResultants, EFResultantHeight | Product theorem, generalized Roth lemma, elimination and heights of resultants |
| EFIndex | Nonvanishing of the auxiliary polynomial at selected points |
| [EFFamily](../Proofs/NumberTheory/EFFamily.lean) | The simultaneous interval theorem |
| EFBaseChange, EFDomains | Local bounds and approximation domains |
| [EFCover](../Proofs/NumberTheory/EFCover.lean) | The approximation-domain theorem and the explicit interval count |

The pinned sources use Lean 4.35.0-rc3. To reuse the locked Lean 4.36.0 environment, the adaptation groups imports into ordinary modules, delimits each source with a section and uses explicit names where opening several namespaces would otherwise change elaboration. Specific examples include the algebra of completions at a chosen extension, the ring homomorphism for a multilinear map, the distinction between function and polynomial extensionality, and the matrix operations at a given row and column. The proof of the interval theorem still passes through the nonvanishing and elimination arguments.

## What the interface supplies

For each fixed system of forms, one set of exceptional subspaces and intervals applies to all admissible weight tuples. The number of exceptional subspaces depends on the dimension and the number of places. The explicit count of intervals has order $\delta^{-2}(1+\log(1/\delta))$ with the dimension and form budget fixed. The formal declarations are
`NumberField.FormSystem.exists_intervals_cover_family`,
`NumberField.exists_forall_mem_interval_approxDomain_ef_family` and
`NumberField.FormSystem.intervalCount_le`.

Their hypotheses include linear independence of forms at the selected places, a common bound on absolute weights, a negative total weight, and a lower threshold on the logarithmic level. Applying these results to a word requires constructing the points and verifying all those hypotheses, even when a single input may be used throughout a sampling grid. See the [manuscript](../Papers/quantitative-records.pdf), §§2–5, for the application to finite records.
