# Number-field Subspace Theorem in Lean 4.36

The external proof is by **Ralf Stephan**. The source is
[rwst/Subspace-Theorems at e345643c](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc).
The files named `Subspace*.lean` in [Proofs/NumberTheory](../Proofs/NumberTheory)
carry their original copyright notices and the
[Apache 2.0 license](../Proofs/NumberTheory/Subspace-LICENSE.txt).
Their adaptation here supplies the proof of the
[finite-cover theorem](../Proofs/NumberTheory/SubspaceTheorem.lean)
used by [CobhamComplete](../Proofs/NumberTheory/CobhamComplete.lean).
The Cobham and Arnoux–Rauzy arguments are separate from that external proof.

## Scope

The upstream revision pins Lean 4.35.0-rc3. This repository stays on 4.36.0.
Only the transitive local imports of
`DiophantineApproximation/SubspaceTheorem.lean` are included. Each original
file begins with a comment giving its upstream path. The 127 source files
were grouped by subject, with ordinary imports and separate Lean sections
to isolate open declarations. No challenge files, precompiled proofs,
third-party executables or custom kernel extensions are included.

| Local module | Original files | Subject |
| --- | ---: | --- |
| SubspaceHeights | 8 | Absolute values, local extensions and Arakelov heights |
| SubspaceLinear | 9 | Plücker coordinates, linear maps, subspaces and bases |
| SubspaceVolumes | 11 | Successive minima, volume comparisons and integration |
| SubspaceLattices | 14 | Number-field lattices and Bombieri–Vaaler estimates |
| SubspacePolynomials | 11 | Weighted order and auxiliary polynomials |
| SubspaceRothLemma | 14 | Wronskians and Roth's lemma |
| SubspaceRoth | 17 | Approximation by algebraic numbers and the S-adic argument |
| SubspaceMinima | 14 | Approximation domains, volume and successive minima |
| SubspaceWedges | 15 | Exterior powers, exponent grids and exceptional subspaces |
| SubspaceSpecialization | 8 | Polynomial specialization and a generalized Roth lemma |
| SubspaceTheorem | 6 | Parametric argument and the final finite cover |

## Adaptations

* The absolute-value completion now has an explicit structure. The port uses
  `AbsoluteValue.Completion.map`, its isometry, and the algebra map into
  the completion. The number field and set of places are unchanged.
* The original uses a private Mathlib support lemma. The replacement
  `Height.finiteSupSupport` proves the claim directly. Away from the
  finite union of supports of the nonzero entries, all those entries
  have absolute value one and all remaining entries are zero.
* Where two local names collided or Mathlib had introduced a different
  declaration of the same name, the adapted files use distinct names.
  Type annotations disambiguate sets, measures, polynomial coefficients,
  and ordinary function extensionality.
* The Gaussian product integral evaluates to one. Its integrability
  follows from `integral_undef`, which would give zero otherwise.
  Explicit measures resolve the product-integral comparisons. A local
  heartbeat limit allows elaboration of a long auxiliary polynomial proof.
  This changes the elaboration budget only.
* Mathlib declaration renames were applied where needed. The proof of
  the displayed Subspace Theorem uses the actual finite and infinite
  places, the local multiplicities, the sup-norm denominators and
  `Height.mulHeight`. No result is supplied by an axiom.

## Verification

The individual sources were checked with Lean 4.36.0 using the Mathlib
revision in this repository. The temporary root for checking the external
port was `Scratch`, so `lean -R Scratch` assigned the same module names as
the final source paths. The checked files were copied byte for byte into
`Proofs/NumberTheory`. In `SubspaceRoth` Lean reports two unused
number-field instance warnings for auxiliary lemmas on integer submonoids.
The two statements and their proofs still check.

The full proof of
`NumberField.exists_finset_submodule_of_approxProd_le` and the final
application are included in the [axiom reports](CobhamAxioms.txt).
To reproduce the individual checks, follow the module order in
[the supplement](../modules.txt) and the [verification instructions](../VERIFY.md).
