# Supplementary Lean development

This extension of the paper's `v3.0.1` artifact formalizes the
existence assertion of STOC submission #1597, Theorem 1.2, and Theorem 4.1.
The endpoint is `TernarySyncAudit.ternary_synchronization_2001_2002`:
for every natural number `n` it gives a stream over `Fin 3` whose first
`n` symbols satisfy the strict synchronization inequality at `2001/2002`.

The submission cites the frozen
[`v3.0.1` snapshot](https://github.com/xxxhhbb/ternary-synchronization-strings-artifact/tree/v3.0.1/paper-2026-11-03).
The end-to-end existence proof is a subsequent update.

- `FormalAudit/SquareFreeOuter.lean` constructs the outer stream and proves
  that it is square-free by strong induction on prefix length.
- `FormalAudit/CurrentEvents.lean` instantiates the finite asymmetric local
  lemma on the actual branch-choice space for cutoff and deletion
  denominator 1000.
- `FormalAudit/CurrentHeadline.lean` supplies the exact
  `CurrentEqualBlockGap` existence premise and applies the existing
  deterministic lift.

## Reproduction

Install Elan, then run from this directory:

```sh
lake exe cache get
lake build
lake env lean CheckScope.lean
```

Lake resolves dependencies from the committed manifest. The project pins
Lean `v4.32.2`, Mathlib `v4.32.2` and the exact dependency
commits in `lake-manifest.json`. Cache retrieval downloads public dependency
builds; the committed source contains no build cache.

## What is established, and what is a premise?

* `SynchronizationHeadline.lean` proves the earlier `5999/6000`
  synchronization conclusion for every requested length, with the existence
  of a ternary square-free outer stream supplied explicitly as a hypothesis
  (`ternary_synchronization_headline_of_thue`). It must not be cited as the
  current `2001/2002` theorem without qualification.
* `CurrentDeletionBallAnalytic.lean`, `CurrentIntervalEntropy.lean` and
  `CurrentNumerics.lean` specialize deletion-ball, conditional interval mass,
  and numerical local-lemma estimates to the current transparent constants.
* `CurrentSynchronizationLift.lean` proves the exact deterministic lift from
  equal adjacent intervals at deficit `1/1000` to the strict synchronization
  parameter `2001/2002`. Its headline theorem explicitly takes existence of
  the equal-block gap at every length as a premise. The new
  `current_equal_block_gap_exists` theorem discharges this premise.
* Other modules contain the finite-codeword, probability, witness-tree,
  counting and resampling developments imported by `FormalAudit.lean`.
  Their statements, including all parameters and hypotheses, define their
  scope. Earlier numerical specializations remain in the snapshot.
* This development does not formalize the `54/952` strengthening to gap
  `1/216`, all-length synchronization circles, the full extremal application,
  or the current near-linear Monte Carlo theorem. Those are proved in the
  manuscript, using the cited results and the separate finite verifiers.

`CheckScope.lean` prints the complete signatures and kernel axiom dependencies
of representative exported theorems. Explicit theorem hypotheses do not
appear in an axiom report; read the signatures as well. Mathlib's usual
foundational axioms and any compiler-backed finite decision dependencies
must not be confused with omitted theorem hypotheses.

Some finite proofs use `native_decide`. The historical headline and abundance
theorems report a compiler-backed native-decision dependency in addition to
the usual foundational axioms. The current interval-mass, numerical-closure
and conditional headline checks report only `propext`, `Classical.choice`
and `Quot.sound`. The generated native-decision dependency is not an
omitted premise; it identifies the compiler-backed trust used by those
finite computations.

The existence endpoint inherits the compiler-backed finite decision proof
for the six-codeword boundary checks. The submission's cited binary lower
bound and the remaining results listed above are outside this extension.
