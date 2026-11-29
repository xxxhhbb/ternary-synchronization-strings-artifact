import FormalAudit.CurrentEvents
import FormalAudit.CurrentSynchronizationLift
import FormalAudit.SquareFreeOuter

namespace TernarySyncAudit

def CurrentNoSmallEqualBlockDeletion
    (stream : ℕ → Symbol) (limit : ℕ) : Prop :=
  ∀ start ell, 0 < ell → start + 2 * ell ≤ limit →
    ∀ d (hd : d ≤ ell), 1000 * d < ell →
      ¬HasCommonSubsequenceAfterDeleting hd
        (symbolInterval stream start ell)
        (symbolInterval stream (start + ell) ell)

/-- Square-freeness rules out every short bad event: for `ell ≤ 1000`, the
integer inequality `1000*d < ell` forces `d=0`. -/
theorem current_no_short_bad_interval_of_squarefree
    {stream : ℕ → Symbol}
    (squarefree : ∀ start period, ¬IsSquareAt stream start period)
    {start ell d : ℕ} (ellPositive : 0 < ell) (ellShort : ell ≤ 1000)
    (smallDeletion : 1000 * d < ell) (hd : d ≤ ell) :
    ¬HasCommonSubsequenceAfterDeleting hd
      (symbolInterval stream start ell)
      (symbolInterval stream (start + ell) ell) := by
  have dZero : d = 0 := by omega
  subst d
  intro common
  have intervalEquality :
      symbolInterval stream start ell =
        symbolInterval stream (start + ell) ell :=
    (commonSubsequenceAfterDeleting_zero_iff _ _).mp common
  apply squarefree start ell
  refine ⟨ellPositive, ?_⟩
  intro offset offsetLt
  let position : Fin ell := ⟨offset, offsetLt⟩
  have equalityAt := congrFun intervalEquality position
  simpa [symbolInterval, Nat.add_assoc] using equalityAt

/-- A branch avoiding all indexed long events satisfies the long equal-block
deletion property on the entire finite encoded word. -/
theorem current_no_long_bad_interval_of_avoiding_events
    {N : ℕ} (outer : ℕ → Symbol) (branch : Fin N → Choice)
    (avoids : ∀ event : CurrentLongIntervalIndex N,
      branch ∉ currentLongIntervalEvent N outer event)
    {start ell d : ℕ} (ellLong : 1000 < ell)
    (fits : start + 2 * ell ≤ 18 * N) (hd : d ≤ ell)
    (smallDeletion : 1000 * d < ell) :
    ¬HasCommonSubsequenceAfterDeleting hd
      (symbolInterval (codeStream outer (extendFiniteChoices branch)) start ell)
      (symbolInterval (codeStream outer (extendFiniteChoices branch))
        (start + ell) ell) := by
  change ¬HasCommonSubsequenceAfterDeleting hd
    (finiteFirstInterval (N := N) (start := start) (ell := ell) outer branch)
    (finiteSecondInterval (N := N) (start := start) (ell := ell) outer branch)
  have startBound : start < 18 * N + 1 := by omega
  have ellBound : ell < 18 * N + 1 := by omega
  let event : CurrentLongIntervalIndex N :=
    ⟨(⟨start, startBound⟩, ⟨ell, ellBound⟩), ellLong, fits⟩
  intro common
  apply avoids event
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  apply (mem_current_ternary_deletionBall_iff _ _).mpr
  refine ⟨d, smallDeletion, hd, ?_⟩
  simpa [event, CurrentLongIntervalIndex.start, CurrentLongIntervalIndex.length] using common

/-- Any particular branch avoiding every long event satisfies the exact
equal-block deletion gap; the square-free codebook handles all short events. -/
theorem current_equal_block_synchronizing_of_avoids
    {N : ℕ} (outer : ℕ → Symbol) (branch : Fin N → Choice)
    (outerSquareFree : OuterSquareFree outer)
    (avoids : ∀ event : CurrentLongIntervalIndex N,
      branch ∉ currentLongIntervalEvent N outer event) :
    CurrentNoSmallEqualBlockDeletion
      (codeStream outer (extendFiniteChoices branch)) (18 * N) := by
  intro start ell ellPositive fits d hd smallDeletion
  by_cases ellLong : 1000 < ell
  · exact current_no_long_bad_interval_of_avoiding_events outer branch avoids
      ellLong fits hd smallDeletion
  · apply current_no_short_bad_interval_of_squarefree
      (fun squareStart period =>
        codeStream_has_no_square outer (extendFiniteChoices branch)
          outerSquareFree squareStart period)
      ellPositive (by omega) smallDeletion hd

/-- Conditional equal-block headline: the finite LLL branch plus any infinite
ternary square-free outer stream gives the exact `1/1000` deletion gap on all
equal adjacent blocks inside the encoded prefix. -/
theorem current_exists_equal_block_synchronizing_choice
    (N : ℕ) (outer : ℕ → Symbol) (outerSquareFree : OuterSquareFree outer) :
    ∃ branch : Fin N → Choice,
      CurrentNoSmallEqualBlockDeletion
        (codeStream outer (extendFiniteChoices branch)) (18 * N) := by
  rcases current_exists_choice_vector_with_no_long_bad_interval N outer with
    ⟨branch, avoids⟩
  exact ⟨branch,
    current_equal_block_synchronizing_of_avoids outer branch outerSquareFree avoids⟩

theorem current_equal_list_gap_of_no_small_deletion
    {alpha : Type*} {n : ℕ} (left right : FixedWord alpha n)
    (noSmall : ∀ d (hd : d ≤ n), 1000 * d < n →
      ¬HasCommonSubsequenceAfterDeleting hd left right) :
    ListPairGapAtLeast ((1 : ℝ) / 1000)
      (fixedWordList left) (fixedWordList right) := by
  intro subsequence common
  have subsequenceLe : subsequence.length ≤ n := by
    exact (List.Sublist.length_le common.1).trans_eq (fixedWordList_length left)
  let d := n - subsequence.length
  have dLe : d ≤ n := Nat.sub_le _ _
  have lengthIdentity : subsequence.length = n - d := by
    dsimp [d]
    omega
  have notSmall : ¬1000 * d < n := by
    intro small
    apply noSmall d dLe small
    apply (commonSubsequenceAfterDeleting_iff_list dLe left right).mpr
    exact ⟨subsequence, lengthIdentity, common⟩
  have deletionLower : n ≤ 1000 * d := by omega
  have costIdentity :
      commonSubsequenceCost (fixedWordList left) (fixedWordList right) subsequence =
        (2 * d : ℕ) := by
    unfold commonSubsequenceCost
    rw [fixedWordList_length, fixedWordList_length]
    push_cast
    dsimp [d]
    rw [Nat.cast_sub subsequenceLe]
    ring
  rw [fixedWordList_length, fixedWordList_length, costIdentity]
  have deletionLowerReal : (n : ℝ) ≤ 1000 * d := by exact_mod_cast deletionLower
  push_cast
  nlinarith

/-- The exact missing premise of the submitted six-codeword theorem. -/
theorem current_equal_block_gap_exists (n : ℕ) :
    ∃ stream : ℕ → Symbol, CurrentEqualBlockGap stream n := by
  obtain ⟨branch, avoids⟩ :=
    current_exists_equal_block_synchronizing_choice n ternaryOuter ternaryOuter_squareFree
  let stream := codeStream ternaryOuter (extendFiniteChoices branch)
  refine ⟨stream, ?_⟩
  intro start length positive fits
  apply current_equal_list_gap_of_no_small_deletion
    (symbolInterval stream start length)
    (symbolInterval stream (start + length) length)
  intro d hd small
  exact avoids start length positive (by omega) d hd small

/-- STOC #1597, Theorem 4.1 and the existence assertion of Theorem 1.2.
The prefix of each witness up to position `n` is the length-`n` word. -/
theorem ternary_synchronization_2001_2002 (n : ℕ) :
    ∃ stream : ℕ → Fin 3,
      IsEpsilonSynchronizationString stream n ((2001 : ℝ) / 2002) := by
  obtain ⟨stream, equalGap⟩ := current_equal_block_gap_exists n
  exact ⟨stream, current_epsilon_synchronization_of_equal_gap equalGap⟩

end TernarySyncAudit
