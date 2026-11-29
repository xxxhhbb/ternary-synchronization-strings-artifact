import FormalAudit.CurrentIntervalEntropy
import FormalAudit.CurrentNumerics
import FormalAudit.ConcreteDependency

namespace TernarySyncAudit

open Finset

/-! The current-paper event family uses cutoff and deletion denominator 1000.
The split experiment and the dependency graph are instantiated on the same
finite product of branch choices. -/

noncomputable def currentFiniteIntervalBadEvent
    {N start ell : ℕ} (outer : ℕ → Symbol) : Finset (Fin N → Choice) := by
  classical
  exact Finset.univ.filter fun branch =>
    finiteFirstInterval (start := start) (ell := ell) outer branch ∈
      deletionBall
        (finiteSecondInterval (start := start) (ell := ell) outer branch)
        (currentSmallDeletions ell)

/-- Uniform mass of the actual bad event on the common global choice space. -/
noncomputable def currentFiniteIntervalBadMass
    {N start ell : ℕ} (outer : ℕ → Symbol) : ℝ :=
  (currentFiniteIntervalBadEvent (N := N) (start := start) (ell := ell) outer).card /
    Fintype.card (Fin N → Choice)

/-- The split conditional experiment and the global experiment have exactly the same
bad-event predicate under the choice-vector bijection. -/
theorem current_split_bad_predicate_iff
    {N start ell : ℕ} (outer : ℕ → Symbol)
    (hell : 18 ≤ ell) (supportFits : start + 2 * ell ≤ 18 * N)
    (pair : OutsideChoices N (firstFreeBlock start) (freeBlockCount ell) ×
      (Fin (freeBlockCount ell) → Choice)) :
    concreteFirstInterval (N := N) (start := start) (ell := ell)
        outer pair.1 pair.2 ∈
      currentConcreteBadValues (N := N) (start := start) (ell := ell) outer pair.1 ↔
      finiteFirstInterval (N := N) (start := start) (ell := ell) outer
          (choiceSplitEquiv (selected_free_range_fits hell supportFits) pair) ∈
        deletionBall
          (finiteSecondInterval (N := N) (start := start) (ell := ell) outer
            (choiceSplitEquiv (selected_free_range_fits hell supportFits) pair))
          (currentSmallDeletions ell) := by
  rcases pair with ⟨outside, free⟩
  have secondEquality :=
    concreteSecondInterval_independent outer hell supportFits outside free
  have firstEquality :
      finiteFirstInterval (N := N) (start := start) (ell := ell) outer
          (choiceSplitEquiv (selected_free_range_fits hell supportFits)
            (outside, free)) =
        concreteFirstInterval outer outside free := by
    rfl
  have secondGlobalEquality :
      finiteSecondInterval (N := N) (start := start) (ell := ell) outer
          (choiceSplitEquiv (selected_free_range_fits hell supportFits)
            (outside, free)) =
        concreteSecondInterval outer outside := by
    exact secondEquality
  unfold currentConcreteBadValues
  rw [firstEquality, secondGlobalEquality]

/-- Exact cardinal preservation of the event under the outside/free decomposition. -/
theorem current_split_bad_event_card_eq
    {N start ell : ℕ} (outer : ℕ → Symbol)
    (hell : 18 ≤ ell) (supportFits : start + 2 * ell ≤ 18 * N) :
    (productBadEvent
        (concreteFirstInterval (N := N) (start := start) (ell := ell) outer)
        (currentConcreteBadValues (N := N) (start := start) (ell := ell) outer)).card =
      (currentFiniteIntervalBadEvent (N := N) (start := start) (ell := ell) outer).card := by
  classical
  let fits := selected_free_range_fits hell supportFits
  let split := choiceSplitEquiv fits
  let splitEvent := productBadEvent
    (concreteFirstInterval (N := N) (start := start) (ell := ell) outer)
    (currentConcreteBadValues (N := N) (start := start) (ell := ell) outer)
  let globalEvent := currentFiniteIntervalBadEvent
    (N := N) (start := start) (ell := ell) outer
  have imageEquality : splitEvent.image split = globalEvent := by
    ext branch
    constructor
    · intro hbranch
      rcases Finset.mem_image.mp hbranch with ⟨pair, pairBad, pairMaps⟩
      have pairPredicate :
          concreteFirstInterval outer pair.1 pair.2 ∈
            currentConcreteBadValues outer pair.1 := by
        exact (Finset.mem_filter.mp pairBad).2
      have globalPredicate :=
        (current_split_bad_predicate_iff outer hell supportFits pair).mp pairPredicate
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [split, fits, pairMaps] using globalPredicate
    · intro hbranch
      have globalPredicate := (Finset.mem_filter.mp hbranch).2
      let pair := split.symm branch
      have pairPredicate :
          concreteFirstInterval outer pair.1 pair.2 ∈
            currentConcreteBadValues outer pair.1 := by
        apply (current_split_bad_predicate_iff outer hell supportFits pair).mpr
        simpa [pair, split, fits] using globalPredicate
      apply Finset.mem_image.mpr
      refine ⟨pair, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairPredicate⟩
      · simp [pair]
  calc
    (productBadEvent
        (concreteFirstInterval (N := N) (start := start) (ell := ell) outer)
        (currentConcreteBadValues (N := N) (start := start) (ell := ell) outer)).card =
        (splitEvent.image split).card := by
          symm
          exact Finset.card_image_of_injective splitEvent split.injective
    _ = globalEvent.card := by rw [imageEquality]
    _ = (currentFiniteIntervalBadEvent
        (N := N) (start := start) (ell := ell) outer).card := rfl

theorem current_finite_interval_bad_mass_lt
    {N start ell : ℕ} (outer : ℕ → Symbol)
    (hell : 1000 < ell) (supportFits : start + 2 * ell ≤ 18 * N) :
    currentFiniteIntervalBadMass (N := N) (start := start) (ell := ell) outer <
      Real.exp (-(9 : ℝ) * ell / 500) := by
  have hellEighteen : 18 ≤ ell := by omega
  have fits := selected_free_range_fits hellEighteen supportFits
  have cardDomain := Fintype.card_congr (choiceSplitEquiv fits)
  have massEquality :
      currentFiniteIntervalBadMass (N := N) (start := start) (ell := ell) outer =
        uniformProductBadMass
          (concreteFirstInterval (N := N) (start := start) (ell := ell) outer)
          (currentConcreteBadValues (N := N) (start := start) (ell := ell) outer) := by
    unfold currentFiniteIntervalBadMass uniformProductBadMass
    rw [← current_split_bad_event_card_eq outer hellEighteen supportFits, cardDomain]
  rw [massEquality]
  exact current_concrete_interval_bad_mass_lt outer hell supportFits

theorem currentFiniteIntervalBadEvent_dependsOn
    {N start ell : ℕ} (outer : ℕ → Symbol)
    (supportFits : start + 2 * ell ≤ 18 * N) :
    DependsOn
      (currentFiniteIntervalBadEvent (N := N) (start := start) (ell := ell) outer)
      (intervalBlockSupport N start ell) := by
  classical
  intro left right agree
  have firstEquality :
      finiteFirstInterval (N := N) (start := start) (ell := ell) outer left =
        finiteFirstInterval (N := N) (start := start) (ell := ell) outer right := by
    funext position
    exact codeStream_eq_on_intervalBlockSupport outer left right
      (by omega) supportFits agree
  have secondEquality :
      finiteSecondInterval (N := N) (start := start) (ell := ell) outer left =
        finiteSecondInterval (N := N) (start := start) (ell := ell) outer right := by
    funext position
    simpa [finiteSecondInterval, streamInterval, Nat.add_assoc] using
      (codeStream_eq_on_intervalBlockSupport outer left right
        (position := ell + position.val) (by omega) supportFits agree)
  simp only [currentFiniteIntervalBadEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [firstEquality, secondEquality]

/-- A finite index for every long adjacent-pair event that fits in `18*N`
characters.  The redundant finite bounds make the event family manifestly finite. -/
abbrev CurrentLongIntervalIndex (N : ℕ) :=
  {pair : Fin (18 * N + 1) × Fin (18 * N + 1) //
    1000 < pair.2.val ∧ pair.1.val + 2 * pair.2.val ≤ 18 * N}

def CurrentLongIntervalIndex.start {N : ℕ} (event : CurrentLongIntervalIndex N) : ℕ :=
  event.val.1.val

def CurrentLongIntervalIndex.length {N : ℕ} (event : CurrentLongIntervalIndex N) : ℕ :=
  event.val.2.val

theorem CurrentLongIntervalIndex.long {N : ℕ} (event : CurrentLongIntervalIndex N) :
    1000 < event.length := event.property.1

theorem CurrentLongIntervalIndex.fits {N : ℕ} (event : CurrentLongIntervalIndex N) :
    event.start + 2 * event.length ≤ 18 * N := event.property.2

/-- Actual event family used in the finite variable-model LLL. -/
noncomputable def currentLongIntervalEvent
    (N : ℕ) (outer : ℕ → Symbol) (event : CurrentLongIntervalIndex N) :
    Finset (Fin N → Choice) :=
  currentFiniteIntervalBadEvent (N := N) (start := event.start)
    (ell := event.length) outer

def currentLongIntervalSupport
    (N : ℕ) (event : CurrentLongIntervalIndex N) : Finset (Fin N) :=
  intervalBlockSupport N event.start event.length

theorem currentLongIntervalEvent_dependsOn
    (N : ℕ) (outer : ℕ → Symbol) (event : CurrentLongIntervalIndex N) :
    DependsOn (currentLongIntervalEvent N outer event) (currentLongIntervalSupport N event) := by
  exact currentFiniteIntervalBadEvent_dependsOn outer event.fits

/-- Two different events are neighbors exactly when their macroblock supports meet. -/
def currentLongIntervalNeighbors
    (N : ℕ) (event : CurrentLongIntervalIndex N) : Finset (CurrentLongIntervalIndex N) :=
  Finset.univ.filter fun other =>
    other ≠ event ∧ ¬Disjoint (currentLongIntervalSupport N event) (currentLongIntervalSupport N other)

theorem current_nonneighbor_support_disjoint
    {N : ℕ} (event : CurrentLongIntervalIndex N) (S : Finset (CurrentLongIntervalIndex N))
    (eventNotIn : event ∉ S) (nonneighbors : Disjoint S (currentLongIntervalNeighbors N event)) :
    ∀ other ∈ S,
      Disjoint (currentLongIntervalSupport N event) (currentLongIntervalSupport N other) := by
  intro other otherIn
  by_contra notDisjoint
  have otherNe : other ≠ event := by
    intro equality
    subst equality
    exact eventNotIn otherIn
  have otherNeighbor : other ∈ currentLongIntervalNeighbors N event := by
    simp [currentLongIntervalNeighbors, otherNe, notDisjoint]
  exact Finset.disjoint_left.mp nonneighbors otherIn otherNeighbor

/-- The precise dependency equality required by the asymmetric LLL, now derived
from disjoint macroblock coordinates rather than postulated. -/
theorem current_concrete_long_interval_dependency
    (N : ℕ) (outer : ℕ → Symbol)
    (event : CurrentLongIntervalIndex N) (S : Finset (CurrentLongIntervalIndex N))
    (eventNotIn : event ∉ S)
    (nonneighbors : Disjoint S (currentLongIntervalNeighbors N event)) :
    finiteBadAvoidMass (currentLongIntervalEvent N outer) event S =
      finiteEventMass (currentLongIntervalEvent N outer) event *
        finiteAvoidMass (currentLongIntervalEvent N outer) S := by
  apply variable_dependency_equality
    (currentLongIntervalEvent N outer) (currentLongIntervalSupport N)
    (currentLongIntervalEvent_dependsOn N outer) event S
  exact current_nonneighbor_support_disjoint event S eventNotIn nonneighbors

theorem current_intersecting_support_start_bounds
    {N : ℕ} (left right : CurrentLongIntervalIndex N)
    (intersects : ¬Disjoint (currentLongIntervalSupport N left) (currentLongIntervalSupport N right)) :
    right.start < left.start + 2 * left.length + 18 ∧
      left.start < right.start + 2 * right.length + 18 := by
  rcases Finset.not_disjoint_iff.mp intersects with ⟨block, blockLeft, blockRight⟩
  have leftFacts := (Finset.mem_filter.mp blockLeft).2
  have rightFacts := (Finset.mem_filter.mp blockRight).2
  constructor <;> omega

/-- At any fixed second length `r`, the start position injects all neighbors
into an interval of length `2*ell+2*r+35`. -/
theorem current_neighbor_length_fiber_card_le
    {N : ℕ} (event : CurrentLongIntervalIndex N) (r : ℕ) :
    ((currentLongIntervalNeighbors N event).filter fun other => other.length = r).card ≤
      2 * event.length + 2 * r + 35 := by
  classical
  let fiber := (currentLongIntervalNeighbors N event).filter fun other => other.length = r
  let coordinate : CurrentLongIntervalIndex N → ℕ := fun other =>
    other.start + 2 * r + 17 - event.start
  let target := Finset.range (2 * event.length + 2 * r + 35)
  have cardBound : fiber.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn coordinate
    · intro other otherIn
      have neighborIn : other ∈ currentLongIntervalNeighbors N event :=
        (Finset.mem_filter.mp otherIn).1
      have lengthEq : other.length = r := (Finset.mem_filter.mp otherIn).2
      have intersects :
          ¬Disjoint (currentLongIntervalSupport N event) (currentLongIntervalSupport N other) :=
        (Finset.mem_filter.mp neighborIn).2.2
      have bounds := current_intersecting_support_start_bounds event other intersects
      rw [lengthEq] at bounds
      have lower : event.start ≤ other.start + 2 * r + 17 := by omega
      have coordinateEquation :
          coordinate other + event.start = other.start + 2 * r + 17 := by
        dsimp [coordinate]
        exact Nat.sub_add_cancel lower
      change coordinate other ∈
        Finset.range (2 * event.length + 2 * r + 35)
      apply Finset.mem_range.mpr
      omega
    · intro left leftIn right rightIn coordinateEq
      have leftNeighbor : left ∈ currentLongIntervalNeighbors N event :=
        (Finset.mem_filter.mp leftIn).1
      have rightNeighbor : right ∈ currentLongIntervalNeighbors N event :=
        (Finset.mem_filter.mp rightIn).1
      have leftLength : left.length = r := (Finset.mem_filter.mp leftIn).2
      have rightLength : right.length = r := (Finset.mem_filter.mp rightIn).2
      have leftBounds := current_intersecting_support_start_bounds event left
        (Finset.mem_filter.mp leftNeighbor).2.2
      have rightBounds := current_intersecting_support_start_bounds event right
        (Finset.mem_filter.mp rightNeighbor).2.2
      have startEq : left.start = right.start := by
        dsimp [coordinate] at coordinateEq
        omega
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        exact startEq
      · apply Fin.ext
        exact leftLength.trans rightLength.symm
  simpa [fiber, target] using cardBound

/-- The paper's simpler per-length estimate follows with ample slack. -/
theorem current_neighbor_length_fiber_card_le_three
    {N : ℕ} (event : CurrentLongIntervalIndex N) (r : ℕ) :
    ((currentLongIntervalNeighbors N event).filter fun other => other.length = r).card ≤
      3 * (event.length + r) := by
  have base := current_neighbor_length_fiber_card_le event r
  have lengthLarge : 35 ≤ event.length + r := by
    have := event.long
    omega
  omega

noncomputable def currentLongIntervalCharge {N : ℕ} (event : CurrentLongIntervalIndex N) : ℝ :=
  Real.exp (-(event.length : ℝ) / 80)

private theorem current_neighbor_terms_summable (ell : ℕ) :
    Summable (fun k : ℕ => 3 * ((ell + 1000 + k : ℕ) : ℝ) *
      Real.exp (-((1000 + k : ℕ) : ℝ) / 80)) := by
  let r := Real.exp (-(1 : ℝ) / 80)
  have rNorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have h := (((summable_geometric_of_norm_lt_one rNorm).mul_left
    ((ell : ℝ) + 1000)).add
    (hasSum_coe_mul_geometric_of_norm_lt_one rNorm).summable).mul_left
      (3 * Real.exp (-(1000 : ℝ) / 80))
  refine h.congr ?_
  intro k
  have exponent : -((1000 + k : ℕ) : ℝ) / 80 =
      -(1000 : ℝ) / 80 + (k : ℝ) * (-(1 : ℝ) / 80) := by push_cast; ring
  rw [exponent, Real.exp_add, Real.exp_nat_mul]
  dsimp [r]
  push_cast
  ring

theorem current_concrete_neighbor_charge_sum_lt
    {N : ℕ} (event : CurrentLongIntervalIndex N) :
    (∑ other ∈ currentLongIntervalNeighbors N event, currentLongIntervalCharge other) <
      (event.length : ℝ) / 490 := by
  classical
  let neighbors := currentLongIntervalNeighbors N event
  let lengthOffset : CurrentLongIntervalIndex N → ℕ := fun other => other.length - 1000
  have mapsTo : (neighbors : Set (CurrentLongIntervalIndex N)).MapsTo lengthOffset
      (Finset.range (18 * N + 1)) := by
    intro other otherIn
    change lengthOffset other ∈ Finset.range (18 * N + 1)
    simp only [Finset.mem_range]
    have lengthBound : other.length < 18 * N + 1 := other.val.2.isLt
    dsimp [lengthOffset]
    omega
  have fiberwise :
      (∑ other ∈ neighbors, currentLongIntervalCharge other) =
        ∑ k ∈ Finset.range (18 * N + 1),
          ∑ other ∈ neighbors with lengthOffset other = k,
            currentLongIntervalCharge other := by
    symm
    exact Finset.sum_fiberwise_of_maps_to mapsTo currentLongIntervalCharge
  rw [fiberwise]
  have eachFiber (k : ℕ) :
      (∑ other ∈ neighbors with lengthOffset other = k,
          currentLongIntervalCharge other) ≤
        3 * ((event.length + 1000 + k : ℕ) : ℝ) *
          Real.exp (-((1000 + k : ℕ) : ℝ) / 80) := by
    let fiber := neighbors.filter fun other => lengthOffset other = k
    have fiberEquality :
        fiber = neighbors.filter fun other => other.length = 1000 + k := by
      ext other
      simp only [fiber, Finset.mem_filter]
      constructor
      · rintro ⟨neighborIn, offsetEq⟩
        refine ⟨neighborIn, ?_⟩
        have long := other.long
        dsimp [lengthOffset] at offsetEq
        omega
      · rintro ⟨neighborIn, lengthEq⟩
        refine ⟨neighborIn, ?_⟩
        dsimp [lengthOffset]
        omega
    have lengthIdentity : ∀ other ∈ fiber, other.length = 1000 + k := by
      intro other otherIn
      have offsetEq := (Finset.mem_filter.mp otherIn).2
      have long := other.long
      dsimp [lengthOffset] at offsetEq
      omega
    have sumIdentity :
        (∑ other ∈ neighbors with lengthOffset other = k,
            currentLongIntervalCharge other) =
          (fiber.card : ℝ) *
            Real.exp (-((1000 + k : ℕ) : ℝ) / 80) := by
      change (∑ other ∈ fiber, currentLongIntervalCharge other) = _
      calc
        (∑ other ∈ fiber, currentLongIntervalCharge other) =
            ∑ _other ∈ fiber,
              Real.exp (-((1000 + k : ℕ) : ℝ) / 80) := by
          apply Finset.sum_congr rfl
          intro other otherIn
          unfold currentLongIntervalCharge
          rw [lengthIdentity other otherIn]
        _ = (fiber.card : ℝ) *
              Real.exp (-((1000 + k : ℕ) : ℝ) / 80) := by
          simp
    rw [sumIdentity]
    have cardBoundNat := current_neighbor_length_fiber_card_le_three event (1000 + k)
    have fiberCardBoundNat :
        fiber.card ≤ 3 * (event.length + (1000 + k)) := by
      rw [fiberEquality]
      change
        ((currentLongIntervalNeighbors N event).filter
          fun other => other.length = 1000 + k).card ≤
            3 * (event.length + (1000 + k))
      exact cardBoundNat
    have cardBoundCast :
        (fiber.card : ℝ) ≤ ((3 * (event.length + (1000 + k)) : ℕ) : ℝ) := by
      exact (Nat.cast_le).2 fiberCardBoundNat
    have castIdentity :
        ((3 * (event.length + (1000 + k)) : ℕ) : ℝ) =
          3 * ((event.length + 1000 + k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [castIdentity] at cardBoundCast
    exact mul_le_mul_of_nonneg_right cardBoundCast (Real.exp_nonneg _)
  calc
    (∑ k ∈ Finset.range (18 * N + 1),
        ∑ other ∈ neighbors with lengthOffset other = k,
          currentLongIntervalCharge other) ≤
        ∑ k ∈ Finset.range (18 * N + 1),
          3 * ((event.length + 1000 + k : ℕ) : ℝ) *
            Real.exp (-((1000 + k : ℕ) : ℝ) / 80) := by
      exact Finset.sum_le_sum fun k _ => eachFiber k
    _ ≤ ∑' k : ℕ, 3 * ((event.length + 1000 + k : ℕ) : ℝ) *
          Real.exp (-((1000 + k : ℕ) : ℝ) / 80) := by
      exact (current_neighbor_terms_summable event.length).sum_le_tsum _
        (fun _ _ => by positivity)
    _ < (event.length : ℝ) / 490 :=
      current_neighbor_charge_series_lt event.length (by have := event.long; omega)

theorem current_exists_choices_avoiding_all_long_events
    (N : ℕ) (outer : ℕ → Symbol) :
    (avoidOutcomes (currentLongIntervalEvent N outer)
      (Finset.univ : Finset (CurrentLongIntervalIndex N))).Nonempty := by
  apply finite_asymmetric_lll_exists
    (Finset.univ : Finset (CurrentLongIntervalIndex N))
    (currentLongIntervalEvent N outer)
    (currentLongIntervalNeighbors N)
    currentLongIntervalCharge
  · intro event
    exact Real.exp_nonneg _
  · intro event
    exact (current_charge_lt_half event.long).trans (by norm_num)
  · intro event S eventNotIn nonneighbors
    exact current_concrete_long_interval_dependency N outer event S eventNotIn nonneighbors
  · intro event
    unfold currentLongIntervalCharge
    apply (current_lll_numeric_closure (currentLongIntervalNeighbors N event)
      (fun other => Real.exp (-(other.length : ℝ) / 80)) event.length
      (finiteEventMass (currentLongIntervalEvent N outer) event)
      (by have := event.long; omega) ?_ (fun _ _ => Real.exp_nonneg _)
      (fun other _ => (current_charge_lt_half other.long).le) ?_).le
    · exact current_finite_interval_bad_mass_lt outer event.long event.fits
    · exact current_concrete_neighbor_charge_sum_lt event

/-- Elementwise form of the same theorem, convenient for the synchronization
conclusion: no indexed long event contains the selected branch vector. -/
theorem current_exists_choice_vector_with_no_long_bad_interval
    (N : ℕ) (outer : ℕ → Symbol) :
    ∃ branch : Fin N → Choice,
      ∀ event : CurrentLongIntervalIndex N,
        branch ∉ currentLongIntervalEvent N outer event := by
  rcases current_exists_choices_avoiding_all_long_events N outer with ⟨branch, branchAvoids⟩
  refine ⟨branch, ?_⟩
  have avoidsEvery :
      ∀ event ∈ (Finset.univ : Finset (CurrentLongIntervalIndex N)),
        branch ∉ currentLongIntervalEvent N outer event := by
    simpa only [avoidOutcomes, Finset.mem_filter, Finset.mem_univ, true_and]
      using branchAvoids
  intro event
  exact avoidsEvery event (Finset.mem_univ event)

end TernarySyncAudit
