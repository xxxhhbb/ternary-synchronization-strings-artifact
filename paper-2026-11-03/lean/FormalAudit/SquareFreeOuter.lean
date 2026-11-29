import FormalAudit.ConcreteBridge

namespace TernarySyncAudit

/-- The prefix of length `limit` contains no square. -/
def SquareFreePrefix (stream : ℕ → α) (limit : ℕ) : Prop :=
  ∀ start period, 0 < period → start + 2 * period ≤ limit →
    ¬(∀ offset, offset < period →
      stream (start + offset) = stream (start + period + offset))

private theorem squareFreePrefix_from_boundary_interface
    (stream : ℕ → α) (outer : ℕ → β) (limit : ℕ)
    (shortSafe : ∀ start period, period ≤ 34 → start + 2 * period ≤ limit → ¬IsSquareAt stream start period)
    (nonalignedSafe :
      ∀ aligned period,
        aligned % 18 = 0 → period % 18 ≠ 0 → aligned + period + 18 ≤ limit →
        ¬∀ offset, offset < 18 →
          stream (aligned + offset) = stream (aligned + period + offset))
    (wholeBlockDecodes :
      ∀ left right,
        (∀ offset, offset < 18 →
          stream (18 * left + offset) = stream (18 * right + offset)) →
        outer left = outer right)
    (suffixSevenDecodes :
      ∀ left right startOffset,
        startOffset ≤ 11 →
        (∀ offset, startOffset ≤ offset → offset < 18 →
          stream (18 * left + offset) = stream (18 * right + offset)) →
        outer left = outer right)
    (prefixSevenDecodes :
      ∀ left right endOffset,
        7 ≤ endOffset →
        (∀ offset, offset < endOffset →
          stream (18 * left + offset) = stream (18 * right + offset)) →
        outer left = outer right)
    (outerSquareFree : SquareFreePrefix outer (limit / 18 + 5)) :
    SquareFreePrefix stream limit := by
  intro start period periodPositive fits periodic
  by_cases short : period ≤ 34
  · exact shortSafe start period short fits ⟨periodPositive, periodic⟩

  have large : 35 ≤ period := period_after_short_case short

  by_cases alignedPeriod : period % 18 = 0
  · let blockIndex := start / 18
    let startOffset := start % 18
    let quotient := period / 18
    have startOffsetLt : startOffset < 18 := by
      exact Nat.mod_lt _ (by omega)
    have startDecomposition : startOffset + 18 * blockIndex = start := by
      exact Nat.mod_add_div start 18
    have startEq : start = 18 * blockIndex + startOffset := by
      omega
    have periodDecomposition : period = 18 * quotient := by
      have raw := Nat.mod_add_div period 18
      omega
    have quotientAtLeastTwo : 2 ≤ quotient := by
      exact aligned_period_has_two_blocks periodDecomposition large

    by_cases startsAtBoundary : startOffset = 0
    · have startAligned : start = 18 * blockIndex := by
        omega
      have repeatedOuter :
          ∀ offset, offset < quotient →
            outer (blockIndex + offset) =
              outer (blockIndex + quotient + offset) := by
          intro outerOffset outerOffsetLt
          apply wholeBlockDecodes
          intro inside insideLt
          let squareOffset := 18 * outerOffset + inside
          have squareOffsetLt : squareOffset < period := by
            dsimp [squareOffset]
            omega
          have equality := periodic squareOffset squareOffsetLt
          have leftArgument :
              18 * (blockIndex + outerOffset) + inside =
                start + squareOffset := by
            dsimp [squareOffset]
            omega
          have rightArgument :
              18 * (blockIndex + quotient + outerOffset) + inside =
                start + period + squareOffset := by
            dsimp [squareOffset]
            omega
          rw [leftArgument, rightArgument]
          exact equality
      exact
        (outerSquareFree blockIndex quotient (by omega) (by omega)) repeatedOuter

    · have startOffsetPositive : 1 ≤ startOffset := by omega

      have middleEquality :
          ∀ middle, 1 ≤ middle → middle < quotient →
            outer (blockIndex + middle) =
              outer (blockIndex + quotient + middle) := by
        intro middle middlePositive middleLt
        apply wholeBlockDecodes
        intro inside insideLt
        let squareOffset :=
          (18 - startOffset) + 18 * (middle - 1) + inside
        have offsetCompletes : startOffset + (18 - startOffset) = 18 := by
          exact Nat.add_sub_of_le (by omega)
        have middleRestores : middle - 1 + 1 = middle := by
          exact Nat.sub_add_cancel middlePositive
        have squareOffsetLt : squareOffset < period := by
          dsimp [squareOffset]
          omega
        have equality := periodic squareOffset squareOffsetLt
        have leftArgument :
            18 * (blockIndex + middle) + inside =
              start + squareOffset := by
          dsimp [squareOffset]
          omega
        have rightArgument :
            18 * (blockIndex + quotient + middle) + inside =
              start + period + squareOffset := by
          dsimp [squareOffset]
          omega
        rw [leftArgument, rightArgument]
        exact equality

      rcases offset_signature_cover startOffsetPositive (by omega) with
        suffixCase | prefixCase
      · have firstBlockEquality :
            outer blockIndex = outer (blockIndex + quotient) := by
          apply suffixSevenDecodes blockIndex (blockIndex + quotient) startOffset suffixCase
          intro inside insideLower insideUpper
          let squareOffset := inside - startOffset
          have insideRestores :
              startOffset + (inside - startOffset) = inside := by
            exact Nat.add_sub_of_le insideLower
          have squareOffsetLt : squareOffset < period := by
            dsimp [squareOffset]
            omega
          have equality := periodic squareOffset squareOffsetLt
          have leftArgument :
              18 * blockIndex + inside = start + squareOffset := by
            dsimp [squareOffset]
            omega
          have rightArgument :
              18 * (blockIndex + quotient) + inside =
                start + period + squareOffset := by
            dsimp [squareOffset]
            omega
          rw [leftArgument, rightArgument]
          exact equality

        have repeatedOuter :
            ∀ offset, offset < quotient →
              outer (blockIndex + offset) =
                outer (blockIndex + quotient + offset) := by
          intro outerOffset outerOffsetLt
          by_cases first : outerOffset = 0
          · simpa [first] using firstBlockEquality
          · exact middleEquality outerOffset (by omega) outerOffsetLt
        exact
          (outerSquareFree blockIndex quotient (by omega) (by omega)) repeatedOuter

      · have lastBlockEquality :
            outer (blockIndex + quotient) =
              outer (blockIndex + 2 * quotient) := by
          apply
            prefixSevenDecodes
              (blockIndex + quotient) (blockIndex + 2 * quotient)
              startOffset prefixCase
          intro inside insideLt
          let squareOffset := period - startOffset + inside
          have periodRestores :
              startOffset + (period - startOffset) = period := by
            exact Nat.add_sub_of_le (by omega)
          have squareOffsetLt : squareOffset < period := by
            dsimp [squareOffset]
            omega
          have equality := periodic squareOffset squareOffsetLt
          have leftArgument :
              18 * (blockIndex + quotient) + inside =
                start + squareOffset := by
            dsimp [squareOffset]
            omega
          have rightArgument :
              18 * (blockIndex + 2 * quotient) + inside =
                start + period + squareOffset := by
            dsimp [squareOffset]
            omega
          rw [leftArgument, rightArgument]
          exact equality

        have repeatedOuter :
            ∀ offset, offset < quotient →
              outer (blockIndex + 1 + offset) =
                outer (blockIndex + 1 + quotient + offset) := by
          intro outerOffset outerOffsetLt
          by_cases last : outerOffset + 1 = quotient
          · have leftIndex :
                blockIndex + 1 + outerOffset = blockIndex + quotient := by
              omega
            have rightIndex :
                blockIndex + 1 + quotient + outerOffset =
                  blockIndex + 2 * quotient := by
              omega
            rw [leftIndex, rightIndex]
            exact lastBlockEquality
          · have middleLt : outerOffset + 1 < quotient := by omega
            have leftIndex :
                blockIndex + 1 + outerOffset =
                  blockIndex + (outerOffset + 1) := by
              omega
            have rightIndex :
                blockIndex + 1 + quotient + outerOffset =
                  blockIndex + quotient + (outerOffset + 1) := by
              omega
            rw [leftIndex, rightIndex]
            exact middleEquality (outerOffset + 1) (by omega) middleLt
        exact
          (outerSquareFree (blockIndex + 1) quotient (by omega) (by omega)) repeatedOuter

  · rcases exists_aligned_eighteen_window (start := start) large with
      ⟨aligned, alignedMod, alignedLower, alignedUpper⟩
    apply nonalignedSafe aligned period alignedMod alignedPeriod (by omega)
    intro inside insideLt
    let squareOffset := aligned - start + inside
    have cancelSub : start + (aligned - start) = aligned := by
      exact Nat.add_sub_of_le alignedLower
    have squareOffsetLt : squareOffset < period := by
      dsimp [squareOffset]
      omega
    have equality := periodic squareOffset squareOffsetLt
    have leftArgument : aligned + inside = start + squareOffset := by
      dsimp [squareOffset]
      omega
    have rightArgument :
        aligned + period + inside = start + period + squareOffset := by
      dsimp [squareOffset]
      omega
    rw [leftArgument, rightArgument]
    exact equality

private theorem prefix_outer_adjacent_distinct {outer : ℕ → β} {limit : ℕ}
    (outerSquareFree : SquareFreePrefix outer limit) (block : ℕ) (fits : block + 2 ≤ limit) :
    outer block ≠ outer (block + 1) := by
  intro adjacentEqual
  apply outerSquareFree block 1 (by omega) fits
  intro offset offsetLt
  have offsetZero : offset = 0 := by omega
  simpa [offsetZero] using adjacentEqual

private theorem prefix_five_outer_symbols_are_safe {outer : ℕ → Symbol} {limit : ℕ}
    (outerSquareFree : SquareFreePrefix outer limit) :
    ∀ block, block + 5 ≤ limit →
      squareFreeB
        [outer block, outer (block + 1), outer (block + 2),
          outer (block + 3), outer (block + 4)] = true := by
  intro block fits
  have periodTwoAt (base : ℕ) (baseFits : base + 4 ≤ limit) :
      outer base ≠ outer (base + 2) ∨
        outer (base + 1) ≠ outer (base + 3) := by
    by_cases firstMismatch : outer base ≠ outer (base + 2)
    · exact Or.inl firstMismatch
    · right
      intro secondEqual
      apply outerSquareFree base 2 (by omega) baseFits
      intro offset offsetLt
      have offsetCases : offset = 0 ∨ offset = 1 := by omega
      rcases offsetCases with offsetZero | offsetOne
      · subst offset
        simpa using firstMismatch
      · subst offset
        simpa only [Nat.add_zero, Nat.add_assoc] using secondEqual
  apply five_symbols_square_free_of_local_obstructions
  · exact prefix_outer_adjacent_distinct outerSquareFree block (by omega)
  · simpa [Nat.add_assoc] using prefix_outer_adjacent_distinct outerSquareFree (block + 1) (by omega)
  · simpa [Nat.add_assoc] using prefix_outer_adjacent_distinct outerSquareFree (block + 2) (by omega)
  · simpa [Nat.add_assoc] using prefix_outer_adjacent_distinct outerSquareFree (block + 3) (by omega)
  · exact periodTwoAt block (by omega)
  · simpa [Nat.add_assoc] using periodTwoAt (block + 1) (by omega)

private theorem prefix_shortSafe_of_realization
    {stream : ℕ → Symbol} {outer : ℕ → Symbol} {branch : ℕ → Choice} {limit : ℕ}
    (realizes : RealizesCodeStream stream outer branch)
    (fiveOuterSafe :
      ∀ block, block + 5 ≤ limit / 18 + 5 →
        squareFreeB
          [outer block, outer (block + 1), outer (block + 2),
            outer (block + 3), outer (block + 4)] = true) :
    ∀ start period, period ≤ 34 → start + 2 * period ≤ limit → ¬IsSquareAt stream start period := by
  intro start period periodBound fits square
  rcases square with ⟨periodPositive, periodic⟩
  let block := start / 18
  let localStart := start % 18
  have localStartLt : localStart < 18 := by
    exact Nat.mod_lt _ (by omega)
  have startDecomposition : localStart + 18 * block = start := by
    exact Nat.mod_add_div start 18
  let boundedStart : Fin 90 := ⟨localStart, by omega⟩
  let boundedPeriod : Fin 35 := ⟨period, by omega⟩
  obtain ⟨mismatch, mismatchProof⟩ :=
    five_block_short_windows_have_mismatch
      (outer block) (outer (block + 1)) (outer (block + 2))
      (outer (block + 3)) (outer (block + 4))
      (branch block) (branch (block + 1)) (branch (block + 2))
      (branch (block + 3)) (branch (block + 4))
      boundedStart boundedPeriod (fiveOuterSafe block (by dsimp [block]; omega)) periodPositive (by
        dsimp [boundedStart, boundedPeriod]
        omega)
  apply mismatchProof
  have firstPositionBound : localStart + mismatch.val < 90 := by
    omega
  have secondPositionBound : localStart + period + mismatch.val < 90 := by
    omega
  calc
    symbolAt
        (fiveBlockImage
          (outer block) (outer (block + 1)) (outer (block + 2))
          (outer (block + 3)) (outer (block + 4))
          (branch block) (branch (block + 1)) (branch (block + 2))
          (branch (block + 3)) (branch (block + 4)))
        (boundedStart.val + mismatch.val) =
        stream (18 * block + (localStart + mismatch.val)) := by
      dsimp [boundedStart]
      exact (realizes.fiveBlocks block _ firstPositionBound).symm
    _ = stream (start + mismatch.val) := by
      congr 1
      omega
    _ = stream (start + period + mismatch.val) :=
      periodic mismatch.val mismatch.isLt
    _ = stream (18 * block + (localStart + period + mismatch.val)) := by
      congr 1
      omega
    _ = symbolAt
        (fiveBlockImage
          (outer block) (outer (block + 1)) (outer (block + 2))
          (outer (block + 3)) (outer (block + 4))
          (branch block) (branch (block + 1)) (branch (block + 2))
          (branch (block + 3)) (branch (block + 4)))
        (boundedStart.val + boundedPeriod.val + mismatch.val) := by
      dsimp [boundedStart, boundedPeriod]
      exact realizes.fiveBlocks block _ secondPositionBound

private theorem prefix_nonalignedSafe_of_realization
    {stream : ℕ → Symbol} {outer : ℕ → Symbol} {branch : ℕ → Choice} {limit : ℕ}
    (realizes : RealizesCodeStream stream outer branch)
    (outerSquareFree : SquareFreePrefix outer (limit / 18 + 5)) :
    ∀ aligned period,
      aligned % 18 = 0 → period % 18 ≠ 0 → aligned + period + 18 ≤ limit →
      ¬∀ offset, offset < 18 →
        stream (aligned + offset) = stream (aligned + period + offset) := by
  intro aligned period alignedMod periodModNonzero fits equalFactor
  let candidateBlock := aligned / 18
  let target := aligned + period
  let targetBlock := target / 18
  let targetOffset := target % 18
  have alignedDecomposition : aligned % 18 + 18 * candidateBlock = aligned := by
    exact Nat.mod_add_div aligned 18
  have alignedEq : aligned = 18 * candidateBlock := by
    omega
  have targetDecomposition : targetOffset + 18 * targetBlock = target := by
    exact Nat.mod_add_div target 18
  have targetEq : target = 18 * targetBlock + targetOffset := by
    omega
  have periodRemainderLt : period % 18 < 18 := by
    exact Nat.mod_lt _ (by omega)
  have targetOffsetEq : targetOffset = period % 18 := by
    dsimp [targetOffset, target]
    rw [Nat.add_mod]
    simp [alignedMod, Nat.mod_eq_of_lt periodRemainderLt]
  have targetOffsetPositive : 0 < targetOffset := by
    omega
  have targetOffsetLt : targetOffset < 18 := by
    exact Nat.mod_lt _ (by omega)
  have adjacentDistinct : outer targetBlock ≠ outer (targetBlock + 1) := by
    exact prefix_outer_adjacent_distinct outerSquareFree targetBlock (by
      dsimp [targetBlock, target]
      omega)
  let encodedOffset : Fin 17 := ⟨targetOffset - 1, by omega⟩
  obtain ⟨position, mismatch⟩ :=
    nonboundary_has_mismatch
      (outer targetBlock) (outer (targetBlock + 1)) (outer candidateBlock)
      (branch targetBlock) (branch (targetBlock + 1)) (branch candidateBlock)
      encodedOffset adjacentDistinct
  apply mismatch
  have encodedOffsetEq : encodedOffset.val + 1 = targetOffset := by
    dsimp [encodedOffset]
    omega
  calc
    symbolAt (codeword (outer candidateBlock) (branch candidateBlock)) position.val =
        stream (aligned + position.val) := by
      rw [alignedEq]
      exact (realizes.aligned candidateBlock position.val (by omega)).symm
    _ = stream (aligned + period + position.val) :=
      equalFactor position.val (by omega)
    _ = stream (18 * targetBlock + targetOffset + position.val) := by
      congr 1
      omega
    _ = symbolAt
        (codeword (outer targetBlock) (branch targetBlock) ++
          codeword (outer (targetBlock + 1)) (branch (targetBlock + 1)))
        (encodedOffset.val + 1 + position.val) := by
      rw [encodedOffsetEq]
      exact realizes.crossing targetBlock targetOffset position.val
        targetOffsetPositive targetOffsetLt (by omega)

/-- The boundary argument is local: an output prefix of length `limit`
only needs the square-freeness of this bounded outer prefix. The extra
five symbols cover the finite window used for periods at most 34. -/
theorem codeStream_squareFreePrefix
    (outer : ℕ → Symbol) (branch : ℕ → Choice) (limit : ℕ)
    (outerSafe : SquareFreePrefix outer (limit / 18 + 5)) :
    SquareFreePrefix (codeStream outer branch) limit := by
  let realizes := codeStream_realizes outer branch
  apply squareFreePrefix_from_boundary_interface _ outer limit
  · exact prefix_shortSafe_of_realization realizes
      (prefix_five_outer_symbols_are_safe outerSafe)
  · exact prefix_nonalignedSafe_of_realization realizes outerSafe
  · exact wholeBlockDecodes_of_realization realizes
  · exact suffixSevenDecodes_of_realization realizes
  · exact prefixSevenDecodes_of_realization realizes
  · exact outerSafe

/-- A fixed point of the first word of each letter's pair, with the
outer alphabet rotated so each block starts with its own letter. -/
def ternaryOuter : ℕ → Symbol
  | 0 => 0
  | n + 1 =>
      symbolAt (codeword (ternaryOuter ((n + 1) / 18) + 1) 0) ((n + 1) % 18)
termination_by n => n
decreasing_by omega

theorem ternaryOuter_fixed :
    ternaryOuter = codeStream (fun i => ternaryOuter i + 1) (fun _ => 0) := by
  funext n
  cases n with
  | zero =>
    rw [ternaryOuter]
    change (0 : Symbol) = symbolAt (codeword (ternaryOuter 0 + 1) 0) 0
    rw [ternaryOuter]
    decide
  | succ n => rw [ternaryOuter]; rfl

private theorem ternaryOuter_initial :
    ∀ (start period : Fin 6), 0 < period.val → start.val + 2 * period.val ≤ 5 →
      ∃ offset : Fin 6, offset.val < period.val ∧
        ternaryOuter (start.val + offset.val) ≠
          ternaryOuter (start.val + period.val + offset.val) := by
  decide +kernel

private theorem ternaryOuter_prefix (limit : ℕ) : SquareFreePrefix ternaryOuter limit := by
  induction limit using Nat.strong_induction_on with
  | h limit ih =>
    by_cases small : limit ≤ 5
    · intro start period positive fits periodic
      have result := ternaryOuter_initial ⟨start, by omega⟩ ⟨period, by omega⟩
        positive (by change start + 2 * period ≤ 5; omega)
      obtain ⟨offset, offsetLt, distinct⟩ := result
      exact distinct (periodic offset.val offsetLt)
    · have smaller : limit / 18 + 5 < limit := by omega
      have outerSafe : SquareFreePrefix (fun i => ternaryOuter i + 1)
          (limit / 18 + 5) := by
        intro start period positive fits periodic
        apply ih (limit / 18 + 5) smaller start period positive fits
        intro offset offsetLt
        exact add_right_cancel (periodic offset offsetLt)
      rw [ternaryOuter_fixed]
      exact codeStream_squareFreePrefix _ _ _ outerSafe

theorem ternaryOuter_squareFree : OuterSquareFree ternaryOuter := by
  intro start period positive
  exact ternaryOuter_prefix (start + 2 * period) start period positive le_rfl

end TernarySyncAudit
