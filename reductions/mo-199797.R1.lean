import OMAStatements.S_mo_199797

namespace OMA.R_mo_199797_R1
open OMA.S_mo_199797

/-- A polynomial-time fixed-count and rounding machine, with confidence
certified by a set of tapes. No condition on the growth rate appears here. -/
def H1 : Prop := by
  classical
  exact ∃ (run : List Bool → List Bool) (randomBits : Polynomial ℕ),
    bitPolynomialTime run ∧
    ∀ (A : InputNFA) (k s : ℕ), 0 < A.alphabetSize → 2 ≤ k → 1 ≤ s →
      let u := fun p : Fin A.stateCount =>
        (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
        (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
      let B : InputNFA :=
        { stateCount := A.stateCount
          alphabetSize := A.alphabetSize
          initial := fun p => decide (u p)
          final := fun p => decide (u p)
          transition := fun p a q => decide (A.transition p a q = true ∧
            ∃ w, Nonempty (A.toNFA.Path q p w)) }
      let m := 2*k*(1+2*A.stateCount+A.alphabetSize*(A.stateCount-1))
      let r := randomBits.eval (encodeInstance A k s).length
      ∃ (G : Finset (Fin r → Bool)) (e : (Fin r → Bool) → ℝ),
        (2^s-1)*2^r ≤ 2^s*G.card ∧ ∀ t ∈ G,
        let z := decodeOutput (run (encodeInstance A k s ++ List.ofFn t))
        if wordCount B 1 = 0 then z = 0 else
          (3/4 : ℝ)*wordCount B m ≤ e t ∧ e t ≤ (5/4 : ℝ)*wordCount B m ∧
          |z-(e t)^(1/(m : ℝ))| ≤ 1/(2*(k : ℝ))

/-- Pure mathematical error transfer from the finite-count estimate. -/
def H2 : Prop := by
  classical
  exact ∀ (A : InputNFA) (k : ℕ), 2 ≤ k →
    let u := fun p : Fin A.stateCount =>
      (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
      (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
    let B : InputNFA :=
      { stateCount := A.stateCount
        alphabetSize := A.alphabetSize
        initial := fun p => decide (u p)
        final := fun p => decide (u p)
        transition := fun p a q => decide (A.transition p a q = true ∧
          ∃ w, Nonempty (A.toNFA.Path q p w)) }
    let m := 2*k*(1+2*A.stateCount+A.alphabetSize*(A.stateCount-1))
    ∀ e z : ℝ,
      (if wordCount B 1 = 0 then z = 0 else
        (3/4 : ℝ)*wordCount B m ≤ e ∧ e ≤ (5/4 : ℝ)*wordCount B m ∧
        |z-e^(1/(m : ℝ))| ≤ 1/(2*(k : ℝ))) →
      |z-growthRate A| ≤ growthRate A/(k : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_199797.main := by
  classical
  intro h1 h2
  obtain ⟨run,randomBits,htime,hcount⟩ := h1
  refine ⟨run,randomBits,htime,?_⟩
  intro A k s ha hk hs
  obtain ⟨G,e,hG,hgood⟩ := hcount A k s ha hk hs
  apply hG.trans
  apply Nat.mul_le_mul_left
  unfold successfulTapes
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 A k hk (e t) _ (hgood t ht)⟩

end OMA.R_mo_199797_R1
