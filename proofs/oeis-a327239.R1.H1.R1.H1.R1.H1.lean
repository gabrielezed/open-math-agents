import OMAReductions.R_oeis_a327239_R1_H1_R1_H1_R1

-- Step oeis-a327239.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a327239.R1.H1.R1.H1.R1
-- Credit: @gabrielezed
-- H1 := ∀ f : ℕ → ℝ, (∀ i, -1 ≤ f i ∧ f i ≤ 1) → ∀ m L : ℕ,     (L:ℝ) * (∑ i ∈ range m, f i) ≤       (∑ i ∈ range m, max (∑ j ∈ range L, f (i+j)) 0) + L*(2*(L:ℝ))

theorem OMA.solution : OMA.R_oeis_a327239_R1_H1_R1_H1_R1.H1 := by
  intro f hf m L
  have hshift : ∀ j : ℕ,
      (∑ i ∈ Finset.range m, f i) ≤ (∑ i ∈ Finset.range m, f (i + j)) + 2 * (j : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : ∑ i ∈ Finset.range (m + 1), f (i + j) =
          (∑ i ∈ Finset.range m, f (i + j)) + f (m + j) :=
        Finset.sum_range_succ (fun i => f (i + j)) m
      have h2 : ∑ i ∈ Finset.range (m + 1), f (i + j) =
          (∑ i ∈ Finset.range m, f (i + (j + 1))) + f j := by
        rw [Finset.sum_range_succ' (fun i => f (i + j)) m]
        simp only [Nat.zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show i + 1 + j = i + (j + 1) by omega]
      have hfj : f j ≤ 1 := (hf j).2
      have hfmj : -1 ≤ f (m + j) := (hf (m + j)).1
      push_cast
      linarith
  have hsum : ∑ _j ∈ Finset.range L, (∑ i ∈ Finset.range m, f i) ≤
      ∑ j ∈ Finset.range L, ((∑ i ∈ Finset.range m, f (i + j)) + 2 * (L : ℝ)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjL : (j : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (Finset.mem_range.mp hj).le
    linarith [hshift j]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm] at hsum
  have hmax : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range L, f (i + j) ≤
      ∑ i ∈ Finset.range m, max (∑ j ∈ Finset.range L, f (i + j)) 0 :=
    Finset.sum_le_sum fun i _ => le_max_left _ _
  linarith

