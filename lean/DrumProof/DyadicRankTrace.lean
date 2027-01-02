-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LogTraceTail
public import DrumProof.RelativeTrace
public import DrumProof.RankDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A symmetric approximation to R with a rank budget measured from A. -/
def Accuracy (A R B : H →ₗ[ℝ] H) (n : ℕ) (p t : ℝ) : Prop :=
  B.IsSymmetric ∧ FiniteDimensional ℝ (LinearMap.range (A - B)) ∧
    (finrank ℝ (LinearMap.range (A - B)) : ℝ) ≤ p * logCost n t ∧
    ∀ x, ‖B x - R x‖ ≤ t^8 * ‖x‖

private theorem accuracy_trace_step [CompleteSpace H]
    {A R B D : H →ₗ[ℝ] H} {n : ℕ} {p t s : ℝ}
    (hB : Accuracy A R B n p t) (hD : Accuracy A R D n p s)
    (hs : 0 ≤ s) (hst : s ≤ t)
    {ι : Type} [Fintype ι] {e : ι → H} (he : Orthonormal ℝ e) :
    |∑ i, ⟪(D - B) (e i),e i⟫_ℝ| ≤
      2 * p * t^8 * (logCost n t + logCost n s) := by
  have hrev : LinearMap.range (D - A) = LinearMap.range (A - D) := by
    rw [← neg_sub, LinearMap.range_neg]
  have hDA : FiniteDimensional ℝ (LinearMap.range (D - A)) := hrev.symm ▸ hD.2.1
  have hAB : FiniteDimensional ℝ (LinearMap.range (A - B)) := hB.2.1
  obtain ⟨hfin,hr⟩ := rank_step D A B
  rw [hrev] at hr
  have hrank : (finrank ℝ (LinearMap.range (D - B)) : ℝ) ≤
      p * logCost n s + p * logCost n t := by
    refine le_trans ?_ (add_le_add hD.2.2.1 hB.2.2.1)
    exact_mod_cast hr
  have hnorm (x : H) : ‖(D - B) x‖ ≤ 2 * t^8 * ‖x‖ := by
    rw [LinearMap.sub_apply, ← sub_sub_sub_cancel_right (D x) (B x) (R x)]
    refine (norm_sub_le _ _).trans ?_
    have hd := (hD.2.2.2 x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 8) (norm_nonneg x))
    exact (add_le_add hd (hB.2.2.2 x)).trans_eq (by ring)
  refine (rank_trace_finite (D - B) (hD.1.sub hB.1) hnorm he).trans ?_
  exact (mul_le_mul_of_nonneg_left hrank (by positivity : 0 ≤ 2 * t^8)).trans_eq (by ring)

end

/-- Approximation at every smaller scale gives a uniform finite trace bound
at the original scale, with a constant depending only on n. -/
theorem accurate_trace (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {p t : ℝ}, 0 ≤ p → 0 < t → t ≤ 1 → ∀ A R : H →ₗ[ℝ] H,
      (∀ s : ℝ, 0 < s → s ≤ t → ∃ B, Accuracy A R B n p s) →
      ∃ B, Accuracy A R B n p t ∧ ∀ {ι : Type} [Fintype ι] {e : ι → H},
        Orthonormal ℝ e →
        |∑ i, ⟪(B - R) (e i),e i⟫_ℝ| ≤ C * p * t^8 * logCost n t := by
  obtain ⟨C,hC,htail⟩ := log_trace_tail n
  refine ⟨C * 2, by positivity, ?_⟩
  intro H _ _ _ p t hp ht ht₁ A R h
  have hex (j : ℕ) : ∃ B, Accuracy A R B n p (t / 2^j) :=
    h _ (by positivity) (div_le_self ht.le (one_le_pow₀ one_le_two))
  choose B hB using hex
  refine ⟨B 0, by simpa only [pow_zero, div_one] using hB 0, ?_⟩
  intro ι _ e he
  let f (j : ℕ) := ∑ i, ⟪B j (e i),e i⟫_ℝ
  have hscale : Tendsto (fun j : ℕ => t / 2^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hlim (x : H) : Tendsto (fun j => B j x) atTop (𝓝 (R x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => (hB j).2.2.2 x) ?_
    simpa using (hscale.pow 8).mul_const ‖x‖
  have hf : Tendsto f atTop (𝓝 (∑ i, ⟪R (e i),e i⟫_ℝ)) :=
    tendsto_finsetSum _ fun i _ => (hlim (e i)).inner tendsto_const_nhds
  simp only [LinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib]
  rw [mul_assoc C 2 p]
  refine htail ht ht₁ f (by positivity) hf ?_
  intro j
  have hstep : t / 2^(j+1) ≤ t / 2^j := by
    rw [pow_succ, div_mul_eq_div_div]
    exact div_le_self (by positivity) one_le_two
  simpa only [f, LinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib] using
    accuracy_trace_step (hB j) (hB (j+1)) (by positivity) hstep he

end DrumProof.Barrier
