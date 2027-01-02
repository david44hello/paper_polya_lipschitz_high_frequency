-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

@[expose] public noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace DrumProof.PersistNegative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eventually_abs_inner_sub_le
    (T : ℝ → (E →L[ℝ] E)) (t : ℝ) (ht : ContinuousAt T t)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ s in 𝓝 t, ∀ x : E,
      |⟪T s x, x⟫_ℝ - ⟪T t x, x⟫_ℝ| ≤ c * ‖x‖ ^ 2 := by
  have hnear : ∀ᶠ s in 𝓝 t, dist (T s) (T t) < c :=
    Metric.tendsto_nhds.mp ht c hc
  filter_upwards [hnear] with s hs
  rw [dist_eq_norm] at hs
  intro x
  have hop : ‖(T s - T t) x‖ ≤ c * ‖x‖ :=
    ((T s - T t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hs.le (norm_nonneg x))
  calc
    |⟪T s x, x⟫_ℝ - ⟪T t x, x⟫_ℝ|
        = |⟪(T s - T t) x, x⟫_ℝ| := by
            rw [← inner_sub_left]
            rfl
    _ ≤ ‖(T s - T t) x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (c * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hop (norm_nonneg x)
    _ = c * ‖x‖ ^ 2 := by rw [mul_assoc, sq]

theorem eventually_neg_on_finiteDimensional
    (T : ℝ → (E →L[ℝ] E)) (t : ℝ) (ht : ContinuousAt T t)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hv : ∀ x ∈ V, x ≠ 0 → ⟪T t x, x⟫_ℝ < 0) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ V, x ≠ 0 → ⟪T s x, x⟫_ℝ < 0 := by
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  let q : V → ℝ := fun v => ⟪T t (v : E), (v : E)⟫_ℝ
  have hval : Continuous (fun v : V => (v : E)) :=
    continuous_subtypeVal
  have hq : Continuous q := by
    unfold q
    exact ((T t).continuous.comp hval).inner hval
  have hcompact : IsCompact (Metric.sphere (0 : V) 1) :=
    isCompact_sphere _ _
  have hbound :
      ∃ b : ℝ, b < 0 ∧ ∀ v ∈ Metric.sphere (0 : V) 1, q v ≤ b := by
    by_cases hne : (Metric.sphere (0 : V) 1).Nonempty
    · obtain ⟨v, hvs, hmax⟩ :=
        hcompact.exists_isMaxOn hne hq.continuousOn
      have hvone : ‖(v : E)‖ = 1 := by
        rw [Metric.mem_sphere, dist_zero_right] at hvs
        exact hvs
      have hvne : (v : E) ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hvone
        exact zero_ne_one hvone
      refine ⟨q v, hv (v : E) v.property hvne, ?_⟩
      intro w hw
      exact hmax hw
    · refine ⟨-1, by norm_num, ?_⟩
      intro v hvs
      exact (hne ⟨v, hvs⟩).elim
  obtain ⟨b, hb, hbound⟩ := hbound
  have hc : 0 < -b / 2 := half_pos (neg_pos.mpr hb)
  filter_upwards [eventually_abs_inner_sub_le T t ht (-b / 2) hc] with s hs
  intro x hx hxne
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  let u : V := ⟨‖x‖⁻¹ • x, V.smul_mem _ hx⟩
  have hu : ‖(u : E)‖ = 1 := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
      inv_mul_cancel₀ hxpos.ne']
  have hus : u ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hu
  have htu : ⟪T t (u : E), (u : E)⟫_ℝ ≤ b := hbound u hus
  have hdiff := (abs_le.mp (hs (u : E))).2
  rw [hu, one_pow, mul_one] at hdiff
  have hneg : ⟪T s (u : E), (u : E)⟫_ℝ < 0 := by
    linarith only [hdiff, htu, hb]
  change ⟪T s (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫_ℝ < 0 at hneg
  rw [map_smul, real_inner_smul_left, inner_smul_right] at hneg
  have hi : 0 ≤ ‖x‖⁻¹ := (inv_pos.mpr hxpos).le
  exact lt_of_not_ge fun h => hneg.not_ge (mul_nonneg hi (mul_nonneg hi h))

theorem eventually_nonneg_on_of_lower_bound
    (T : ℝ → (E →L[ℝ] E)) (t : ℝ) (ht : ContinuousAt T t)
    (W : Submodule ℝ E) (c : ℝ) (hc : 0 < c)
    (hw : ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ ⟪T t x, x⟫_ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ W, 0 ≤ ⟪T s x, x⟫_ℝ := by
  filter_upwards [eventually_abs_inner_sub_le T t ht c hc] with s hs
  intro x hx
  have hdiff := (abs_le.mp (hs x)).1
  linarith only [hdiff, hw x hx]

end DrumProof.PersistNegative
