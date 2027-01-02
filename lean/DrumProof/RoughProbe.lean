-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Variation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

namespace Rough

private theorem probe_change {d : ℕ} {U : Set (E d)} (hU : IsFiniteVolOpen U)
    (f : Variation.Probe d) (q : E d) :
    |(∫ x in U, f.val (x + q)) - (∫ x in U, f.val x)| ≤ change U q := by
  have hV := Variation.translate_finite hU q
  have bound (S : Set (E d)) (hS : volume S < ⊤) : |∫ x in S, f.val x| ≤ vol S := by
    rw [← Real.norm_eq_abs]
    simpa only [one_mul, Measure.real, vol] using
      norm_setIntegral_le_of_norm_le_const (f := f.val) (C := 1) hS
        (fun x _ => by rw [Real.norm_eq_abs]; exact f.property.2 x)
  rw [← Variation.translate_integral hU.1, Variation.fluctuation_eq hV.1 hU.1 f.property.1,
    ← Variation.shiftGap_eq_change, Variation.shiftGap_eq hU, add_comm]
  exact (abs_sub _ _).trans (add_le_add
    (bound _ ((measure_mono sdiff_subset).trans_lt hV.2.2))
    (bound _ ((measure_mono sdiff_subset).trans_lt hU.2.2)))

/-- A strict lower bound from a probe persists for nearby directions and small positive steps. -/
theorem probe {d : ℕ} {U : Set (E d)} (hU : Drum U) (f : Variation.Probe d) {z : E d} {b : ℝ}
    (hb : b < ∫ x in U, fderiv ℝ f.val x z) :
    ∀ᶠ p : ℝ × E d in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 z, p.1 * b ≤ change U (p.1 • p.2) := by
  have hu := hU.finiteOpen
  have hf := f.property.1
  obtain ⟨C,hC⟩ := (hf.2.fderiv ℝ).exists_bound_of_continuous
    (hf.1.continuous_fderiv one_ne_zero)
  let F (q : E d) := ∫ x in U, f.val (x + q)
  have hi (q : E d) : IntegrableOn (fun x => f.val (x + q)) U := by
    have hc : Continuous (fun x => f.val (x + q)) :=
      hf.1.continuous.comp (continuous_id.add continuous_const)
    exact (hc.integrable_of_hasCompactSupport
      (hf.2.comp_homeomorph (Homeomorph.addRight q))).integrableOn
  have hbound (q r : E d) : F q - F r ≤ C * ‖q - r‖ * vol U := by
    unfold F
    rw [← integral_sub (hi q) (hi r)]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const hu.2.2 (fun x _ => ?_)
    simpa only [add_sub_add_left_eq_sub] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hf.diff y) (fun y _ => hC y)
        (mem_univ (x + r)) (mem_univ (x + q))
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp
    (Variation.integral_probe_deriv hu f z 0)).mono_left (nhdsGT_le_nhdsNE _)
  simp only [zero_smul, add_zero, zero_add, smul_eq_mul, inv_mul_eq_div] at ht
  let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 z
  have hy : Tendsto (fun p : ℝ × E d => p.2) l (𝓝 z) := tendsto_snd
  have he : Tendsto (fun p : ℝ × E d => b + C * ‖z - p.2‖ * vol U) l (𝓝 b) := by
    simpa only [sub_self, norm_zero, mul_zero, zero_mul, add_zero] using
      ((((hy.const_sub z).norm.const_mul C).mul_const (vol U)).const_add b)
  have hp : ∀ᶠ p : ℝ × E d in l, 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [hp, he.eventually_lt (ht.comp tendsto_fst) hb] with p hpos hs
  change b + C * ‖z - p.2‖ * vol U < (F (p.1 • z) - (∫ x in U, f.val x)) / p.1 at hs
  have hm := hbound (p.1 • z) (p.1 • p.2)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hm
  refine le_trans ?_ (abs_le.mp (probe_change hu f (p.1 • p.2))).2
  change p.1 * b ≤ F (p.1 • p.2) - (∫ x in U, f.val x)
  linarith only [(lt_div_iff₀ hpos).mp hs, hm]

end Rough
end DrumProof.Grid.Frequency
