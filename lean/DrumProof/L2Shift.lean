-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SobolevShift
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Translation
variable {d : ℕ} {μ : Measure (E d)}

def sqGap (q : E d) (u : Lp ℝ 2 μ) : ℝ := ∫ x, (u x - u (x-q))^2 ∂μ

theorem integral_norm_sq (u : Lp ℝ 2 μ) :
    (∫ x, (u x)^2 ∂μ) = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem gap_continuous (hμ : μ = volume) (q : E d) :
    Continuous (sqGap (μ := μ) q) := by
  subst μ
  let τ : Lp ℝ 2 (volume : Measure (E d)) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (E d)) :=
    Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume q)
  have he (v : Lp ℝ 2 (volume : Measure (E d))) : sqGap q v = ‖v - τ v‖^2 := by
    rw [← integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub v (τ v), Lp.coeFn_compMeasurePreserving v
      (measurePreserving_sub_right volume q)] with x hx ht
    change (τ v) x = v (x-q) at ht
    rw [hx,Pi.sub_apply,ht]
  simp_rw [funext he]
  fun_prop

theorem gap_rep (hμ : μ = volume) (q : E d) (u : Lp ℝ 2 μ)
    {g : E d → ℝ} (hg : (u : E d → ℝ) =ᵐ[μ] g) :
    sqGap q u = ∫ x, (g x - g (x-q))^2 := by
  subst μ
  refine integral_congr_ae ?_
  filter_upwards [hg,(measurePreserving_sub_right volume q).quasiMeasurePreserving.ae hg] with x hx ht
  change u (x-q) = g (x-q) at ht
  rw [hx,ht]

theorem gap_int {u : E d → ℝ} (hu : MemLp u 2 (volume : Measure (E d))) (q : E d) :
    Integrable (fun x => (u x - u (x-q))^2) := by
  have hv : MemLp (fun x => u (x-q)) 2 (volume : Measure (E d)) :=
    hu.comp_measurePreserving (measurePreserving_sub_right volume q)
  exact (hu.sub hv).integrable_sq

end Translation
end DrumProof
