-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialBands
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {e : E d} {S : Set (E d)} {u : E d → ℝ} {J : ℝ}

private theorem portion_setIntegral {A : Set (E d)} (ha : MeasurableSet A)
    (v : E d → ℝ) (x : E d) :
    portion A v x =
      (∫ ξ in A, (normal d : ℂ) * Complex.exp (↑⟪ξ,x⟫_ℝ * Complex.I) * amplitude v ξ).re := by
  unfold portion inverse evaluate
  rw [← integral_indicator ha]
  apply congrArg Complex.re
  congr 1
  funext ξ
  by_cases hξ : ξ ∈ A <;> simp [hξ]

/-- A frequency cylinder acts on each physical slice by its transverse portion. -/
theorem cylinder_slice (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) (t : ℝ)
    (h : ∀ᵐ ξ : E (d-1), (∫ s : ℝ, (normal 1 : ℂ) * Complex.exp (↑(s*t) * Complex.I) *
      axialWave f u (ξ,s)) = amplitude (fun y => u (f.point (t,y))) ξ)
    {A : Set (E d)} {B : Set (E (d-1))} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (heq : ∀ᵐ ξ : E (d-1), ∀ s : ℝ, orient f (ξ,s) ∈ A ↔ ξ ∈ B) (y : E (d-1)) :
    portion A u (f.point (t,y)) = portion B (fun w => u (f.point (t,w))) y := by
  have hn : normal d = normal (d-1) * normal 1 := by
    apply (sq_eq_sq₀ (by unfold normal; positivity) (by unfold normal; positivity)).mp
    rw [mul_pow,normal_sq,normal_sq,normal_sq,← mul_inv,← pow_add,Nat.sub_add_cancel hd]
  let F := fun z : E d =>
    (normal d : ℂ) * Complex.exp (↑⟪z,f.point (t,y)⟫_ℝ * Complex.I) * amplitude u z
  have hi : Integrable F := by
    refine (amplitude_integrable hu).bdd_mul (c := ‖(normal d : ℂ)‖) (by fun_prop) ?_
    exact Eventually.of_forall fun z => by
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hm := orient_measure f he
  have hp : orient f ⁻¹' A =ᵐ[volume.prod volume] B ×ˢ (univ : Set ℝ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae heq] with z hz
    exact (hz z.2).trans (and_iff_left (mem_univ z.2)).symm
  rw [portion_setIntegral ha,portion_setIntegral hb]
  apply congrArg Complex.re
  change (∫ z in A, F z) = _
  rw [← hm.map_eq, setIntegral_map ha (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
    hm.measurable.aemeasurable, setIntegral_congr_set hp,
    setIntegral_prod (fun z => F (orient f z)) (hm.integrable_comp_of_integrable hi).integrableOn]
  apply setIntegral_congr_ae hb
  filter_upwards [h] with ξ hξ
  intro _
  rw [setIntegral_univ,← hξ,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  have hθ : ⟪orient f (ξ,s),f.point (t,y)⟫_ℝ = s*t + ⟪ξ,y⟫_ℝ :=
    axial_phase f he t y (ξ,s)
  unfold F axialWave
  rw [hθ,Complex.ofReal_add,add_mul,Complex.exp_add,hn,Complex.ofReal_mul]
  ring

end DrumProof.Grid.Frequency
