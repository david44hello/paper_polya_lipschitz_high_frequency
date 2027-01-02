-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.AxialSections
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped InnerProductSpace FourierTransform

set_option autoImplicit false

variable {d : ℕ} {S : Set (E d)} {u : E d → ℝ} {e : E d}

private theorem line_fourier_ae {g : ℝ → ℂ} (hi : Integrable g) (hm : MemLp g 2) :
    ⇑(𝓕 (hm.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 g := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner hi
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hc.locallyIntegrable ?_
  intro φ hφ hs
  let G : SchwartzMap ℝ ℂ :=
    (hs.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ)
  have hG : ∀ x, G x = (φ x : ℂ) := fun _ => rfl
  have h := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (hm.toLp g)) G
  rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at h
  have hflip : ∫ s, 𝓕 (G : ℝ → ℂ) s • g s = ∫ t, G t • 𝓕 g t := by
    have hf := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      Real.continuous_fourierChar continuous_inner G.integrable hi
    rw [flip_innerₗ] at hf
    exact hf
  have he : ∫ t, (𝓕 G : SchwartzMap ℝ ℂ) t • (hm.toLp g) t =
      ∫ t, 𝓕 (G : ℝ → ℂ) t • g t := by
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with t ht
    rw [ht,SchwartzMap.fourier_coe]
  simpa only [hG,Complex.real_smul,smul_eq_mul] using h.symm.trans (he.trans hflip)

/-- Plancherel on the line in the angular frequency normalization of `amplitude`. -/
theorem line_plancherel {g : ℝ → ℂ} (hi : Integrable g) (hm : MemLp g 2) :
    (∫ s : ℝ, ‖(normal 1 : ℂ) * 𝓕 g ((2 * Real.pi)⁻¹ • s)‖^2) = ∫ t, ‖g t‖^2 := by
  have mass_eq {v : ℝ → ℂ} (V : Lp ℂ 2 (volume : Measure ℝ))
      (hv : ⇑V =ᵐ[volume] v) : (∫ t, ‖v t‖^2) = ‖V‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with t ht
    rw [real_inner_self_eq_norm_sq,ht]
  have hs := Measure.integral_comp_inv_smul_of_nonneg volume (fun s => ‖𝓕 g s‖^2)
    (show 0 ≤ 2*π by positivity)
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,normal_sq]
  rw [integral_const_mul,hs,Module.finrank_self,smul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (by positivity),one_mul,mass_eq _ (line_fourier_ae hi hm),
    Lp.norm_fourier_eq,mass_eq _ hm.coeFn_toLp]

/-- The support in the axial variable lies in the projection of the support of u. -/
theorem axial_section_mem (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions S)
    (ξ : E (d-1)) : MemLp (fun t => amplitude (sectionFn f u t) ξ) 2 := by
  apply (axial_slice_regular f he hu ξ).1.memLp_of_hasCompactSupport
  have hc : Continuous (fun x : E d => ⟪x,e⟫_ℝ) := continuous_id.inner continuous_const
  refine HasCompactSupport.intro (hu.2.1.isCompact.image hc) fun t ht => ?_
  have hz (y : E (d-1)) : u (f.point (t,y)) = 0 := by
    by_contra hn
    apply ht
    refine ⟨f.point (t,y),subset_closure (show f.point (t,y) ∈ Function.support u from hn),?_⟩
    simp [Frame.point,inner_add_left,real_inner_smul_left,f.orthogonal,he]
  simp [amplitude,Real.fourier_eq',toC,hz]

end DrumProof.Grid.Frequency
