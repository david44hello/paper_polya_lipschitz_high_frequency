-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped InnerProductSpace FourierTransform ComplexConjugate ENNReal

set_option autoImplicit false

/-- Conjugate symmetry in frequency space gives a real physical representative. -/
theorem reality_rep {m : ℕ} {x : FourierSpace m} (h : Reality x) :
    ∃ v : RealSpace m, fourierEmbedding m v = x := by
  let y : FourierSpace m := 𝓕⁻ x
  have hy : 𝓕 y = x := FourierTransform.fourier_fourierInv_eq x
  -- Reflection makes the pairing of two conjugate-symmetric functions real.
  have hr (w : FourierSpace m) (hw : Reality w) : (⟪w,x⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [L2.inner_def, ← integral_conj]
    refine Eq.trans ?_ (integral_neg_eq_self (fun ξ => ⟪w ξ,x ξ⟫_ℂ) volume)
    apply integral_congr_ae
    filter_upwards [hw,h] with ξ hwξ hxξ
    simp [hwξ,hxξ]
  -- Test the imaginary part of the inverse transform against real Schwartz functions.
  have hi : Complex.imCLM.compLp y = 0 := by
    apply ext_inner_left ℝ
    intro v
    rw [inner_zero_right]
    apply DenseRange.induction_on
      (p := fun u : RealSpace m => ⟪u,Complex.imCLM.compLp y⟫_ℝ = 0)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) v
    · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
    intro f
    let u : RealSpace m := f.toLp 2
    have hu : Integrable u := f.integrable.congr (f.coeFn_toLp two_ne_zero volume).symm
    have hp := hr _ (real_transform u hu)
    change (⟪𝓕 (Complex.ofRealCLM.compLp u),x⟫_ℂ).im = 0 at hp
    rw [← hy,Lp.inner_fourier_eq] at hp
    change ⟪u,Complex.imCLM.compLp y⟫_ℝ = 0
    refine Eq.trans ?_ hp
    rw [L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ (Complex.imCLM.integral_comp_comm
      (L2.integrable_inner (𝕜 := ℂ) (Complex.ofRealCLM.compLp u) y))
    apply integral_congr_ae
    filter_upwards [Complex.imCLM.coeFn_compLp y,Complex.ofRealCLM.coeFn_compLp u] with t ht hu'
    simp [ht,hu',Complex.mul_im]
  refine ⟨Complex.reCLM.compLp y,?_⟩
  change 𝓕 (Complex.ofRealCLM.compLp (Complex.reCLM.compLp y)) = x
  rw [← hy]
  congr 1
  apply Lp.ext
  have hz := Complex.imCLM.coeFn_compLp y
  rw [hi] at hz
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp y),
    Complex.reCLM.coeFn_compLp y,hz,Lp.coeFn_zero ℝ 2 (volume : Measure (E m))] with t ht hr' hi' h0
  rw [ht,hr']
  exact Complex.ext rfl (h0.symm.trans hi')

end DrumProof.Grid.Frequency
