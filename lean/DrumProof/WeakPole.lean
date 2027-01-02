-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PoleVector
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped InnerProductSpace ENNReal
open Filter

variable {m : ℕ} {K : Set (E m)} {δ : ℝ} {z : ℂ} {hK : MeasurableSet K}
    {x y : FourierSpace m}

def exteriorTest (K : Set (E m)) (v w : FourierSpace m) :=
  ∀ (u : E m → ℝ) (hu : u ∈ testFunctions Kᶜ),
    ⟪fourierEmbedding m (testLp (packet_test hu)),v⟫_ℝ =
    ⟪fourierEmbedding m (testLp hu),w⟫_ℝ

def Helmholtz (K : Set (E m)) (z : ℂ) (x y : FourierSpace m) : Prop :=
  Reality x ∧ Reality y ∧
  exteriorTest K x ((1-z.re) • x + z.im • y) ∧
  exteriorTest K y ((1-z.re) • y + (-z.im) • x)

/-- Moving the Laplacian onto the test function leaves the input term
supported on K. No differentiability of the input is required. -/
theorem weak_transfer (v : sectionSpace hK) (a b c : ℝ)
    (h : ∀ᵐ ξ, (1-kin ξ) • (x ξ + c • (sectionMetric hK).J v ξ) =
      a • x ξ + b • y ξ) : exteriorTest K x (a • x+b • y) := by
  intro u hu
  let U := fourierEmbedding m (testLp hu)
  let V := fourierEmbedding m (testLp (packet_test hu))
  have ho : ⟪V,(sectionMetric hK).J v⟫_ℝ = 0 :=
    ((fourierEmbedding m).inner_map_map (testLp (packet_test hu)) v.val).trans
      (Mask.disjoint_inner (testLp_support (packet_test hu)) (section_support hK v)
        disjoint_compl_left)
  have he : ⟪V,x + c • (sectionMetric hK).J v⟫_ℝ = ⟪U,a • x+b • y⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h,testLp_spectral hu,testLp_spectral (packet_test hu),
      Lp.coeFn_add x (c • (sectionMetric hK).J v),Lp.coeFn_smul c ((sectionMetric hK).J v),
      Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y]
      with ξ hξ hu' hv' hx hc ha ha' hb
    unfold U V
    rw [hx,Pi.add_apply,hc,Pi.smul_apply,ha,Pi.add_apply,ha',hb,Pi.smul_apply,Pi.smul_apply,
      ← hξ,hu',hv',packet_fourier hu,real_inner_smul_left,real_inner_smul_right]
  rw [inner_add_right,real_inner_smul_right,ho,mul_zero,add_zero] at he
  exact he

theorem pole_equation (c : ℂ) (r : ℝ) (hr : (r:ℂ) ≠ z) :
    let w := c * pole z r
    (1-r)*(w.re+c.re) = (1-z.re)*w.re + z.im*w.im ∧
    (1-r)*(w.im+c.im) = (1-z.re)*w.im + -z.im*w.re := by
  intro w
  have he : (1-(r:ℂ))*(w+c) = (1-z)*w := by
    have hh := sub_ne_zero.mpr hr
    unfold w pole
    field_simp
    ring
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  simp [Complex.mul_re,Complex.mul_im] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem weak_pole (hz : GoodPole δ z) (c : ℂ) (v : sectionSpace hK)
    (hx : ⇑x =ᵐ[volume] polePart c z Complex.reCLM ((sectionMetric hK).J v))
    (hy : ⇑y =ᵐ[volume] polePart c z Complex.imCLM ((sectionMetric hK).J v))
    (hr : Reality x) (hi : Reality y) : Helmholtz K z x y := by
  have he (ξ : E m) := pole_equation c (kin ξ) (z := z)
    (sub_ne_zero.mp (norm_pos_iff.mp (hz.1.trans_le (hz.2.2.2 _ (sq_nonneg _)))))
  refine ⟨hr,hi,weak_transfer v _ _ c.re ?_,weak_transfer v _ _ c.im ?_⟩
  · filter_upwards [hx,hy] with ξ h₁ h₂
    simp only [h₁,h₂,polePart,Complex.reCLM_apply,Complex.imCLM_apply,
      ← add_smul,smul_smul,(he ξ).1]
  filter_upwards [hx,hy] with ξ h₁ h₂
  simp only [h₁,h₂,polePart,Complex.reCLM_apply,Complex.imCLM_apply,
    ← add_smul,smul_smul,(he ξ).2]

end DrumProof.Grid.Frequency
