-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeakPole
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate

variable {m : ℕ} {δ : ℝ} {z : ℂ} {F : ℂ →L[ℝ] ℝ}

def fractionPart (c z : ℂ) (F : ℂ →L[ℝ] ℝ) (x : FourierSpace m) (ξ : E m) :=
  F (c / ((kin ξ : ℂ)-z)) • x ξ

theorem fraction_map (h : GoodPole δ z) (c : ℂ) (hF : ∀ w, |F w| ≤ ‖w‖) :
    ∃ P : FourierSpace m →ₗ[ℝ] FourierSpace m, ∀ x,
      (⇑(P x) =ᵐ[volume] fractionPart c z F x) ∧
      ‖P x‖ ≤ ‖c‖/δ * ‖x‖ ∧ (Reality x → Reality (P x)) := by
  have hm : Measurable (fun ξ : E m => F (c / ((kin ξ : ℂ)-z))) := by
    unfold kin
    fun_prop
  have hb (x : FourierSpace m) (ξ : E m) : ‖fractionPart c z F x ξ‖ ≤ ‖c‖/δ * ‖x ξ‖ := by
    rw [fractionPart,norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((hF _).trans ?_) (norm_nonneg _)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) h.1 (h.2.2.2 _ (sq_nonneg _))
  have hi (x : FourierSpace m) : MemLp (fractionPart c z F x) 2 :=
    (Lp.memLp x).of_le_mul (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable x))
      (Eventually.of_forall (hb x))
  let P : FourierSpace m →ₗ[ℝ] FourierSpace m :=
    { toFun := fun x => (hi x).toLp _
      map_add' := by
        intro x y
        apply Lp.ext
        grw [MemLp.coeFn_toLp,Lp.coeFn_add,MemLp.coeFn_toLp,MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_add x y] with ξ he
        rw [fractionPart,he,Pi.add_apply,Pi.add_apply,smul_add]
        rfl
      map_smul' := by
        intro a x
        apply Lp.ext
        grw [MemLp.coeFn_toLp,Lp.coeFn_smul,MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_smul a x] with ξ he
        rw [fractionPart,he,Pi.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_comm]
        rfl }
  refine ⟨P,fun x => ?_⟩
  have he : ⇑(P x) =ᵐ[volume] fractionPart c z F x := (hi x).coeFn_toLp
  refine ⟨he,?_,?_⟩
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he] with ξ hξ
    rw [hξ]
    exact hb x ξ
  intro hx
  have ht : ∀ᵐ ξ, P x (-ξ) = fractionPart c z F x (-ξ) :=
    (Measure.measurePreserving_neg (volume : Measure (E m))).quasiMeasurePreserving.ae he
  filter_upwards [ht,he,hx] with ξ h₁ h₂ h₃
  rw [h₁,h₂,fractionPart,fractionPart,h₃,show kin (-ξ) = kin ξ by simp [kin]]
  simp [Complex.real_smul]

private theorem fraction_equation (c : ℂ) (r : ℝ) (hr : (r:ℂ) ≠ z) :
    let w := c / ((r:ℂ)-z)
    (1-r)*w.re = (1-z.re)*w.re + z.im*w.im - c.re ∧
    (1-r)*w.im = (1-z.re)*w.im + (-z.im)*w.re - c.im := by
  intro w
  have he : ((r:ℂ)-z)*w = c := mul_div_cancel₀ c (sub_ne_zero.mpr hr)
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im] at h₁ h₂
  constructor
  · linear_combination -h₁
  · linear_combination -h₂

variable {S : Set (E m)} {u : E m → ℝ} {X Y : FourierSpace m}

private theorem fraction_transfer {x : FourierSpace m} {a b d : ℝ}
    (hu : u ∈ testFunctions S)
    (h : ∀ᵐ ξ, (1-kin ξ) • X ξ = a • X ξ + b • Y ξ - d • x ξ) :
    ⟪fourierEmbedding m (testLp (packet_test hu)),X⟫_ℝ =
    ⟪fourierEmbedding m (testLp hu),a • X + b • Y - d • x⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,testLp_spectral hu,testLp_spectral (packet_test hu),
    Lp.coeFn_sub (a • X + b • Y) (d • x),Lp.coeFn_add (a • X) (b • Y),
    Lp.coeFn_smul a X,Lp.coeFn_smul b Y,Lp.coeFn_smul d x] with ξ hξ hu' hv' hs ht ha hb hd
  rw [hs,Pi.sub_apply,ht,Pi.add_apply,ha,hb,hd,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    ← hξ,hu',hv',packet_fourier hu,real_inner_smul_left,real_inner_smul_right]

/-- The two components of a free fraction satisfy the coupled weak equations
with the original input as source on every test region. -/
theorem free_fraction_eq (hz : GoodPole δ z) (c : ℂ) (x : FourierSpace m)
    (hx : ⇑X =ᵐ[volume] fractionPart c z Complex.reCLM x)
    (hy : ⇑Y =ᵐ[volume] fractionPart c z Complex.imCLM x) (hu : u ∈ testFunctions S) :
    ⟪fourierEmbedding m (testLp (packet_test hu)),X⟫_ℝ =
      ⟪fourierEmbedding m (testLp hu),(1-z.re) • X + z.im • Y - c.re • x⟫_ℝ ∧
    ⟪fourierEmbedding m (testLp (packet_test hu)),Y⟫_ℝ =
      ⟪fourierEmbedding m (testLp hu),(1-z.re) • Y + (-z.im) • X - c.im • x⟫_ℝ := by
  have he (ξ : E m) := fraction_equation c (kin ξ) (z := z)
    (sub_ne_zero.mp (norm_pos_iff.mp (hz.1.trans_le (hz.2.2.2 _ (sq_nonneg _)))))
  refine ⟨fraction_transfer hu ?_,fraction_transfer hu ?_⟩
  · filter_upwards [hx,hy] with ξ h₁ h₂
    simp only [h₁,h₂,fractionPart,Complex.reCLM_apply,Complex.imCLM_apply,
      smul_smul,← add_smul,← sub_smul,(he ξ).1]
  filter_upwards [hx,hy] with ξ h₁ h₂
  simp only [h₁,h₂,fractionPart,Complex.reCLM_apply,Complex.imCLM_apply,
    smul_smul,← add_smul,← sub_smul,(he ξ).2]

end DrumProof.Grid.Frequency
