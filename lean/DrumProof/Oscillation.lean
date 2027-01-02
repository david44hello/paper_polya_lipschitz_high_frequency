-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionForm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter
open scoped InnerProductSpace ENNReal FourierTransform

variable {q r : ℝ} {m : ℕ}

/-- Both multiplier inequalities with constant one. Multiplication by the
square root of the weight avoids division even on the unit sphere. -/
theorem oscillation (hr : 0 ≤ r) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let x := |f r - q| * |1-r|
    let y := |r - (1-q^2)|
    x ≤ y ∧ x ≤ y * √(weight r) := by
  dsimp only
  rcases le_total r 1 with h|h
  · have he : f r ^ 2 = 1-r := by
      rw [f,max_eq_left (by linarith : 0 ≤ 1-r),sq_sqrt (by linarith)]
    have hp : 0 ≤ f r := sqrt_nonneg _
    have hb : f r ≤ 1 := by nlinarith
    have hw : weight r = f r := by
      rw [weight,high,max_eq_right (by linarith),add_zero]
    have hm : f r ≤ √(f r) := by nlinarith [sqrt_nonneg (f r),sq_sqrt hp]
    have hy : |r-(1-q^2)| = |f r - q| * (f r + q) := by
      rw [show r-(1-q^2) = -((f r - q)*(f r+q)) by linarith only [he],
        abs_neg,abs_mul,abs_of_nonneg (add_nonneg hp hq)]
    rw [hy,hw,abs_of_nonneg (sub_nonneg.mpr h),← he,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _),
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hq (sqrt_nonneg (f r))])
        (abs_nonneg _)⟩
  have he : f r = 0 := by rw [f,max_eq_right (by linarith),sqrt_zero]
  have hw : weight r = r-1 := by rw [weight,he,high,max_eq_left (by linarith),zero_add]
  have hp : 0 ≤ r-1 := by linarith
  rw [he,hw,zero_sub,abs_neg,abs_of_nonneg hq,abs_of_nonpos (by linarith : 1-r ≤ 0),
    neg_sub,abs_of_nonneg (show 0 ≤ r-(1-q^2) by nlinarith)]
  have h₀ := sq_sqrt hp
  have h₁ : q * √(r-1) ≤ r-(1-q^2) := by
    nlinarith only [sq_nonneg (q-√(r-1)),sq_nonneg q,h₀,hp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hq' hp,sq_nonneg q]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (r-1))
  rw [mul_assoc,← sq,h₀] at h₂
  exact h₂

theorem norm_integral (v : FourierSpace m) :
    (∫ ξ, ‖v ξ‖^2) = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem weight_integral {S : Set (E m)} {hS : MeasurableSet S} (v : sectionSpace hS)
    (hi : Integrable v.val) :
    (∫ ξ, weight (kin ξ) * ‖fourierEmbedding m v.val ξ‖^2) = multiplier weight v.val := by
  let F := fun ξ : E m => weight (kin ξ) * ‖𝓕 (toC v.val) ξ‖^2
  have he : (fun ξ => weight (‖ξ‖^2) * ‖amplitude v.val ξ‖^2) =
      fun ξ => ((2*π)^m)⁻¹ * F ((2*π)⁻¹ • ξ) := by
    funext ξ
    unfold F
    rw [amplitude_norm,kin,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← mul_assoc (2*π),mul_inv_cancel₀ (by positivity),one_mul,mul_left_comm]
  unfold multiplier
  rw [he,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume F (by positivity),
    smul_eq_mul,← mul_assoc,finrank_euclideanSpace_fin,inv_mul_cancel₀ (by positivity),one_mul]
  apply integral_congr_ae
  filter_upwards [embedding_ae _ hi] with ξ h
  rw [h]

variable {S : Set (E m)} {hS : MeasurableSet S}

def weightedSize (v : FourierSpace m) (ξ : E m) := √(weight (kin ξ)) * ‖v ξ‖

theorem size_sq (v : FourierSpace m) (ξ : E m) :
    weightedSize v ξ ^ 2 = weight (kin ξ) * ‖v ξ‖^2 := by
  rw [weightedSize,mul_pow,sq_sqrt (weight_nonneg _)]

theorem size_mem {v : sectionSpace hS} (hv : v ∈ core hS) :
    MemLp (weightedSize (fourierEmbedding m v.val)) 2 := by
  obtain ⟨u,hu,he⟩ := hv
  have hi : Integrable v.val :=
    (hu.1.continuous.integrable_of_hasCompactSupport hu.2.1).congr he
  let w := fourierEmbedding m v.val
  have hm : Measurable (fun ξ : E m => √(weight (kin ξ))) := by unfold weight high f kin; fun_prop
  have hs : AEStronglyMeasurable (weightedSize w) volume :=
    hm.aestronglyMeasurable.mul (Lp.memLp w).norm.aestronglyMeasurable
  have hk : Integrable (fun ξ => kin ξ * ‖w ξ‖^2) := by
    apply (energy_eq_fourier hu).1.congr
    filter_upwards [embedding_ae _ hi] with ξ h
    have he' : w ξ = 𝓕 (toC u) ξ := h.trans (Real.fourier_congr_ae
      (show toC v.val =ᵐ[volume] toC u from he.symm.fun_comp Complex.ofReal) ξ)
    rw [he']
  apply (memLp_two_iff_integrable_sq hs).mpr
  apply ((Lp.memLp w).norm.integrable_sq.add hk).mono_nonneg
  · exact hs.pow 2
  · exact Eventually.of_forall fun _ => sq_nonneg _
  refine Eventually.of_forall fun ξ => ?_
  change weightedSize w ξ ^ 2 ≤ ‖w ξ‖^2 + kin ξ * ‖w ξ‖^2
  rw [size_sq,← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hn : 0 ≤ kin ξ := sq_nonneg _
  apply add_le_add
  · unfold f
    simp [hn]
  exact max_le (by linarith) hn

theorem weighted_pair (d e v : FourierSpace m) (hv : MemLp (weightedSize v) 2)
    (he : ∀ᵐ ξ, ‖d ξ‖ ≤ ‖e ξ‖ * √(weight (kin ξ))) :
    |⟪d,v⟫_ℝ| ≤ ‖e‖ * √(∫ ξ, weight (kin ξ) * ‖v ξ‖^2) := by
  have hh := DrumProof.Barrier.cross_bound (Lp.memLp e).norm hv
  have hp (ξ : E m) : 0 ≤ weightedSize v ξ := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)
  simp only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (hp _),size_sq,
    norm_integral,sqrt_sq (norm_nonneg _)] at hh
  have hi : Integrable (fun ξ => ‖e ξ‖ * weightedSize v ξ) :=
    (Lp.memLp e).norm.integrable_mul hv
  rw [L2.inner_def]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ hh
  apply integral_mono_ae _ hi
  · filter_upwards [he] with ξ h
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
  exact (L2.integrable_inner (𝕜 := ℝ) d v).abs

def defect (q : ℝ) (u : FourierSpace m) := root m (root m u) - q • u

theorem defect_ae (q : ℝ) (u : FourierSpace m) :
    ∀ᵐ ξ, defect q u ξ = (f (kin ξ) - q) • u ξ := by
  unfold defect
  filter_upwards [root_ae u,root_ae (root m u),Lp.coeFn_sub (root m (root m u)) (q • u),
    Lp.coeFn_smul q u] with ξ h h' h₁ h₂
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h',h,smul_smul,← sq,symbol_sq,sub_smul]

theorem quasimode {u a : FourierSpace m} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : ∀ᵐ ξ, u ξ = (1-kin ξ) • a ξ) :
    ‖defect q u‖ ≤ ‖q^2 • a-u‖ ∧
    ∀ v : FourierSpace m, MemLp (weightedSize v) 2 →
    |⟪u,defect q v⟫_ℝ| ≤ ‖q^2 • a-u‖ * √(∫ ξ, weight (kin ξ) * ‖v ξ‖^2) := by
  have he : ∀ᵐ ξ, ‖defect q u ξ‖ ≤ ‖(q^2 • a-u : FourierSpace m) ξ‖ ∧
      ‖defect q u ξ‖ ≤ ‖(q^2 • a-u : FourierSpace m) ξ‖ * √(weight (kin ξ)) := by
    filter_upwards [defect_ae q u,ha,Lp.coeFn_sub (q^2 • a) u,Lp.coeFn_smul (q^2) a]
      with ξ h h₁ h₂ h₃
    rw [h,h₂,Pi.sub_apply,h₃,Pi.smul_apply,h₁,← sub_smul,
      show q^2-(1-kin ξ) = kin ξ-(1-q^2) by ring]
    simp only [norm_smul,Real.norm_eq_abs]
    have hh := oscillation (show 0 ≤ kin ξ from sq_nonneg _) hq hq'
    constructor <;> linarith only [mul_le_mul_of_nonneg_right hh.1 (norm_nonneg (a ξ)),
      mul_le_mul_of_nonneg_right hh.2 (norm_nonneg (a ξ))]
  refine ⟨Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.1),?_⟩
  intro v hv
  have hh : ⟪u,defect q v⟫_ℝ = ⟪defect q u,v⟫_ℝ := by
    rw [defect,defect,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      root_symm m (root m u),root_symm m u]
  rw [hh]
  exact weighted_pair _ _ _ hv (he.mono fun _ h => h.2)

end DrumProof.Grid.Frequency
