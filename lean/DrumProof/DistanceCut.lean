-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CutoffEnergy
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open MeasureTheory Set Real Filter Metric InnerProductSpace
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {η : ℝ}

def slope (η : ℝ) := π/(2*η)

open Classical in
def angle (K : Set V) (η : ℝ) (x : V) :=
  if K.Nonempty then min (slope η * infDist x K) (π/2) else π/2

omit [InnerProductSpace ℝ V] in
theorem angle_range (K : Set V) (hη : 0 < η) (x : V) :
    0 ≤ angle K η x ∧ angle K η x ≤ π/2 := by
  unfold angle slope
  split
  · exact ⟨le_min (mul_nonneg (by positivity) infDist_nonneg) (by positivity),min_le_right _ _⟩
  exact ⟨by positivity,le_rfl⟩

omit [InnerProductSpace ℝ V] in
theorem angle_core {K : Set V} {x : V} (hx : x ∈ K) (η : ℝ) : angle K η x = 0 := by
  unfold angle
  rw [ite_eq_left (show K.Nonempty from ⟨x,hx⟩),infDist_zero_of_mem hx,mul_zero,
    min_eq_left (by positivity)]

omit [InnerProductSpace ℝ V] in
theorem angle_support (K : Set V) (hη : 0 < η) :
    Function.support (fun x => cos (angle K η x)) ⊆ thickening η K := by
  intro x hx
  by_contra hn
  apply hx
  change cos (angle K η x) = 0
  unfold angle
  split
  next h =>
    have hh : η ≤ infDist x K := not_lt.mp (fun ht => hn ((mem_thickening_iff_infDist_lt h).mpr ht))
    rw [min_eq_right,cos_pi_div_two]
    unfold slope
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh pi_pos.le]
  exact cos_pi_div_two

omit [InnerProductSpace ℝ V] in
theorem angle_lip (K : Set V) (hη : 0 < η) :
    LipschitzWith (Real.toNNReal (slope η)) (angle K η) := by
  have h : 0 ≤ slope η := by unfold slope; positivity
  unfold angle
  by_cases he : K.Nonempty
  · have hl : LipschitzWith (Real.toNNReal (slope η)) (fun x => slope η * infDist x K) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
      rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg h,Real.coe_toNNReal _ h,← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left ((lipschitz_infDist_pt K).dist_le_mul x y |>.trans_eq
        (by simp)) h
    simpa [he] using hl.min_const (π/2)
  simp only [he,ite_false]
  exact (LipschitzWith.const _).weaken (by simp)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

omit [MeasurableSpace V] [BorelSpace V] in
theorem angle_gradient (K : Set V) (hη : 0 < η) (x : V) :
    ‖gradient (angle K η) x‖ ≤ slope η := by
  rw [gradient,LinearIsometryEquiv.norm_map]
  exact (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (angle_lip K hη)).trans_eq
    (Real.coe_toNNReal _ (by unfold slope; positivity))

theorem gradient_product (K : Set V) (hη : 0 < η) {u : V → ℝ}
    (hu : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) :
    gradient (clipped (angle K η) u) =ᵐ[μ]
      clippedGrad (angle K η) u (gradient u) (gradient (angle K η)) := by
  filter_upwards [(angle_lip K hη).ae_differentiableAt (μ := μ),hu] with x hx hu'
  apply (toDual ℝ V).injective
  rw [toDual_gradient,clippedGrad,map_sub,map_smul,map_smul,map_smul,
    toDual_gradient,toDual_gradient]
  unfold clipped
  rw [((hx.hasFDerivAt.cos).fun_mul hu'.hasFDerivAt).fderiv]
  rw [smul_comm (u x),neg_smul,sub_eq_add_neg]

theorem distance_comparison {K : Set V} (hK : MeasurableSet K) (hη : 0 < η) (u : V → ℝ)
    (hu : MemLp u 2 μ) (hp : MemLp (gradient u) 2 μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x)
    {ζ γ G T L wall loss : ℝ} (hζ : 0 ≤ ζ) (hG : 0 ≤ G) (hw : 0 ≤ wall)
    (hb : (∫ x in Kᶜ, u x ^ 2 ∂μ) + wall ≤ (ζ*G)^2)
    (hl : L ≤ gapIntegral μ u (gradient u) + γ*G^2)
    (hm : gapIntegral μ (clipped (angle K η) u) (gradient (clipped (angle K η) u)) - wall ≤ T)
    (he : loss^2 = ∫ x, (clipped (angle K η) u x - u x)^2 ∂μ) :
    loss ≤ ζ*G ∧ L ≤ T + (γ + (1+(slope η)^2)*ζ^2)*G^2 := by
  have ht : AEStronglyMeasurable (angle K η) μ := (angle_lip K hη).continuous.aestronglyMeasurable
  have hg : AEStronglyMeasurable (gradient (angle K η)) μ := by
    let := borel (V →L[ℝ] ℝ)
    have : BorelSpace (V →L[ℝ] ℝ) := ⟨rfl⟩
    exact ((toDual ℝ V).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (angle K η))).aestronglyMeasurable
  have hθ : ∀ᵐ x ∂μ, x ∈ Kᶜ →
      0 ≤ angle K η x ∧ angle K η x ≤ π/2 ∧ ‖gradient (angle K η) x‖ ≤ slope η :=
    Eventually.of_forall fun x _ =>
      ⟨(angle_range K hη x).1,(angle_range K hη x).2,angle_gradient K hη x⟩
  have hz : ∀ᵐ x ∂μ, x ∉ Kᶜ → angle K η x = 0 :=
    Eventually.of_forall fun _ hx => angle_core (not_not.mp hx) _
  apply cutoff_comparison _ u _ _ hK.compl ht hg hθ hz hu hp hζ hG hw hb hl _ he
  unfold gapIntegral at hm ⊢
  have hh := gradient_product K hη hd
  rw [integral_congr_ae (show (fun x => ‖gradient (clipped (angle K η) u) x‖^2) =ᵐ[μ]
    (fun x => ‖clippedGrad (angle K η) u (gradient u) (gradient (angle K η)) x‖^2) from
    hh.mono fun _ h => congrArg (fun x => ‖x‖^2) h)] at hm
  exact hm

end DrumProof.Barrier
