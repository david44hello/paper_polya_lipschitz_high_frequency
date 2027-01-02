-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RealRepresentative
public import DrumProof.BandGeometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology

variable {m : ℕ} {S T : Set (E m)} (hS : MeasurableSet S) (x : RealSpace m)

theorem mask_supported : mask hS x ∈ sectionSpace hS := by
  rw [section_iff]
  filter_upwards [mask_ae hS x] with t ht
  intro hn
  rw [ht,indicator_of_notMem hn]

theorem mask_sub : x - mask hS x = mask hS.compl x := by
  apply Lp.ext
  filter_upwards [mask_ae hS x,mask_ae hS.compl x,Lp.coeFn_sub x (mask hS x)]
    with t h h' hs
  rw [hs,Pi.sub_apply,h,h']
  by_cases ht : t ∈ S <;> simp [ht]

/-- On the real physical subspace the abstract adjoint restriction is the mask. -/
theorem section_real :
    ((sectionMetric hS).Q (fourierEmbedding m x)).val = mask hS x := by
  let u : sectionSpace hS := ⟨mask hS x,mask_supported hS x⟩
  suffices he : (sectionMetric hS).Q (fourierEmbedding m x) = u from
    congrArg Subtype.val he
  apply ext_inner_right ℝ
  intro v
  rw [(sectionMetric hS).adj]
  change ⟪fourierEmbedding m x,fourierEmbedding m v.val⟫_ℝ = ⟪mask hS x,v.val⟫_ℝ
  rw [(fourierEmbedding m).inner_map_map, ← sub_eq_zero, ← inner_sub_left, mask_sub]
  exact Mask.disjoint_inner ((section_iff hS.compl _).mp (mask_supported hS.compl x))
    (section_support hS v) disjoint_compl_left

theorem residual_real :
    residual hS (fourierEmbedding m x) = fourierEmbedding m (mask hS.compl x) := by
  change fourierEmbedding m x -
    fourierEmbedding m ((sectionMetric hS).Q (fourierEmbedding m x)).val = _
  rw [section_real,← map_sub,mask_sub]

theorem annulus_real {K : Set (E m)} (hK : MeasurableSet K) (N i : ℕ) (y : RealSpace m) :
    annulusNorm hK N i (fourierEmbedding m x) (fourierEmbedding m y) =
      ‖mask (annulus_meas hK N i) x‖ + ‖mask (annulus_meas hK N i) y‖ := by
  let q := sectionMetric (annulus_meas hK N i)
  change ‖(q.Q (fourierEmbedding m x)).val‖ + ‖(q.Q (fourierEmbedding m y)).val‖ = _
  rw [section_real,section_real]

theorem mask_sq :
    ‖mask hS x‖^2 = ∫ t in S, ‖x t‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [mask_ae hS x] with t ht
  rw [real_inner_self_eq_norm_sq,ht]
  by_cases h : t ∈ S <;> simp [h]

theorem mask_sq_mono (hT : MeasurableSet T) (h : S ⊆ T) :
    ‖mask hS x‖^2 ≤ ‖mask hT x‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_ae hS x,mask_ae hT x] with t hs ht
  rw [hs,ht]
  by_cases hu : t ∈ S
  · simp [hu,h hu]
  rw [indicator_of_notMem hu,norm_zero]
  exact norm_nonneg _

theorem mask_exhaust :
    Tendsto (fun n : ℕ => ‖mask (hS.inter (measurableSet_ball (x := (0 : E m)) (ε := (n:ℝ)))) x‖^2)
      atTop (𝓝 (‖mask hS x‖^2)) := by
  simp_rw [mask_sq]
  let A := fun n : ℕ => S ∩ ball (0 : E m) (n:ℝ)
  have hm : Monotone A := fun _ _ h => inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast h))
  have ht := tendsto_setIntegral_of_monotone (s := A) (fun n => hS.inter measurableSet_ball)
    hm (Lp.memLp x).norm.integrable_sq.integrableOn
  have hu : (⋃ n, A n) = S := by
    unfold A
    rw [← inter_iUnion, iUnion_ball_nat, inter_univ]
  rwa [hu] at ht

theorem mask_tail :
    Tendsto (fun n : ℕ => ‖mask (measurableSet_ball (x := (0 : E m)) (ε := (n:ℝ))).compl x‖^2)
      atTop (𝓝 0) := by
  have ht := tendsto_setIntegral_of_monotone (s := fun n : ℕ => ball (0 : E m) (n:ℝ))
    (fun _ => measurableSet_ball) (fun _ _ h => ball_subset_ball (by exact_mod_cast h))
    (Lp.memLp x).norm.integrable_sq.integrableOn
  rw [iUnion_ball_nat,setIntegral_univ] at ht
  simp_rw [mask_sq,setIntegral_compl measurableSet_ball (Lp.memLp x).norm.integrable_sq]
  have hu := (tendsto_const_nhds (x := ∫ t, ‖x t‖^2 ∂(volume : Measure (E m)))).sub ht
  convert hu using 2
  exact (sub_self _).symm

end DrumProof.Grid.Frequency
