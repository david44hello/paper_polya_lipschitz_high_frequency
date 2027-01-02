-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LayerProjection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Module LowBand
open scoped InnerProductSpace

variable {m : ℕ} {K T D : Set (E m)} (hK : MeasurableSet K) (hT : MeasurableSet T)
    (hD : MeasurableSet D) {τ C C' p B : ℝ}

def nearApprox (τ C : ℝ) :=
  ∃ k : ℕ, k ≤ C ∧ ∃ L : sectionSpace hK →ₗ[ℝ] (Fin k → ℝ),
    ∀ v, L v = 0 → ‖(sectionMetric hD).Q ((sectionMetric hK).free ((sectionMetric hK).J v))‖^2 ≤
      τ/2 * cap ((sectionMetric hK).J v)

theorem join_layers (h : farApprox hK hT τ C) (h' : nearApprox hK (hT.diff hK) τ C') :
    relativeExterior hK τ (C+C') := by
  obtain ⟨k,hk,L,hL⟩ := h
  obtain ⟨l,hl,U,hU⟩ := h'
  have hd : finrank ℝ ((Fin k → ℝ) × (Fin l → ℝ)) = k+l := by simp [finrank_prod]
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨k+l,by push_cast; exact add_le_add hk hl,e.toLinearMap.comp (L.prod U),?_⟩
  intro v hv
  have hz : (L v,U v) = 0 := e.injective (by rw [map_zero]; exact hv)
  have h₁ := hL v (congrArg Prod.fst hz)
  have h₂ := hU v (congrArg Prod.snd hz)
  apply (residual_split hK hT ((sectionMetric hK).free ((sectionMetric hK).J v))).trans
  apply (add_le_add h₁ h₂).trans_eq
  change _ = τ * cap ((sectionMetric hK).J v)
  ring

theorem exterior_layers (hp : 0 ≤ p) (hb : 0 ≤ B)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∃ (T : Set (E m)) (hT : MeasurableSet T),
      PoleEstimate hK hT p B τ (simpleGap (levels τ)) (simpleCost (levels τ)) ∧
      nearApprox hK (hT.diff hK) τ (C*p*rankCost (m+3) τ)) :
    ExteriorApprox hK (1400000*B+C) p := by
  intro τ ht ht'
  obtain ⟨T,hT,hp',hn⟩ := h τ ht ht'
  obtain ⟨g⟩ := levels_data ht ht'
  rw [add_mul,add_mul]
  exact join_layers hK hT (pay_poles hK hT hp hb ht ht' (gap_pos _) (cost_pos _) g hp') hn

theorem root_cap (x : FourierSpace m) : ‖root m x‖^2 ≤ cap x := by
  rw [root_form,cap]
  have hi : Integrable (fun ξ => f (kin ξ)*‖x ξ‖^2) := by
    have hh := (Lp.memLp (root m x)).norm.integrable_sq
    apply hh.congr
    filter_upwards [root_ae x] with ξ he
    rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,symbol_sq]
  apply integral_mono hi (cap_integrable x)
  intro ξ
  have hf : f (kin ξ) ≤ 1 := by unfold f kin; simp; positivity
  exact mul_le_mul_of_nonneg_right (le_min hf (f_le_weight _)) (sq_nonneg _)

def fromLayer := (root m).comp (sectionMetric hD).J

theorem dual_layer (ht : 0 < τ) (x : FourierSpace m)
    (h : ‖fromLayer hD ((sectionMetric hD).Q ((sectionMetric hK).free x))‖ ≤
      √(τ/2)*‖(sectionMetric hD).Q ((sectionMetric hK).free x)‖) :
    ‖(sectionMetric hD).Q ((sectionMetric hK).free x)‖^2 ≤ τ/2*cap x := by
  let u := (sectionMetric hD).Q ((sectionMetric hK).free x)
  have he : ‖u‖^2 = ⟪root m x,fromLayer hD u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact ((sectionMetric hD).adj ((sectionMetric hK).free x) u).trans
      (root_symm m (root m x) ((sectionMetric hD).J u))
  rcases (norm_nonneg u).eq_or_lt with hu|hu
  · rw [← hu,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (cap_nonneg _)
  have hh : ‖u‖ ≤ ‖root m x‖*√(τ/2) := by
    apply le_of_mul_le_mul_right _ hu
    rw [← sq,he,mul_assoc]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  rw [mul_pow,sq_sqrt (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (root_cap x) (by positivity)

end DrumProof.Grid.Frequency
