-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LayerBudget
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped InnerProductSpace ENNReal FourierTransform
open Filter Module LowBand

variable {m : ℕ} {K D : Set (E m)} (hK : MeasurableSet K) (hD : MeasurableSet D)
    {τ C : ℝ}

theorem layer_conditions {k : ℕ} (A : sectionSpace hD →ₗ[ℝ] (Fin k → ℝ))
    (h : TraceBound (LinearMap.ker A) LinearMap.id (fromLayer hD) C)
    (ht : 0 < τ) :
    nearApprox hK hD τ (k+C/(τ/2)) := by
  obtain ⟨l,hl,L,hL⟩ := h.conditions (show 0 < √(τ/2) by positivity)
  rw [sq_sqrt (by positivity)] at hl
  let P := (sectionMetric hD).Q.comp ((sectionMetric hK).free.comp (sectionMetric hK).J)
  have hd : finrank ℝ ((Fin k → ℝ) × (Fin l → ℝ)) = k+l := by simp [finrank_prod]
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨k+l,?_,e.toLinearMap.comp ((A.prod L).comp P),?_⟩
  · push_cast
    exact add_le_add le_rfl ((le_div_iff₀ (by positivity)).mpr hl)
  intro v hv
  have hz : (A (P v),L (P v)) = 0 := e.injective (by rw [map_zero]; exact hv)
  exact dual_layer hK hD ht _ (hL (P v) (LinearMap.mem_ker.mpr (congrArg Prod.fst hz))
    (congrArg Prod.snd hz))

def PlaneControl (hf : volume D ≠ ⊤) (W : Submodule ℝ (sectionSpace hD)) (C : ℝ) :=
  ∀ ξ : E m, kin ξ ≤ 1 → ∀ F ∈ ({Complex.reCLM,Complex.imCLM} : Set (ℂ →L[ℝ] ℝ)),
    ∃ w : sectionSpace hD, (∀ v ∈ W, ⟪v,w⟫_ℝ = 0) ∧
      ‖component hD hf ξ F - w‖^2 ≤ C

variable {W : Submodule ℝ (sectionSpace hD)} {hf : volume D ≠ ⊤}

theorem plane_bessel (h : PlaneControl hD hf W C)
    {n : ℕ} (v : Fin n → sectionSpace hD) (hv : ∀ i, v i ∈ W)
    (hs : Short LinearMap.id v) (ξ : E m) (hξ : kin ξ ≤ 1) :
    ∑ i, ‖𝓕 (toC (v i).val) ξ‖^2 ≤ 2*C := by
  have he (F) (hF : F ∈ ({Complex.reCLM,Complex.imCLM} : Set (ℂ →L[ℝ] ℝ))) :
      ∑ i, (F (𝓕 (toC (v i).val) ξ))^2 ≤ C := by
    obtain ⟨w,hw,hb⟩ := h ξ hξ F hF
    refine le_trans (le_of_eq ?_) ((bessel v _ hs).trans hb)
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.id_apply,real_inner_comm,inner_sub_right,hw _ (hv i),sub_zero,
      component_pair]
  have hh := add_le_add (he Complex.reCLM (by simp)) (he Complex.imCLM (by simp))
  rw [← Finset.sum_add_distrib,← two_mul] at hh
  simpa only [Complex.sq_norm,Complex.normSq_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    ← sq] using hh

theorem plane_trace (h : PlaneControl hD hf W C) :
    TraceBound W LinearMap.id (fromLayer hD) (π*weyl (m+1)*(2*C)) := by
  intro n v hv hs
  let g (i : Fin n) (ξ : E m) := f (kin ξ) * ‖(sectionMetric hD).J (v i) ξ‖^2
  have hi (i) : Integrable (g i) := by
    apply ((Lp.memLp (root m ((sectionMetric hD).J (v i)))).norm.integrable_sq).congr
    filter_upwards [root_ae ((sectionMetric hD).J (v i))] with ξ he
    rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,symbol_sq]
  have he (i) : ‖fromLayer hD (v i)‖^2 = ∫ ξ, g i ξ := root_form _
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i),← (phase_integral m).2,← integral_mul_const]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) ((phase_integral m).1.mul_const _)
  have he' (i) : ⇑((sectionMetric hD).J (v i)) =ᵐ[volume] 𝓕 (toC (v i).val) :=
    embedding_ae _ (section_integrable hD hf _)
  filter_upwards [ae_all_iff.mpr he'] with ξ hξ
  simp only [g,hξ,← Finset.mul_sum]
  rcases le_total (kin ξ) 1 with h₁|h₁
  · exact mul_le_mul_of_nonneg_left (plane_bessel hD h v hv hs ξ h₁) (sqrt_nonneg _)
  simp [f,max_eq_right (show 1-kin ξ ≤ 0 by linarith)]

end DrumProof.Grid.Frequency
