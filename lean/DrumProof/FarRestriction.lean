-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeakPole
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped ENNReal

variable {m : ℕ} {K T : Set (E m)} {δ τ p B L M : ℝ}
    (hK : MeasurableSet K) (hT : MeasurableSet T)

/-- Finite conditions on the two real components of a homogeneous
solution. The estimate is only required beyond the enlarged region T. -/
def FarRestriction (K : Set (E m)) (hT : MeasurableSet T) (z : ℂ) (k : ℕ) (ε : ℝ) :=
  ∃ A : (FourierSpace m × FourierSpace m) →ₗ[ℝ] (Fin k → ℝ),
    ∀ x y, Helmholtz K z x y → A (x,y) = 0 → ‖residual hT x‖ ≤ ε * (‖x‖ + ‖y‖)

theorem response_of_restriction {z : ℂ} {k : ℕ} (hf : volume K ≠ ⊤)
    (ht : 0 < τ) (hm : 0 < M) (hz : GoodPole δ z) (c : ℂ)
    (ha : FarRestriction K hT z k (τ*δ/(16*M))) :
    Response hK hT (fun r => c*pole z r) k (‖c‖*(τ/(2*M))) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨P,hP⟩ := part_map (m := m) (F := Complex.reCLM) hz c Complex.abs_re_le_norm
  obtain ⟨Q,hQ⟩ := part_map (m := m) (F := Complex.imCLM) hz c Complex.abs_im_le_norm
  refine ⟨A.comp ((P.prod Q).comp (sectionMetric hK).J),?_⟩
  intro v hv
  let u := (sectionMetric hK).J v
  have hr : Reality u := real_transform v.val (section_integrable hK hf v)
  obtain ⟨he,hb,hr'⟩ := hP u
  obtain ⟨he',hb',hi'⟩ := hQ u
  have hw := weak_pole hz c v he he' (hr' hr) (hi' hr)
  refine ⟨P u,?_,?_⟩
  · filter_upwards [he] with ξ hξ
    rw [hξ,polePart,Complex.reCLM_apply,Complex.real_smul]
  have hd := hz.1
  refine (hA _ _ hw hv).trans ?_
  apply (mul_le_mul_of_nonneg_left (add_le_add hb hb')
    (by positivity : 0 ≤ τ*δ/(16*M))).trans_eq
  change _ = ‖c‖*(τ/(2*M))*√(cap u)
  field_simp
  ring

def FarEstimate (hK : MeasurableSet K) (p B L : ℝ) :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∀ z : ℂ, GoodPole (simpleGap (levels τ)) z →
    ∃ k : ℕ, k ≤ B*p*rankCost (m+1) τ ∧
      FarRestriction K (region_measurable hK L τ) z k
        (τ*simpleGap (levels τ)/(16*simpleCost (levels τ)))

theorem far_poles (hf : volume K ≠ ⊤) (h : FarEstimate hK p B L) :
    FarPoles hK p B L := by
  intro τ ht ht' z hs hg c
  have hz : GoodPole (simpleGap (levels τ)) z := ⟨gap_pos _,gap_small _,hs,hg⟩
  obtain ⟨k,hk,h⟩ := h τ ht ht' z hz
  exact ⟨k,hk,response_of_restriction hK _ hf ht (cost_pos _) hz c h⟩

theorem core_of_restriction {S : Set (E m)} {γ : ℝ}
    (hS : MeasurableSet S) (hk : K ⊆ S) (hvol : volume S ≠ ⊤)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤)
    (hp : vol (tube K 1) ≤ p) (hl : 0 ≤ L) (hb : 0 ≤ B) (h : FarEstimate hK p B L)
    (Z : Set (E m)) :
    CoreApprox hS (hS.diff hK) Z γ (((1400000*B+tubeCost m L)*rankIntegral m γ)*p) :=
  core_of_far hK hS hk hvol hg hg' hm hf hp hl hb (far_poles hK
    (measure_ne_top_of_subset hk hvol) h) Z

end DrumProof.Grid.Frequency
