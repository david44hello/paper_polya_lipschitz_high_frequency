-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Axis
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ}

/-- A dimensional large-scale packet gain and error before the choice of separation w.
One family for fixed directions, one for varying directions on sets of finite perimeter. -/
def SeparatedPackets (d : ℕ) (family : Set (E d) → Set (E d) → Prop) : Prop :=
  ∃ A B w₀ : ℝ, 0 < A ∧ 0 < B ∧ 1 ≤ w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
      ∀ U S, family U S → ∃ K : ℝ, 0 < K ∧ ∀ e ∈ S,
        PacketBudget U e (A * w * (ε / w^(d-1))) (B * (ε / w^(d-1))) η K

def FixedAxes (U S : Set (E d)) : Prop :=
  Drum U ∧ ∃ e, S = {e} ∧ ‖e‖ = 1 ∧ BddAbove (crossFluxes U e)

def MovingAxes (U S : Set (E d)) : Prop :=
  Drum U ∧ FinitePerimeter U ∧ S = {e | ‖e‖ = 1}

/-- Interpolate the axial and surface estimates with a positive weight on each. -/
theorem balance_estimates {a b c C M V D : ℝ} (ha : 0 < a) (hb : b ≤ c / (8*C) * a)
    (hc : 0 < c) (hC : 0 < C) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (h₁ : c * V - C * M ≤ D) (h₂ : a*M - b*V - a/4*M ≤ D) :
    min (a/2) (a*c/(8*C)) / (1 + a/(4*C)) * (M+V) ≤ D := by
  have hu := mul_le_mul_of_nonneg_right hb hv
  have hw := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a/(4*C) by positivity)
  have hp : (a/(4*C))*C = a/4 := by field_simp
  have hq : a/(4*C)*c - c/(8*C)*a = a*c/(8*C) := by field_simp; ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_add, ← hq]
  have hl := mul_le_mul_of_nonneg_right
    (min_le_left (a/2) (a/(4*C)*c - c/(8*C)*a)) hm
  have hr := mul_le_mul_of_nonneg_right
    (min_le_right (a/2) (a/(4*C)*c - c/(8*C)*a)) hv
  linarith only [hl,hr,h₂,hw,hu,congrArg (fun x => x*M) hp]

theorem combine_packets (hd : 2 ≤ d) (family : Set (E d) → Set (E d) → Prop)
    (hf : ∀ U S, family U S → Drum U ∧ ∀ e ∈ S, ‖e‖ = 1 ∧ BddAbove (crossFluxes U e))
    (hpack : SeparatedPackets d family) (hg : AxisGeometry d) (hdir : Directional d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ U S, family U S → ∃ K : ℝ, 0 < K ∧ ∀ e ∈ S, AxisEstimate U e κ K := by
  obtain ⟨c,C,hc,hC,hb⟩ := hdir
  obtain ⟨A,B,w₀,hA,hB,hw₀,hbudget⟩ := hpack
  let w := max w₀ (B / (c/(8*C)*A))
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (hw₀.trans (le_max_left _ _))
  have hratio : B ≤ c/(8*C)*A*w :=
    (div_le_iff₀' (by positivity)).mp (le_max_right _ _)
  obtain ⟨ε,hε,hh⟩ := hbudget w (le_max_left _ _)
  let a := A*w*(ε / w^(d-1))
  let b := B*(ε / w^(d-1))
  have ha : 0 < a := by unfold a; positivity
  have hbn : 0 ≤ b := by unfold b; positivity
  have hba : b ≤ c / (8*C) * a := by
    unfold b a
    rw [← mul_assoc (c/(8*C)) (A*w), ← mul_assoc (c/(8*C)) A w]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)
  refine ⟨min (a/2) (a*c/(8*C)) / (1+a/(4*C)),by positivity,?_⟩
  intro U S hUS
  obtain ⟨hU,haxes⟩ := hf U S hUS
  obtain ⟨K,hK,hest⟩ := hh (a/4) (by positivity) U S hUS
  refine ⟨K,hK,?_⟩
  intro e he L hL k hk
  obtain ⟨hn,hf'⟩ := haxes e he
  have hk' := hK.trans_le hk
  obtain ⟨hm,hv⟩ := scale_nonneg hU hf' hL hk'
  have h₁ := surface_vs_direction hg hb hC hU hn hf' hL hk'
  have h₂ := (hest e he).closed (by omega) hU (hg U hU e hn hf' L hL).1 hL hbn hk' hk
  have h := balance_estimates ha hba hc hC hm hv h₁ h₂
  have heq : areaScale U e L k + modScale U e L k =
      L * k^(d-1) * (crossArea U e + k * axial U e (1/(k*L))) := by
    unfold areaScale modScale
    have hx : k^d = k^(d-1) * k := by
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ d by omega)]
    rw [hx]
    ring
  rw [heq] at h
  exact le_trans (by apply le_of_eq; ring) h

/-- Theorem B8.1 from the fixed-axis packet comparison and directional estimate. -/
theorem theorem_B8_1 (hd : 2 ≤ d) (hg : AxisGeometry d) (hdir : Directional d)
    (hp : SeparatedPackets d FixedAxes) : AxisSaving d := by
  have hvalid : ∀ U S : Set (E d), FixedAxes U S →
      Drum U ∧ ∀ e ∈ S, ‖e‖ = 1 ∧ BddAbove (crossFluxes U e) := by
    rintro U _ ⟨hU,e,rfl,he,hf⟩
    exact ⟨hU,by simpa using And.intro he hf⟩
  obtain ⟨κ,hκ,hest⟩ := combine_packets hd FixedAxes hvalid hp hg hdir
  refine ⟨κ,hκ,?_⟩
  intro U hU e he hf
  obtain ⟨K,hK,h⟩ := hest U {e} ⟨hU,e,rfl,he,hf⟩
  exact ⟨K,hK,h e rfl⟩

/-- The first assertion of Theorem B8.4 from a uniform packet comparison. -/
theorem uniform_axes (hd : 2 ≤ d) (hg : AxisGeometry d) (hdir : Directional d)
    (hp : SeparatedPackets d MovingAxes) : UniformAxes d := by
  have hvalid : ∀ U S : Set (E d), MovingAxes U S →
      Drum U ∧ ∀ e ∈ S, ‖e‖ = 1 ∧ BddAbove (crossFluxes U e) := by
    rintro U _ ⟨hU,hf,rfl⟩
    exact ⟨hU,fun e he => ⟨he,hf.cross e⟩⟩
  obtain ⟨κ,hκ,hest⟩ := combine_packets hd MovingAxes hvalid hp hg hdir
  exact ⟨κ,hκ,fun U hU hf => hest U _ ⟨hU,hf,rfl⟩⟩

end DrumProof
