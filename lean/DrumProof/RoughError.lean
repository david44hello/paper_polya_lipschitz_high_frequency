-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughData
public import DrumProof.RoughTotal
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory

set_option autoImplicit false

/-- The total perimeter pays for half the error allowance. The exceptional
perimeter pays for the other half at the two sampling rates. -/
theorem typical_sample {d : ℕ} [NeZero (d-1)] {C : ℝ} (hc : 0 < C) :
    ∃ P : ℝ, 0 < P ∧ ∀ {w H ρ ε : ℝ}, 32 ≤ w → 0 < H → 0 < ρ → 0 < ε →
    ∀ {L : ℝ}, 0 < L → ∃ R a δ : ℝ, 0 < R ∧ 0 < a ∧ 0 < δ ∧
    ∀ {F : Set (E d)} {e : E d} {f : Frame e} {M : ℝ}, IsOpen F → 0 ≤ M →
      Typical F f C R a M (δ*M) →
      ∃ p r : ℝ → ℝ, Integrable p ∧ Integrable r ∧
        (∀ᵐ x, Sample (sectionAt F f x) w H ρ (p x) (r x)) ∧
        ε/(4*P)*(∫ x, p x) + L*(∫ x, r x) ≤ ε*M := by
  obtain ⟨P,hP,hs⟩ := sample (d-1) hc
  refine ⟨P,hP,?_⟩
  intro w H ρ ε hw hH hρ hε L hL
  let ζ := ε/(4*L)
  have hζ : 0 < ζ := by unfold ζ; positivity
  obtain ⟨R,a,B,hR,ha,hB,hsample⟩ := hs hw hH hρ hζ
  let η := ε/(4*P)
  let D := (η+L)*B
  have hD : 0 < D := by unfold D η; positivity
  let δ := ε/(2*D)
  refine ⟨R,a,δ,hR,ha,div_pos hε (mul_pos two_pos hD),?_⟩
  intro F e f M ho _ ht
  obtain ⟨m,v,hm,hv,hm',hv',ht⟩ := ht
  refine ⟨fun x => P*m x+B*v x,fun x => ζ*m x+B*v x,
    (hm.const_mul P).fun_add (hv.const_mul B),(hm.const_mul ζ).fun_add (hv.const_mul B),?_,?_⟩
  · filter_upwards [ht] with x hx
    obtain ⟨hf,μ,hfin,hμ,hx,hv⟩ := hx
    rw [hx,hv]
    exact hsample (Slice.open_section ho f x) hf μ hμ _ (fun _ hy => not_not.mp hy)
  rw [integral_add (hm.const_mul P) (hv.const_mul B),
    integral_add (hm.const_mul ζ) (hv.const_mul B)]
  simp only [integral_const_mul,hm']
  have hmain : η*P+L*ζ = ε/2 := by unfold η ζ; field_simp; ring
  have herr : D*δ = ε/2 := by unfold δ; field_simp
  calc
    _ = (η*P+L*ζ)*M + D*(∫ x, v x) := by unfold D η; ring
    _ ≤ (η*P+L*ζ)*M + D*(δ*M) := by gcongr
    _ = ε*M := by rw [hmain,← mul_assoc D,herr]; ring

end DrumProof.Grid.Frequency.Rough
