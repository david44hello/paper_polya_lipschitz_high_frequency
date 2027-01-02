-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PhysicalSample
public import DrumProof.PenaltyForm
public import DrumProof.MaskBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Columns
open MeasureTheory Set Frequency Real
open scoped InnerProductSpace ENNReal

variable {d : ℕ} [NeZero (d-1)] {ι : Type} [Fintype ι]
    {F : Set (E d)} {e : E d} {f : Frame e} {H α C h : ℝ}
    {S : Set (E (d-1))} (w : Columns F f ι H α C h) (hS : MeasurableSet S)
    {γ ε q r s : ℝ}

omit [NeZero (d-1)] in
theorem profile_eq (hf : volume S ≠ ⊤) (v : sectionSpace hS) :
    ⟪(w.physical hS).raw v,v⟫_ℝ = multiplier Frequency.f v.val :=
  compress_form (sectionSpace hS).subtypeₗᵢ v (section_integrable hS hf v)

/-- Only the two unmasked oscillatory estimates and the geometric choices
enter the packet comparison. The finite restrictions are selected here. -/
theorem masked_estimates (hf : volume S ≠ ⊤) {Z : Set (E (d-1))} (hz : volume Z ≠ ⊤)
    (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (he : 0 < ε) (he' : ε ≤ 1) (hq : 0 < q) (hr : 0 ≤ r) (hr' : r ≤ q)
    (hab : 12*ε^2*q ≤ penalty ε/2) (hs : 0 ≤ s)
    (h₁ : s + 2*(1+q)*h ≤ r) (h₂ : 2*(s+h*(1+q*(3/√γ))) ≤ r)
    (hp : ∀ a, ‖(w.physical hS).T (w.original a) - q • w.original a‖ ≤ s*‖a‖)
    (hu : ∀ v ∈ core hS, ∀ a, |⟪w.original a,
        (w.physical hS).T ((w.physical hS).J v)-q • (w.physical hS).J v⟫_ℝ| ≤
        s*‖a‖*control γ (w.exceptional Z) v) :
    ∃ n : ℕ, n ≤ |lowCost (d-1)| * (vol Z + 2*α*H^(d-1)*Fintype.card ι) ∧
      ∃ D : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ),
        (w.physical hS).Estimates (core hS) (sectionForm γ (w.exceptional Z))
          (control γ (w.exceptional Z)) D ε q r := by
  obtain ⟨n,hn,D,hD⟩ := w.mask_conditions hS hf hz hg (by linarith)
  refine ⟨n,hn,D,w.physical_estimates hS he he' hq hr hr' hab hs (by positivity) h₁ h₂ hp
    ?_ ?_ ?_ hD hu⟩
  · intro v hv
    rw [w.profile_eq hS hf]
    exact (core_profile hv hg.le hg' _).1
  · intro v hv h
    rw [w.profile_eq hS hf]
    exact (core_profile hv hg.le hg' _).2.1 h
  intro v hv
  exact free_control hv hg.le _

end DrumProof.Grid.Mask.Columns
