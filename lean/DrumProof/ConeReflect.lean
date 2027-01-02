-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeTarget
public import DrumProof.ConeSupport
public import DrumProof.ConeOperator

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory
open scoped ENNReal FourierTransform ComplexConjugate

set_option autoImplicit false

namespace Cone

variable {m : ℕ} {δ : ℝ}

theorem Target.reverse_symbol (b : Target m δ) : Local.Symbol (fun ξ => conj (b.p ξ)) := by
  obtain ⟨B,hB⟩ := b.symbol_p.bounded
  refine ⟨Complex.continuous_conj.comp b.symbol_p.continuous,⟨B,fun ξ => ?_⟩,
    fun ξ => congrArg conj (b.symbol_p.real ξ)⟩
  rw [Complex.norm_conj]
  exact hB ξ

theorem Target.reverse_decay (b : Target m δ) : Decays (fun ξ => conj (b.p ξ)) := by
  unfold Decays
  simpa only [Function.comp_def,map_zero] using
    (Complex.continuous_conj.tendsto 0).comp b.decay_p

theorem Target.reverse_near (b : Target m δ) (ξ : E m) :
    ‖lowBand ξ + b.h ξ - conj (b.p ξ)‖ ≤ δ := by
  have h := b.near ξ
  rw [← Complex.norm_conj,map_sub,map_sub,lowBand,Complex.conj_ofReal,b.odd_h,
    sub_neg_eq_add] at h
  exact h

/-- Reflecting the real kernel conjugates the multiplier and reverses the
direction of the support margin. -/
theorem Target.reverse_quiet {b : Target m δ} {L ρ : ℝ} {v : E m} (h : b.Faces v L ρ)
    {S : Set (E m)} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {u : sectionSpace hS} (hu : u ∈ core hS) {g : RealSpace m} (hg : Local.Signal u.val g) :
    Local.Quiet S L ρ (-v) (Local.op _ b.reverse_symbol g) := by
  have hi : Integrable (fun x => b.k (-x)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable b.integrable
  refine test_support hi b.reverse_symbol ?_ ?_ hS hf hu hg
  · intro ξ
    change conj (b.p ξ) = (beta ξ : ℂ) * 𝓕 (fun x => toC b.k (-x)) ξ
    rw [b.formula,map_mul,Complex.conj_ofReal,← Real.fourierInv_eq_fourier_comp_neg,
      Real.fourierInv_eq_fourier_neg,(Local.kernel_symbol b.integrable).real]
  intro x hx
  simpa only [norm_neg,inner_neg_left,inner_neg_right] using h (-x) hx

end Cone

end DrumProof.Grid.Frequency
