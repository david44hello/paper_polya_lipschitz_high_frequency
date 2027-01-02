-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryOscillation

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped symmDiff

set_option autoImplicit false

/-- The section term integrates exactly even when its coefficient is negative.
The window of radius twice the mesh length costs at most four times the change bound. -/
theorem boundary_total {d : ℕ} {F : Set (E d)} {e : E d}
    (hF : Drum F) (hb : Bornology.IsBounded F) (f : Frame e) (he : ‖e‖ = 1)
    {s ℓ Q A W B C : ℝ} (hs : 0 < s)
    (hdom : ∀ x, (sectionAt F f x).Nonempty → x ∈ Ioo 0 s)
    (hℓ : 0 < ℓ) (hQ : 0 ≤ Q) (h : ∀ t : ℝ, |t| ≤ 2*ℓ → change F (t • e) ≤ Q)
    (hB : 0 ≤ B) :
    (∫ z in Ioc 0 s, (W-A)*vol (sectionAt F f z) +
      B/ℓ * (∫ y in Ioo (z-2*ℓ) (z+2*ℓ), vol (sectionAt F f y ∆ sectionAt F f z)) + C) ≤
      (W-A)*vol F + B*4*Q + s*C := by
  obtain ⟨hi,hvol,_⟩ := Slice.section_volume hF he f
  have hmass : (∫ z in Ioc 0 s, vol (sectionAt F f z)) = vol F := by
    refine Eq.trans ?_ hvol
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hempty : sectionAt F f z = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hn => hz (Ioo_subset_Ioc_self (hdom z hn))
    simp [hempty,vol]
  obtain ⟨hv,hw⟩ := boundary_oscillation hF.1 hb he f (mul_pos zero_lt_two hℓ) hQ h
  have hwin := (setIntegral_le_integral (s := Ioc 0 s) hv
    (Eventually.of_forall fun _ => integral_nonneg fun _ => vol_nonneg _)).trans hw
  have ha := hi.const_mul (W-A)
  have hβ := hv.const_mul (B/ℓ)
  have hc : IntegrableOn (fun _ => C) (Ioc 0 s) := integrableOn_const (by simp)
  rw [integral_add (ha.fun_add hβ).integrableOn hc,integral_add ha.integrableOn hβ.integrableOn,
    integral_const_mul,integral_const_mul,hmass,setIntegral_const,volume_real_Ioc_of_le hs.le,
    sub_zero,smul_eq_mul]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  refine (mul_le_mul_of_nonneg_left hwin (div_nonneg hB hℓ.le)).trans_eq ?_
  rw [show 2*(2*ℓ)*Q = ℓ*(4*Q) by ring,← mul_assoc,div_mul_cancel₀ _ hℓ.ne',mul_assoc]

end DrumProof.Grid.Frequency
