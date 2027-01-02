-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundarySample

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped symmDiff

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {ℓ : ℝ}

/-- Total discrepancy from the section at the center of an axial window. -/
def axialWindow (F : Set (E d)) (f : Frame e) (ℓ x : ℝ) :=
  ∫ y in Ioo (x-ℓ) (x+ℓ), vol (sectionAt F f y ∆ sectionAt F f x)

private theorem boundary_average_terms (f : Frame e) (hF : Drum F)
    (hb : Bornology.IsBounded F) (he : ‖e‖ = 1) (hℓ : 0 < ℓ) (x y t : ℝ) :
    IntegrableOn (fun z => vol (sectionAt F f z)) (Ioc x y) ∧
    IntegrableOn (fun z => vol (sectionAt F f z ∆ sectionAt F f t)) (Ioc x y) ∧
    IntegrableOn (axialWindow F f (2*ℓ)) (Ioc x y) :=
  ⟨(Slice.section_volume hF he f).1.integrableOn,
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp
      (section_symmDiff_integrableOn hF.1 hb he f t x y),
    (boundary_oscillation_integral hF.1 hb he f (mul_pos two_pos hℓ)).2.1.integrableOn⟩

/-- Both slab costs are integrable for every choice of anchor and endpoints. -/
theorem boundary_average_integrable (f : Frame e) (hF : Drum F)
    (hb : Bornology.IsBounded F) (he : ‖e‖ = 1) (hℓ : 0 < ℓ) (x y t A B C W : ℝ) :
    IntegrableOn (fun z => W*vol (sectionAt F f z) +
      B*vol (sectionAt F f z ∆ sectionAt F f t) - A*vol (sectionAt F f t) + C) (Ioc x y) ∧
    IntegrableOn (fun z => (W-A)*vol (sectionAt F f z) +
      B/ℓ * axialWindow F f (2*ℓ) z + C) (Ioc x y) := by
  obtain ⟨hv,hd,hw⟩ := boundary_average_terms f hF hb he hℓ x y t
  have hc (c : ℝ) : IntegrableOn (fun _ => c) (Ioc x y) := integrableOn_const (by simp)
  exact ⟨(((hv.const_mul W).add (hd.const_mul B)).sub (hc _)).add (hc C),
    ((hv.const_mul (W-A)).add (hw.const_mul (B/ℓ))).add (hc C)⟩

/-- Average the anchor cost on a slab of length between ℓ and 2ℓ, keeping
the anchor in the prescribed full-measure set. -/
theorem boundary_average (f : Frame e) (hF : Drum F) (hb : Bornology.IsBounded F)
    (he : ‖e‖ = 1) {x y A B C W : ℝ} (hxy : x < y) (hlo : ℓ ≤ y-x)
    (hhi : y-x ≤ 2*ℓ) (hℓ : 0 < ℓ) (hB : 0 ≤ B) {ok : ℝ → Prop} (hok : ∀ᵐ t, ok t) :
    ∃ t ∈ Ioo x y, ok t ∧
      (∫ z in Ioc x y, W*vol (sectionAt F f z) +
        B*vol (sectionAt F f z ∆ sectionAt F f t) - A*vol (sectionAt F f t) + C) ≤
      ∫ z in Ioc x y, (W-A)*vol (sectionAt F f z) + B/ℓ * axialWindow F f (2*ℓ) z + C := by
  obtain ⟨t,ht,ho,hs⟩ := boundary_anchor f hF.1 hb he (A := A) hxy hhi hB hok
  refine ⟨t,ht,ho,?_⟩
  obtain ⟨hv,hd,hw⟩ := boundary_average_terms f hF hb he hℓ x y t
  have ha : IntegrableOn (fun _ => A*vol (sectionAt F f t)) (Ioc x y) :=
    integrableOn_const (by simp)
  have hc : IntegrableOn (fun _ => C) (Ioc x y) := integrableOn_const (by simp)
  have hl := (hv.const_mul W).fun_add (hd.const_mul B)
  have hr := (hv.const_mul (W-A)).fun_add (hw.const_mul (B/ℓ))
  have hn : 0 ≤ ∫ z in Ioc x y, axialWindow F f (2*ℓ) z :=
    integral_nonneg fun _ => integral_nonneg fun _ => vol_nonneg _
  change _ ≤ ∫ z in Ioc x y, B/(y-x) * axialWindow F f (2*ℓ) z -
    A * vol (sectionAt F f z) at hs
  rw [integral_sub (hw.const_mul (B/(y-x))) (hv.const_mul A)] at hs
  rw [integral_add (hl.sub' ha) hc,integral_sub hl ha,
    integral_add (hv.const_mul W) (hd.const_mul B),setIntegral_const,
    volume_real_Ioc_of_le hxy.le,smul_eq_mul,integral_add hr hc,
    integral_add (hv.const_mul (W-A)) (hw.const_mul (B/ℓ))]
  simp only [integral_const_mul] at hs ⊢
  linarith only [hs,mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB hℓ hlo) hn]

end DrumProof.Grid.Frequency
