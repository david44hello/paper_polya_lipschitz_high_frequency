-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabUse
public import DrumProof.SlabCosts
public import DrumProof.ChordShadow
public import DrumProof.SlabScaling
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {d : ℕ}

/-- The strict upper count at energy one, with the sharp surface
coefficient up to any prescribed positive error. -/
theorem unit_long (hd : 3 ≤ d)
    (hl : LayerBound d) (hs : LayerBound (d-1)) (hm : SurfaceMono (d-1))
    (hc : ParallelCoarea (d-1)) (hi : InballArea (d-1))
    (hp : ProjectionFormulas d) (hf : FrankLarsonHalf (d-1)) : UnitLong d := by
  let _ : NeZero (d-1) := ⟨by omega⟩
  intro ε hε hε'
  let b := π*weyl (d-1)/4-ε/2
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨T,hT,hfl⟩ := hf (ε/2) (half_pos hε)
  obtain ⟨A,hA,htrial⟩ := convex_trial d
  obtain ⟨δ,hδ,hscale⟩ := choose_slab_errors hb (half_pos hε)
    (show 0 < (2:ℝ)^(d+1) by positivity)
  obtain ⟨t,η,M,ht,ht',hη,hM,hcharge⟩ :=
    slab_charge (by omega : 2 ≤ d-1) hs hm hc hi hb hT hfl hA hδ
  obtain ⟨P,hP,hcount⟩ := htrial ht ht' hη
  obtain ⟨J,hJ,hcost⟩ := hscale T M P (zero_lt_one.trans_le hT) hM hP
  let K := max J (max (2*T+1) t⁻¹)
  have hj : J ≤ K := le_max_left _ _
  refine ⟨K,hJ.trans_le hj,?_⟩
  intro U hU hr hshape n hn
  have hT' : T < inradius U/2 := by
    have h₀ : 2*T+1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [h₀,hr]
  have ht'' : t⁻¹ ≤ inradius U := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  obtain ⟨e,he,f,hf'⟩ := long_chord (by omega) hU
  obtain ⟨l,u,hlu,hwidth,heq⟩ := heights_shape (by omega) hU he f
  let w := T/(inradius U/2)*diam U
  let Q := vol (shadow U f)/inradius (shadow U f)
  have hh := inradius_shadow (by omega) hU he f
  have hpos := hU.inradius_pos (by omega)
  have hq : 0 ≤ Q := div_nonneg (vol_nonneg _) (hpos.trans_le hh).le
  have hw : 0 ≤ w := mul_nonneg (div_nonneg (zero_le_one.trans hT)
    (half_pos hpos).le) diam_nonneg
  obtain ⟨hI,hN,hsum⟩ := slab_integral (δ := δ) hp hU he f heq hlu hw hb.le hM hq
  have hstep := section_budget (t := t) (η := η) (A := A) (b := b) (δ := δ)
    (M := M) hd hU he f heq hT hT' hcharge
  have hn' := (hcount hU he f heq hlu ht'' _ hI hN hstep n hn).trans
    (add_le_add hsum le_rfl)
  have hZ := hf'.trans (mul_le_mul_of_nonneg_left (hl _ hU) (by positivity))
  have hQ : Q ≤ vol (shadow U f)/inradius U :=
    div_le_div_of_nonneg_left (vol_nonneg _) hpos hh
  have herr := hcost (diam U) (inradius U) (vol (shadow U f)) Q (surface U) hpos
    (hj.trans hr) (hj.trans hshape) (vol_nonneg _) hq (surface_nonneg _) hZ hQ
  have hw' := mul_le_mul_of_nonneg_right hwidth (mul_nonneg hδ.le hq)
  unfold b at herr hn'
  unfold w at hn'
  linarith only [herr,hw',hn']

/-- Section 8 with coarea, convex surface geometry and the cited Riesz
estimate as explicit background. -/
theorem long_surface (hd : 3 ≤ d) (hl : LayerBound d) (hs : LayerBound (d-1))
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1)) (hi : InballArea (d-1))
    (hp : ProjectionFormulas d) (hf : FrankLarsonHalf (d-1)) : FullSurface d :=
  theorem_8_1 hd (slab_errors hd (unit_long hd hl hs hm hc hi hp hf))

end DrumProof.LongSlab
