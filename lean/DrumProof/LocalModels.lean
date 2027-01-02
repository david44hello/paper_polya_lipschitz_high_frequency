-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalGlue
public import DrumProof.LocalCenter
public import DrumProof.LocalPlane
public import DrumProof.LocalStrip
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
open scoped symmDiff
variable {m : ℕ} {S D E₀ : Set (E m)} {x v : E m} {r R a t c w ρ : ℝ}

open Flat LongSlab

theorem tolerance (ha : 0 < a) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ 16*δ^2/a^2 ≤ t/16 := by
  refine ⟨a*√t/16,by positivity,?_⟩
  rw [div_pow,mul_pow,sq_sqrt ht.le]
  field_simp
  linarith

variable [NeZero m]

theorem Supply.strip (h : Supply m) : StripEstimate m := by
  intro w _ t ht
  let a := min 1 (√t/8)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_left _ _
  have ha₂ : 4*a^2 ≤ t/16 := by
    have hj := pow_le_pow_left₀ ha.le (show a ≤ √t/8 from min_le_right _ _) 2
    rw [div_pow,sq_sqrt ht.le] at hj
    linarith
  obtain ⟨δ,hd,hd₂⟩ := tolerance ha ht
  obtain ⟨n,⟨d⟩⟩ := h δ hd
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  apply d.away ha ht le_rfl zero_le_one (le_refl 0) (strip_center hm)
  intro R _ S D ho hf hD x hp u hu g hg
  rw [add_zero] at hp
  obtain ⟨hz,_,hB,hC⟩ := d.cost_bounds R g x
  simp only [zero_mul,add_zero]
  exact d.strip ha ha' ht hd ha₂ hd₂ le_rfl ho hf hD hp hu hg hz hB hC

theorem Supply.plane (h : Supply m) : PlaneEstimate m := by
  intro w hw θ hθ
  obtain ⟨M,L,hM,hL,hreach⟩ := reach m hw (show 0 < θ/8 by positivity)
  let c := min 1 (min (1/L) (θ/(64*L^2)))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := min_le_left _ _
  have ha : 0 < c*L := mul_pos hc hL
  have ha' : c*L ≤ 1 := (le_div_iff₀ hL).mp ((min_le_right _ _).trans (min_le_left _ _))
  have ha₂ : 4*(c*L)^2 ≤ θ*c/16 := by
    have hb : c ≤ θ/(64*L^2) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hb) hc.le]
  obtain ⟨δ,hd,hd₂⟩ := tolerance ha (mul_pos hθ hc)
  obtain ⟨n,⟨d⟩⟩ := h δ hd
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  refine ⟨c,hc,hc',d.away ha (mul_pos hθ hc) hc.le hc' hM.le (plane_center hm) ?_⟩
  intro R _ S D ho hf hD x hp u hu g hg
  obtain ⟨hz,_,hB,_⟩ := d.cost_bounds R g x
  apply d.plane ha ha' hc.le (mul_pos hθ hc) hd ha₂ hd₂ hM le_rfl ho hf hD hp hu hg _ hz hB
  intro v hv
  have h₀ := hreach ho (le_add_of_nonneg_right d.size.le) d.small hp v hv (R := R)
  exact (mul_le_mul_of_nonneg_left h₀ hc.le).trans_eq (by ring)

omit [NeZero m] in
theorem stacks_of_tests {d : ℕ} (hd : 2 ≤ d)
    (hmono : SurfaceMono (d-1)) (hco : ParallelCoarea (d-1)) (ha : InballArea (d-1))
    (h : Supply (d-1)) : SmallMotion d := by
  let _ : NeZero (d-1) := ⟨by omega⟩
  exact stacks_of_models hd hmono hco ha h.strip h.plane

end Local

end DrumProof.Grid.Frequency
