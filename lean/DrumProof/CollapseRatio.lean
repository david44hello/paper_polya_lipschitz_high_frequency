-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CollapseInputs

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory

set_option autoImplicit false

/-- A strict trace bound on every fiber gives a strict bound on the limiting ratio. -/
theorem limit_below {m q : ℕ} {z : ℝ} (h : LimitRatio m q z)
    (hgap : ∀ S : Set (E m), Body S → orderTrace q S < orderWeyl m q * vol S) :
    z < 1 := by
  obtain ⟨Y,S,hY,hS,hv,ht,he⟩ := h
  have hpos (f : E q → ℝ) (hi : IntegrableOn f Y) (hp : ∀ y ∈ Y, 0 < f y) :
      0 < ∫ y in Y, f y := by
    have hn : 0 ≤ᵐ[volume.restrict Y] f :=
      (ae_restrict_mem hY.1.measurableSet).mono fun y hy => (hp y hy).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
    exact (hY.1.measure_pos volume hY.2.1).trans_le
      (measure_mono fun y hy => ⟨(hp y hy).ne',hy⟩)
  have hw : 0 < orderWeyl m q := by
    obtain ⟨y,hy⟩ := hY.2.1
    have hn : 0 ≤ orderTrace q (S y) := by
      unfold orderTrace
      split
      · rw [halfMean,ite_eq_right (hS y hy).2.1.ne_empty]
        exact tsum_nonneg fun _ => Real.sqrt_nonneg _
      · exact tsum_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) _
    exact pos_of_mul_pos_left (hn.trans_lt (hgap _ (hS y hy))) (vol_nonneg _)
  have hd := mul_pos hw (hpos _ hv fun y hy => (hS y hy).drum.vol_pos)
  apply (mul_lt_mul_iff_left₀ hd).mp
  rw [one_mul,← he]
  have hi := Integrable.const_mul hv (orderWeyl m q)
  have hg := hpos _ (hi.sub ht) fun y hy => sub_pos.mpr (hgap _ (hS y hy))
  rw [integral_sub' hi ht,integral_const_mul] at hg
  exact sub_pos.mp hg

/-- In codimension one the dimension restriction leaves only planar fibers. -/
theorem ratio_exclusion {m d : ℕ} {z : ℝ} (hd : 3 ≤ d) (hm : 1 ≤ m) (hu : m < d)
    (h : LimitRatio m (d-m) z) (hw : Slice.TangWang) (hh : HigherOrder)
    (hs : m+1 = d → d = 3) : z < 1 := by
  apply limit_below h
  by_cases hq : 2 ≤ d-m
  · exact hh m (d-m) hm hq
  have hd3 := hs (by omega)
  have hm2 : m = 2 := by omega
  subst d m
  intro S hS
  change orderTrace 1 S < orderWeyl 2 1 * vol S
  simpa [orderTrace,orderWeyl] using Slice.strict_half hm hS.drum
    (Slice.plane_count hw hS.1 hS.2.2.1 hS.2.2.2) (show (0 : ℝ) < 1 from one_pos)

end DrumProof.LongSlab
