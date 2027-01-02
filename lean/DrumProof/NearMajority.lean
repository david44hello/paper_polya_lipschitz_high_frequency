-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GridIntegral
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {H : ℝ} {j : Index d}
    {y w : E (d-1)} {t : ℝ}

private theorem near_cube_shift (hw : w ∈ cube H j) (hd : dist y w < 4)
    {q : E (d-1)} (hq : y-q ∈ cube H j) : q ∈ shifts (d-1) (H+4) := by
  intro i
  have h₁ := (PiLp.dist_apply_le y w i).trans_lt hd
  have h₂ : dist (w i) ((y-q) i) < H := by
    rw [Real.dist_eq]
    exact cube_diff hw hq i
  have h := (dist_triangle (y i) (w i) ((y-q) i)).trans_lt (add_lt_add h₁ h₂)
  simpa [Real.dist_eq, add_comm H 4] using h

/-- Outside the section, a nearby majority cube supplies many shifts into it. -/
theorem near_majority (ho : IsOpen F) (hh : 0 < H) (hw : w ∈ cube H j)
    (hd : dist y w < 4) (hy : y ∉ sectionAt F f t) (hj : t ∈ active F f H (1/2) j) :
    ENNReal.ofReal (1/2 * H^(d-1)) ≤ volume {q | ((t,y),q) ∈ disagreements F f (H+4)} := by
  let S := {x ∈ cube H j | x ∈ sectionAt F f t}
  have hm : MeasurableSet S := (occupied_open ho f H j t).measurableSet
  have hf : volume S ≠ ⊤ :=
    measure_ne_top_of_subset (show S ⊆ cube H j from fun _ hx => hx.1) (cube_finite _ _)
  have hs : 1/2 * H^(d-1) < (volume S).toReal := hj
  have he := ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hf).mpr hs).le
  have hp := Measure.measurePreserving_sub_left (volume : Measure (E (d-1))) y
  rw [← hp.measure_preimage hm.nullMeasurableSet] at he
  refine he.trans (measure_mono ?_)
  intro q hq
  change y-q ∈ S at hq
  exact ⟨near_cube_shift hw hd hq.1, .inr ⟨hq.2,hy⟩⟩

/-- Inside the section, a nearby inactive cube supplies many shifts out of it. -/
theorem near_minority (ho : IsOpen F) (hh : 0 < H) (hw : w ∈ cube H j)
    (hd : dist y w < 4) (hy : y ∈ sectionAt F f t) (hj : t ∉ active F f H (1/2) j) :
    ENNReal.ofReal (1/2 * H^(d-1)) ≤ volume {q | ((t,y),q) ∈ disagreements F f (H+4)} := by
  let S := {x ∈ cube H j | x ∈ sectionAt F f t}
  have hm : MeasurableSet S := (occupied_open ho f H j t).measurableSet
  have hu : vol S ≤ 1/2 * H^(d-1) := le_of_not_gt hj
  have hs : 1/2 * H^(d-1) ≤ volume.real (cube H j \ S) := by
    rw [measureReal_sdiff (show S ⊆ cube H j from fun _ hx => hx.1) hm (cube_finite _ _)]
    change _ ≤ vol (cube H j) - vol S
    rw [cube_vol hh]
    linarith only [hu]
  have he : ENNReal.ofReal (1/2 * H^(d-1)) ≤ volume (cube H j \ S) :=
    (ENNReal.ofReal_le_ofReal hs).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top_of_subset sdiff_subset (cube_finite _ _)))
  have hp := Measure.measurePreserving_sub_left (volume : Measure (E (d-1))) y
  rw [← hp.measure_preimage ((cube_open H j).measurableSet.diff hm).nullMeasurableSet] at he
  refine he.trans (measure_mono ?_)
  intro q hq
  change y-q ∈ cube H j \ S at hq
  exact ⟨near_cube_shift hw hd hq.1, .inl ⟨hy,fun ht => hq.2 ⟨hq.1,ht⟩⟩⟩

end DrumProof.Grid
