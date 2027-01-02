-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Rows
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

namespace Grid
variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}

theorem line_cell_ae (hH : 0 < H) : ∀ᵐ t : ℝ, ∃ j : ℤ, H*j < t ∧ t < H*(j+1) := by
  have h : ∀ᵐ t : ℝ, ∀ j : ℤ, t ≠ H*j := ae_all_iff.mpr fun j => by
    rw [ae_iff]
    simp
  filter_upwards [h] with t ht
  let j := ⌊t/H⌋
  refine ⟨j,lt_of_le_of_ne ?_ (ht j).symm,?_⟩
  · exact (le_div_iff₀' hH).mp (Int.floor_le _)
  · exact (div_lt_iff₀' hH).mp (Int.lt_floor_add_one _)

theorem cube_ae (d : ℕ) (hH : 0 < H) :
    ∀ᵐ y : E (d-1), ∃ j : Index d, y ∈ cube H j := by
  have h (i : Fin (d-1)) : ∀ᵐ y : E (d-1), ∃ j : ℤ, H*j < y i ∧ y i < H*(j+1) :=
    (PiLp.volume_preserving_ofLp (Fin (d-1))).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin (d-1) => (volume : Measure ℝ)) i).ae
        (line_cell_ae hH))
  filter_upwards [ae_all_iff.mpr h] with y hy
  choose j hj using hy
  exact ⟨j,hj⟩

def shifts (m : ℕ) (H : ℝ) : Set (E m) := {q | ∀ i, |q i| < H}

theorem shifts_open (m : ℕ) (H : ℝ) : IsOpen (shifts m H) := by
  rw [shifts,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const

theorem shifts_norm {m : ℕ} {q : E m} (hq : q ∈ shifts m H) :
    ‖q‖ ≤ m*H := by
  calc
    _ = ‖∑ i, q i • EuclideanSpace.single i (1:ℝ)‖ := by
      simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
        congrArg (fun w : E m => ‖w‖) ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr q).symm
    _ ≤ ∑ i : Fin m, ‖q i • EuclideanSpace.single i (1:ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, H := Finset.sum_le_sum fun i _ => by simpa [norm_smul] using (hq i).le
    _ = _ := by simp

theorem shifts_finite (m : ℕ) (H : ℝ) : volume (shifts m H) ≠ ⊤ := by
  refine measure_ne_top_of_subset (s := Metric.closedBall 0 (m*H)) ?_ measure_closedBall_lt_top.ne
  exact fun q hq => by simpa [Metric.mem_closedBall] using shifts_norm hq

def disagreements (U : Set (E d)) {e : E d} (f : Frame e) (H : ℝ) :
    Set (ProductSpace d × E (d-1)) :=
  {z | z.2 ∈ shifts (d-1) H ∧
    z.1 ∈ ((f.point ⁻¹' U) ∆ ((fun x : ProductSpace d => f.point (x.1,x.2-z.2)) ⁻¹' U))}

theorem disagreements_measurable (hU : IsOpen U) (f : Frame e) (H : ℝ) :
    MeasurableSet (disagreements U f H) := by
  have h₁ := (hU.preimage (f.continuous_point.comp
    (continuous_fst (X := ProductSpace d) (Y := E (d-1))))).measurableSet
  have h₂ : MeasurableSet {z : ProductSpace d × E (d-1) |
      f.point (z.1.1,z.1.2-z.2) ∈ U} :=
    (hU.preimage (f.continuous_point.comp (by fun_prop :
      Continuous (fun z : ProductSpace d × E (d-1) => (z.1.1,z.1.2-z.2))))).measurableSet
  exact ((shifts_open _ H).measurableSet.preimage measurable_snd).inter (h₁.symmDiff h₂)

theorem marked_mem {j : Index d} {y : E (d-1)} {t : ℝ} (hH : 0 < H) (hy : y ∈ cube H j) :
    (t,y) ∈ marked U f H α ↔ t ∈ active U f H α j := by
  constructor
  · intro h
    obtain ⟨i,hx,hi⟩ := mem_iUnion.mp h
    have hij : i = j := by_contra fun hn => Set.disjoint_left.mp (cube_disjoint hH hn) hi hy
    rwa [← hij]
  · exact fun h => mem_iUnion.mpr ⟨j,h,hy⟩

/-- Any disagreement with the occupancy label forces many transverse translations
to change membership at the same point. -/
theorem disagree_lower (hU : IsOpen U) (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2)
    {j : Index d} {y : E (d-1)} {t : ℝ} (hy : y ∈ cube H j)
    (h : (t,y) ∈ ((f.point ⁻¹' U) ∆ marked U f H α)) :
    ENNReal.ofReal (α * H^(d-1)) ≤ volume {q | ((t,y),q) ∈ disagreements U f H} := by
  let S := {w ∈ cube H j | t • e + f.trans w ∈ U}
  have hm : MeasurableSet S := (occupied_open hU f H j t).measurableSet
  have hf : volume S ≠ ⊤ :=
    measure_ne_top_of_subset (show S ⊆ cube H j from fun _ hw => hw.1) (cube_finite _ _)
  have hl : 0 ≤ α*H^(d-1) := by positivity
  have hp := Measure.measurePreserving_sub_left (volume : Measure (E (d-1))) y
  rcases h with ⟨hin,hout⟩|⟨hin,hout⟩
  · have hu : vol S ≤ α*H^(d-1) := le_of_not_gt fun ht => hout ((marked_mem hH hy).mpr ht)
    have hs : α * H^(d-1) ≤ volume.real (cube H j \ S) := by
      rw [measureReal_sdiff (show S ⊆ cube H j from fun _ hw => hw.1) hm (cube_finite _ _)]
      change _ ≤ vol (cube H j) - vol S
      rw [cube_vol hH]
      linarith only [hu,mul_le_mul_of_nonneg_right ha' (show 0 ≤ H^(d-1) by positivity)]
    have he : ENNReal.ofReal (α * H^(d-1)) ≤ volume (cube H j \ S) :=
      (ENNReal.ofReal_le_ofReal hs).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top_of_subset sdiff_subset (cube_finite _ _)))
    rw [← hp.measure_preimage ((cube_open H j).measurableSet.diff hm).nullMeasurableSet] at he
    refine he.trans (measure_mono ?_)
    intro q hq
    change y-q ∈ cube H j \ S at hq
    have hb : q ∈ shifts (d-1) H := by
      intro i
      simpa using cube_diff hy hq.1 i
    exact ⟨hb,.inl ⟨hin,fun ht => hq.2 ⟨hq.1,ht⟩⟩⟩
  · have hm' : α * H^(d-1) < (volume S).toReal := (marked_mem hH hy).mp hin
    have he := ((ENNReal.ofReal_lt_iff_lt_toReal hl hf).mpr hm').le
    rw [← hp.measure_preimage hm.nullMeasurableSet] at he
    refine he.trans (measure_mono ?_)
    intro q hq
    change y-q ∈ S at hq
    have hb : q ∈ shifts (d-1) H := by
      intro i
      simpa using cube_diff hy hq.1 i
    exact ⟨hb,.inr ⟨hq.2,hout⟩⟩

end Grid
end DrumProof
