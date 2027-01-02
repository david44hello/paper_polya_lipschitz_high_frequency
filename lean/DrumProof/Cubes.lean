-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Frame
public import DrumProof.Boxes
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid
variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ}
open MeasureTheory

theorem cube_open (H : ℝ) (j : Index d) : IsOpen (cube H j) := by
  rw [cube,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)

theorem cube_measure (H : ℝ) (j : Index d) :
    volume (cube H j) = ENNReal.ofReal H ^ (d-1) := by
  let I := fun i => Ioo (H * j i) (H * (j i + 1))
  have hi : MeasurableSet (Set.pi univ I) :=
    MeasurableSet.pi (Set.countable_univ) (fun i _ => measurableSet_Ioo)
  have he : cube H j = WithLp.ofLp ⁻¹' (Set.pi univ I) := by
    ext x
    simp [cube,I,Set.mem_pi]
  rw [he,(PiLp.volume_preserving_ofLp (Fin (d-1))).measure_preimage hi.nullMeasurableSet,
    volume_pi_pi]
  have hm (i) : volume (I i) = ENNReal.ofReal H := by
    unfold I
    rw [Real.volume_Ioo,show H * (j i + 1) - H * j i = H by ring]
  simp [hm]

theorem cube_vol (hH : 0 < H) (j : Index d) : vol (cube H j) = H^(d-1) := by
  rw [vol,cube_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal hH.le]

theorem cube_finite (H : ℝ) (j : Index d) : volume (cube H j) ≠ ⊤ := by
  rw [cube_measure]; finiteness

theorem cube_disjoint (hH : 0 < H) {i j : Index d} (h : i ≠ j) :
    Disjoint (cube H i) (cube H j) := by
  refine Set.disjoint_left.mpr fun x hi hj => h ?_
  ext k
  have h₁ := (mul_lt_mul_iff_right₀ hH).mp ((hi k).1.trans (hj k).2)
  have h₂ := (mul_lt_mul_iff_right₀ hH).mp ((hj k).1.trans (hi k).2)
  have ha : i k < j k + 1 := by exact_mod_cast h₁
  have hb : j k < i k + 1 := by exact_mod_cast h₂
  omega

theorem cube_diff {j : Index d} {x y : E (d-1)} (hx : x ∈ cube H j) (hy : y ∈ cube H j) :
    ∀ i, |x i - y i| < H := by
  intro i
  rw [abs_lt]
  constructor <;> linarith [(hx i).1,(hx i).2,(hy i).1,(hy i).2]

theorem occupied_open (hU : IsOpen U) (f : Frame e) (H : ℝ) (j : Index d) (t : ℝ) :
    IsOpen {y ∈ cube H j | t • e + f.trans y ∈ U} :=
  (cube_open _ _).inter (hU.preimage (continuous_const.add f.trans.continuous))

theorem active_open (hU : IsOpen U) (f : Frame e) (hH : 0 < H) (ha : 0 < α) (j : Index d) :
    IsOpen (active U f H α j) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  let S := fun s : ℝ => {y ∈ cube H j | s • e + f.trans y ∈ U}
  have hf (s) : volume (S s) ≠ ⊤ :=
    measure_ne_top_of_subset (show S s ⊆ cube H j from fun _ h => h.1) (cube_finite H j)
  have hm : ENNReal.ofReal (α*H^(d-1)) < volume (S t) :=
    (ENNReal.ofReal_lt_iff_lt_toReal (show 0 ≤ α*H^(d-1) by positivity) (hf t)).mpr ht
  obtain ⟨K,hK,hc,hv⟩ := (occupied_open hU f H j t).measurableSet.exists_lt_isCompact hm
  have hs : ({t} : Set ℝ) ×ˢ K ⊆ f.point ⁻¹' U := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    change s = t at hs
    subst s
    exact (hK hy).2
  obtain ⟨P,Q,hP,_,htP,hKQ,hPQ⟩ :=
    generalized_tube_lemma isCompact_singleton hc (hU.preimage f.continuous_point) hs
  refine mem_of_superset (hP.mem_nhds (htP rfl)) ?_
  intro s hs
  have hsub : K ⊆ S s := fun y hy => ⟨(hK hy).1,hPQ (show (s,y) ∈ P ×ˢ Q from ⟨hs,hKQ hy⟩)⟩
  exact (ENNReal.ofReal_lt_iff_lt_toReal (show 0 ≤ α*H^(d-1) by positivity) (hf s)).mp (hv.trans_le (measure_mono hsub))

end Grid
end DrumProof
