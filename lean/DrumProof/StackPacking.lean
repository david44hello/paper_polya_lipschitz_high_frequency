-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Stacks
public import DrumProof.Subdivision
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

namespace Stack
variable {d : ℕ} {U : Set (E d)} {e : E d} {R : ℝ}

/-- Pull a full-measure set of heights back to the cylinder. Translating the whole
space in the axial direction avoids making a choice of transverse coordinates. -/
theorem good_heights (h : Stack U e R) :
    ∃ G : Set (E d), MeasurableSet G ∧ (∀ᵐ x, x ∈ G) ∧
      ∀ x ∈ G, Convex ℝ {y ∈ U | ⟪y,e⟫_ℝ = ⟪x,e⟫_ℝ} := by
  let B := {t : ℝ | ¬Convex ℝ {x ∈ U | ⟪x,e⟫_ℝ = t}}
  have hB : volume B = 0 := ae_iff.mp h.2.2.2
  let A := toMeasurable volume B
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hn : ∀ᵐ t : ℝ, t ∉ A := by
    rw [ae_iff]
    simpa [A] using (measure_toMeasurable (μ := volume) B).trans hB
  have hh : ∀ᵐ x : E d, ∀ᵐ t : ℝ, t + ⟪x,e⟫_ℝ ∉ A :=
    Eventually.of_forall fun x => (measurePreserving_add_right volume ⟪x,e⟫_ℝ).quasiMeasurePreserving.ae hn
  have hm : MeasurableSet {p : E d × ℝ | p.2 + ⟪p.1,e⟫_ℝ ∉ A} :=
    hA.compl.preimage (by fun_prop : Measurable (fun p : E d × ℝ => p.2 + ⟪p.1,e⟫_ℝ))
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm (p := fun x t => t + ⟪x,e⟫_ℝ ∉ A) hm).mp hh).exists
  refine ⟨{x | ⟪x,e⟫_ℝ ∉ A},hA.compl.preimage (by fun_prop : Measurable (fun x => ⟪x,e⟫_ℝ)),?_,?_⟩
  · filter_upwards [(measurePreserving_sub_right volume (t • e)).quasiMeasurePreserving.ae ht] with x hx
    change t + ⟪x - t • e,e⟫_ℝ ∉ A at hx
    rwa [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h.2.1,
      one_pow,mul_one,add_sub_cancel] at hx
  · intro x hx
    by_contra hn'
    exact hx (subset_toMeasurable volume B hn')

/-- If two points lie on one good fiber and are separated by a positive integral
number of steps, the step preceding the latter point still lies in U. -/
theorem prev_mem {x y p : E d} (hx : x ∈ U) (hy : y ∈ U)
    (hc : Convex ℝ {z ∈ U | ⟪z,e⟫_ℝ = ⟪x,e⟫_ℝ}) (hp : ⟪p,e⟫_ℝ = 0)
    {s : ℝ} (hs : 1 ≤ s) (heq : y = x + s • p) : y-p ∈ U := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hy' : ⟪y,e⟫_ℝ = ⟪x,e⟫_ℝ := by rw [heq,inner_add_left,real_inner_smul_left,hp,mul_zero,add_zero]
  have hb : 0 ≤ 1 - 1/s := sub_nonneg.mpr ((div_le_iff₀ hs').mpr (by simpa using hs))
  have hz := hc (show x ∈ {z ∈ U | ⟪z,e⟫_ℝ = ⟪x,e⟫_ℝ} from ⟨hx,rfl⟩)
    ⟨hy,hy'⟩ (show 0 ≤ 1/s by positivity) hb (by ring)
  have h : (1/s) • x + (1 - 1/s) • y = y-p := by
    rw [sub_smul,one_smul,← add_sub_assoc,add_comm ((1/s) • x),add_sub_assoc,
      ← smul_sub,show x-y = -(s • p) by rw [heq]; abel,smul_neg,smul_smul,
      one_div,inv_mul_cancel₀ hs'.ne',one_smul,sub_eq_add_neg]
  exact h ▸ hz.1

theorem disjoint_steps {G : Set (E d)} (hg : ∀ x ∈ G,
    Convex ℝ {y ∈ U | ⟪y,e⟫_ℝ = ⟪x,e⟫_ℝ}) {p : E d} (hp : ⟪p,e⟫_ℝ = 0)
    {i j : ℕ} (hij : i < j) :
    Disjoint (shift ((U \ shift U p) ∩ G) ((i:ℝ) • p))
      (shift ((U \ shift U p) ∩ G) ((j:ℝ) • p)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,⟨⟨hy,hny⟩,_⟩,rfl⟩ ⟨x,⟨⟨hx,_⟩,hgx⟩,he⟩
  have hs : 1 ≤ (j:ℝ) - i := by
    have hcast : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  change x + (j:ℝ) • p = y + (i:ℝ) • p at he
  have heq : y = x + ((j:ℝ) - i) • p := by rw [sub_smul,← add_sub_assoc,he,add_sub_cancel_right]
  exact hny ⟨y-p,prev_mem hx hy (hg x hgx) hp hs heq,sub_add_cancel y p⟩

theorem norm_lt (h : Stack U e R) {x : E d} (hx : x ∈ U) : ‖x‖ < R + 1 := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h.2.2.1 x hx
  have hh := norm_add_le (x - ⟪x,e⟫_ℝ • e) (⟪x,e⟫_ℝ • e)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos h₁,h.2.1,mul_one] at hh
  linarith

def container (d : ℕ) (R : ℝ) := Metric.ball (0 : E d) (R+2)

/-- The translates of the uncovered set are disjoint. They all fit in the enlarged
cylinder as long as the last shift is at most one. -/
theorem packed (h : Stack U e R) {p : E d} (hp : ⟪p,e⟫_ℝ = 0) (n : ℕ)
    (hn : ∀ i : ℕ, i < n → (i:ℝ) * ‖p‖ ≤ 1) :
    (n : ℝ) * vol (U \ shift U p) ≤ vol (container d R) := by
  obtain ⟨G,hG,hfull,hconv⟩ := h.good_heights
  let D := (U \ shift U p) ∩ G
  have hm : MeasurableSet D := by
    refine (h.1.1.measurableSet.diff ?_).inter hG
    rw [shift_preimage]
    exact h.1.1.measurableSet.preimage (measurable_id.add measurable_const)
  have hf : volume D ≠ ⊤ :=
    measure_ne_top_of_subset (fun x hx => hx.1.1) h.1.2.2
  have heq : volume.real D = vol (U \ shift U p) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hfull] with x hx
    simp [D,hx]
  let W := fun i : ℕ => shift D ((i:ℝ) • p)
  have hd : PairwiseDisjoint (↑(Finset.range n)) W := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hij|hij
    · exact disjoint_steps hconv hp hij
    · exact (disjoint_steps hconv hp hij).symm
  have hmeas (i : ℕ) : MeasurableSet (W i) := by
    unfold W
    rw [shift_preimage]
    exact hm.preimage (measurable_id.add measurable_const)
  have hs : (⋃ i ∈ Finset.range n, W i) ⊆ container d R := by
    intro x hx
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_iUnion₂.mp hx
    have ht := hn i (Finset.mem_range.mp hi)
    have hnorm := norm_add_le y ((i:ℝ) • p)
    rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg i)] at hnorm
    rw [container,Metric.mem_ball,dist_zero_right]
    change ‖y + (i:ℝ) • p‖ < _
    linarith [h.norm_lt hy.1.1]
  have hv : volume (container d R) ≠ ⊤ := measure_ball_lt_top.ne
  have ht := measureReal_mono hs hv
  rw [measureReal_biUnion_finset hd (fun i _ => hmeas i)
    (fun i _ => shift_finite hf _)] at ht
  have hh (i : ℕ) : volume.real (W i) = vol (U \ shift U p) := by
    unfold W
    rw [← heq,Measure.real,measure_shift]; rfl
  change _ ≤ volume.real (container d R)
  simpa only [hh,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using ht

theorem change_bound (h : Stack U e R) {q : E d} (hq : ⟪q,e⟫_ℝ = 0) (hb : ‖q‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    change U (r • q) ≤ 2 * vol (container d R) * r := by
  let n := ⌊1/r⌋₊ + 1
  have hp : 1/r ≤ (n:ℝ) := by
    unfold n
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hn : ∀ i : ℕ, i < n → (i:ℝ) * ‖r • q‖ ≤ 1 := by
    intro i hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,← mul_assoc]
    have hle : (i:ℝ) ≤ 1/r :=
      (Nat.cast_le.mpr (show i ≤ ⌊1/r⌋₊ by omega)).trans (Nat.floor_le (by positivity))
    exact (mul_le_of_le_one_right (by positivity) hb).trans ((le_div_iff₀ hr).mp hle)
  have hh := h.packed (p := r • q) (by rw [real_inner_smul_left,hq,mul_zero]) n hn
  have hD : vol (U \ shift U (r • q)) ≤ vol (container d R) * r := by
    apply (div_le_iff₀ hr).mp
    rw [div_eq_inv_mul, ← one_div]
    exact (mul_le_mul_of_nonneg_right hp (vol_nonneg _)).trans hh
  have hm : MeasurableSet (shift U (r • q)) := by
    rw [shift_preimage]
    exact h.1.1.measurableSet.preimage (measurable_id.add measurable_const)
  have he : vol (U \ shift U (r • q)) + overlap U q r = vol U :=
    measureReal_sdiff_add_inter hm h.1.2.2
  rw [change_eq_overlap h.1]
  linarith

end Stack
end DrumProof
