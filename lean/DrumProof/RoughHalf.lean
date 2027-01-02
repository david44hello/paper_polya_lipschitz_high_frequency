-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace symmDiff

set_option autoImplicit false

private theorem halfspace_ball {m : ℕ} {v : E m} (hv : ‖v‖ = 1) (z y : E m) (r : ℝ) :
    (⟪y-z,v⟫_ℝ ≤ -r → ball y r ⊆ halfspace z v) ∧
    (r ≤ ⟪y-z,v⟫_ℝ → ball y r ⊆ (halfspace z v)ᶜ) := by
  have proj (p q : E m) : ⟪p-z,v⟫_ℝ - ⟪q-z,v⟫_ℝ ≤ dist p q := by
    rw [← inner_sub_left,sub_sub_sub_cancel_right]
    simpa only [hv,mul_one,dist_eq_norm] using real_inner_le_norm (p-q) v
  constructor
  · intro hy p hp
    change ⟪p-z,v⟫_ℝ < 0
    linarith only [hy,proj p y,mem_ball.mp hp]
  intro hy p hp
  change ¬ ⟪p-z,v⟫_ℝ < 0
  linarith only [hy,proj y p,dist_comm y p,mem_ball.mp hp]

private theorem half_lt_of_cover {m : ℕ} {A D : Set (E m)} {r : ℝ} (y : E m)
    (ha : volume A ≠ ⊤) (hd : volume D ≠ ⊤) (he : vol D < vol (ball (0 : E m) r)/2)
    (hc : ball y r ⊆ A ∪ D) : vol (ball (0 : E m) r)/2 < vol A := by
  have h : vol (ball (0 : E m) r) ≤ vol A + vol D := calc
    _ = vol (ball y r) := (Measure.addHaar_real_ball_center volume y r).symm
    _ ≤ _ := (measureReal_mono hc (measure_union_ne_top ha hd)).trans (measureReal_union_le _ _)
  linarith only [h,he]

/-- Away from the strip of width twice the averaging radius, the majority
test agrees with the approximating half-space. -/
theorem plane_of_regular {m : ℕ} {F : Set (E m)} {s H : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    {z x : E m} (hz : regular F (4*H+4) (vol (ball (0 : E m) s)/2) z)
    (h : dist z x ≤ 2*H+2) :
    Flat.Plane (majority F s) (2*H) (2*s) x := by
  obtain ⟨v,hv,he⟩ := hz
  have hd : volume (ball z (4*H+4) ∩ (F ∆ halfspace z v)) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  refine ⟨v,⟪z-x,v⟫_ℝ+s,hv,?_⟩
  intro y hy
  have hsub : ball y s ⊆ ball z (4*H+4) := by
    refine (ball_subset_ball (le_add_of_nonneg_right hs.le)).trans (ball_subset_ball' ?_)
    linarith only [hs',h,mem_ball.mp hy,dist_triangle_right y z x]
  have hproj : ⟪y-z,v⟫_ℝ = ⟪y-x,v⟫_ℝ - ⟪z-x,v⟫_ℝ := by
    rw [← inner_sub_left,sub_sub_sub_cancel_right]
  obtain ⟨hin,hout⟩ := halfspace_ball hv z y s
  constructor
  · intro hmaj
    by_contra! hgt
    have hside := hout (by linarith only [hproj,hgt])
    have hc : ball y s ∩ F ⊆ ball z (4*H+4) ∩ (F ∆ halfspace z v) :=
      fun _ hp => ⟨hsub hp.1,Or.inl ⟨hp.2,hside hp.1⟩⟩
    exact (measureReal_mono hc hd).not_gt (he.trans hmaj)
  intro hmaj
  by_contra! hlt
  have hside := hin (by linarith only [hproj,hlt])
  apply hmaj
  refine half_lt_of_cover y (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
    hd he ?_
  intro p hp
  by_cases hpF : p ∈ F
  · exact Or.inl ⟨hp,hpF⟩
  exact Or.inr ⟨hsub hp,Or.inr ⟨hside hp,hpF⟩⟩

/-- Two quarter-balls on opposite sides of the plane give a lower bound
for both portions of the unit ball. -/
theorem mix_of_regular {m : ℕ} {F : Set (E m)} {R a : ℝ} (hr : 2 ≤ R)
    (ha : a ≤ vol (ball (0 : E m) (1/4))/2) {z : E m} (hz : regular F R a z) :
    vol (ball (0 : E m) (1/4))/2 ≤ min (vol (ball z 1 ∩ F)) (vol (ball z 1 \ F)) := by
  obtain ⟨v,hv,he⟩ := hz
  have hd : volume (ball z R ∩ (F ∆ halfspace z v)) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have hsub : ball z 1 ⊆ ball z R := ball_subset_ball (by linarith only [hr])
  let d := (1/2 : ℝ) • v
  have hn : ‖d‖ = 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num),hv,mul_one]
  have hvd : ⟪d,v⟫_ℝ = 1/2 := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  apply le_min
  · have hb : ball (z-d) (1/4) ⊆ ball z 1 := by
      apply ball_subset_ball'
      rw [dist_comm,dist_eq_norm,sub_sub_cancel,hn]
      norm_num
    have hin := (halfspace_ball hv z (z-d) (1/4)).1 (by
      rw [sub_right_comm,sub_self,zero_sub,inner_neg_left,hvd]
      norm_num)
    refine (half_lt_of_cover (z-d) (measure_ne_top_of_subset inter_subset_left
      measure_ball_lt_top.ne) hd (he.trans_le ha) ?_).le
    intro p hp
    by_cases hpF : p ∈ F
    · exact Or.inl ⟨hb hp,hpF⟩
    exact Or.inr ⟨hsub (hb hp),Or.inr ⟨hin hp,hpF⟩⟩
  have hb : ball (z+d) (1/4) ⊆ ball z 1 := by
    apply ball_subset_ball'
    rw [dist_eq_norm,add_sub_cancel_left,hn]
    norm_num
  have hout := (halfspace_ball hv z (z+d) (1/4)).2 (by
    rw [add_sub_cancel_left,hvd]
    norm_num)
  refine (half_lt_of_cover (z+d) (measure_ne_top_of_subset sdiff_subset
    measure_ball_lt_top.ne) hd (he.trans_le ha) ?_).le
  intro p hp
  by_cases hpF : p ∈ F
  · exact Or.inr ⟨hsub (hb hp),Or.inl ⟨hpF,hout hp⟩⟩
  exact Or.inl ⟨hb hp,hpF⟩

end DrumProof.Grid.Frequency.Rough
