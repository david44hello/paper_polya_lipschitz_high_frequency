-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric
open scoped InnerProductSpace

set_option autoImplicit false

namespace Flat

variable {m : ℕ} {S : Set (E m)} {H η ρ : ℝ} {x y v : E m}

/-- Keep the separating point as the base point of the supporting half-space. -/
private theorem outside_normal (ho : IsOpen S) (hc : Convex ℝ S) (hz : Zone S H x)
    (hy : y ∈ ball x H) (hyS : y ∉ S) :
    ∃ u, Near S x H u ∧ ∀ z ∈ S, ⟪z-y,u⟫_ℝ ≤ 0 := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc ho hyS
  let w := (InnerProductSpace.toDual ℝ (E m)).symm f
  have hw (z : E m) : ⟪w,z⟫_ℝ = f z := InnerProductSpace.toDual_symm_apply
  have hs (z) (h : z ∈ S) : ⟪z-y,w⟫_ℝ < 0 := by
    rw [real_inner_comm,hw,map_sub]
    exact sub_neg.mpr (hf z h)
  have hn : w ≠ 0 := by
    obtain ⟨z,hzS,_⟩ := hz
    intro he
    simpa [he] using hs z hzS
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hsep (z) (h : z ∈ S) : ⟪z-y,‖w‖⁻¹ • w⟫_ℝ ≤ 0 := by
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hs z h).le
  exact ⟨_,⟨hu,y,mem_ball.mp hy,hsep⟩,hsep⟩

private theorem projection_mem (hv : ‖v‖ = 1) (hy : y ∈ ball x H) :
    ⟪y-x,v⟫_ℝ ∈ Icc (-H) H := by
  apply abs_le.mp
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hv,mul_one,← dist_eq_norm]
  exact (mem_ball.mp hy).le

/-- Moving the normal by less than η changes the separation inequality by
at most 2*H*η on the ball. -/
private theorem projection_le {z u : E m} (hη : 0 < η) (ht : 2*H*η ≤ ρ)
    (hy : y ∈ ball x H) (hz : z ∈ ball x H) (hu : ⟪z-y,u⟫_ℝ ≤ 0)
    (hd : dist v u < η) : ⟪z-x,v⟫_ℝ ≤ ⟪y-x,v⟫_ℝ + ρ := by
  have hzy : dist z y ≤ 2*H := by
    rw [two_mul]
    exact (dist_triangle z x y).trans (add_le_add (mem_ball.mp hz).le (mem_ball_comm.mp hy).le)
  have he : ⟪z-y,v-u⟫_ℝ ≤ ρ := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [← dist_eq_norm,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg hzy hd.le dist_nonneg hη.le).trans ht
  rw [inner_sub_right] at he
  rw [add_comm,← sub_le_iff_le_add,← inner_sub_left,sub_sub_sub_cancel_right]
  exact (sub_le_iff_le_add.mp he).trans (add_le_of_nonpos_right hu)

/-- The infimum and supremum of the projection give the two faces.
At each exterior point, compare its normal with both orientations. -/
private theorem local_bounds (hm : 1 ≤ m) (ho : IsOpen S) (hc : Convex ℝ S)
    (hH : 0 < H) (hη : 0 < η) (ht : 2*H*η ≤ ρ) (hz : Zone S H x) :
    ∃ (v : E m) (l b : ℝ), ‖v‖ = 1 ∧ l ≤ b ∧ ∀ y ∈ ball x H,
      (y ∈ S → ⟪y-x,v⟫_ℝ ∈ Icc l b) ∧
      (y ∉ S → ∃ u, Near S x H v ∧ Near S x H u ∧
        (dist v u < η → b-ρ ≤ ⟪y-x,v⟫_ℝ) ∧
        (dist v (-u) < η → ⟪y-x,v⟫_ℝ ≤ l+ρ)) := by
  by_cases hfull : ball x H ⊆ S
  · let v : E m := EuclideanSpace.single ⟨0,hm⟩ 1
    have hv : ‖v‖ = 1 := by simp [v]
    exact ⟨v,-H,H,hv,neg_le_self hH.le,fun y hy =>
      ⟨fun _ => projection_mem hv hy,fun h => (h (hfull hy)).elim⟩⟩
  obtain ⟨p,hp,hpS⟩ := Set.not_subset.mp hfull
  obtain ⟨v,hv,_⟩ := outside_normal ho hc hz hp hpS
  let A := (fun z : E m => ⟪z-x,v⟫_ℝ) '' (ball x H ∩ S)
  have ha : A.Nonempty := by
    obtain ⟨z,hzS,hz⟩ := hz
    exact ⟨_,z,⟨mem_ball.mpr hz,hzS⟩,rfl⟩
  have hab : A ⊆ Icc (-H) H := by
    rintro _ ⟨z,⟨hzb,_⟩,rfl⟩
    exact projection_mem hv.1 hzb
  have hl := bddBelow_Icc.mono hab
  have hb := bddAbove_Icc.mono hab
  refine ⟨v,sInf A,sSup A,hv.1,csInf_le_csSup ha hl hb,?_⟩
  intro y hy
  constructor
  · intro hyS
    have hmem : ⟪y-x,v⟫_ℝ ∈ A := ⟨y,⟨hy,hyS⟩,rfl⟩
    exact ⟨csInf_le hl hmem,le_csSup hb hmem⟩
  intro hyS
  obtain ⟨u,hu,hsep⟩ := outside_normal ho hc hz hy hyS
  refine ⟨u,hv,hu,?_,?_⟩
  · intro hd
    apply sub_le_iff_le_add.mpr
    apply csSup_le ha
    rintro _ ⟨z,⟨hzb,hzS⟩,rfl⟩
    exact projection_le hη ht hy hzb (hsep z hzS) hd
  · intro hd
    apply sub_le_iff_le_add.mp
    apply le_csInf ha
    rintro _ ⟨z,⟨hzb,hzS⟩,rfl⟩
    have hd' : dist (-v) u < η := by rwa [← dist_neg_neg,neg_neg]
    have he := projection_le hη ht hy hzb (hsep z hzS) hd'
    rw [inner_neg_right,inner_neg_right] at he
    linarith only [he]

/-- In the absence of a crossing, the nearby normals lie close to one
of the two orientations of a common axis. -/
theorem strip {m : ℕ} (hm : 1 ≤ m) {S : Set (E m)} {H η ρ : ℝ} {x : E m}
    (ho : IsOpen S) (hc : Convex ℝ S) (hH : 0 < H) (hη : 0 < η) (ht : 2*H*η ≤ ρ)
    (hz : Zone S H x) (h : ¬ Cross S H η x) : Strip S H ρ x := by
  obtain ⟨v,l,b,hv,hl,hb⟩ := local_bounds hm ho hc hH hη ht hz
  refine ⟨v,l,b,hv,hl,fun y hy => ⟨(hb y hy).1,?_⟩⟩
  intro hyS
  obtain ⟨u,hv',hu,hr,hl'⟩ := (hb y hy).2 hyS
  rcases lt_or_ge (dist v u) η with hd | hd
  · exact Or.inr (hr hd)
  exact Or.inl (hl' (lt_of_not_ge fun hd' => h ⟨v,u,hv',hu,hd,hd'⟩))

/-- When all nearby normals are close, the upper face alone suffices. -/
theorem plane {m : ℕ} (hm : 1 ≤ m) {S : Set (E m)} {H η ρ : ℝ} {x : E m}
    (ho : IsOpen S) (hc : Convex ℝ S) (hH : 0 < H) (hη : 0 < η) (ht : 2*H*η ≤ ρ)
    (hz : Zone S H x) (h : ∀ v u, Near S x H v → Near S x H u → dist v u < η) :
    Plane S H ρ x := by
  obtain ⟨v,_,b,hv,_,hb⟩ := local_bounds hm ho hc hH hη ht hz
  refine ⟨v,b,hv,fun y hy => ⟨fun hyS => ((hb y hy).1 hyS).2,?_⟩⟩
  intro hyS
  obtain ⟨u,hv',hu,hr,_⟩ := (hb y hy).2 hyS
  exact hr (h v u hv' hu)

end Flat

end DrumProof.Grid.Frequency
