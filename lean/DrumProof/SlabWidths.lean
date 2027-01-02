-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set Metric Grid

/-- The height interval is at least as long as the inradius. -/
theorem height_lower {d : ℕ} {e : E d} {U : Set (E d)} {l u : ℝ}
    (hU : Body U) (he : ‖e‖ = 1) (f : Frame e) (heq : heights U f = Ioo l u) :
    inradius U ≤ u-l := by
  obtain ⟨p,hp⟩ := hU.2.1
  obtain ⟨⟨t,y⟩,rfl⟩ := f.point_surjective he p
  have ht : t ∈ Ioo l u := by rw [← heq]; exact ⟨y,hp⟩
  refine csSup_le ⟨0,le_rfl,0,by simp⟩ ?_
  rintro r ⟨_,z,hz⟩
  obtain ⟨⟨c,w⟩,rfl⟩ := f.point_surjective he z
  apply le_of_not_gt
  intro hr
  have hc : c ∈ Ioo l u := by
    rw [← heq]
    exact ⟨w,hz (mem_ball_self ((sub_pos.mpr (ht.1.trans ht.2)).trans hr))⟩
  have hu : u ∈ heights U f := by
    refine ⟨w,?_⟩
    change f.point (u,w) ∈ U
    apply hz
    rw [mem_ball,Frame.point,Frame.point,dist_add_right,dist_eq_norm,← sub_smul,
      norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hc.2)]
    exact (sub_le_sub_left hc.1.le u).trans_lt hr
  rw [heq] at hu
  exact (lt_irrefl u) hu.2

/-- Divide the height interval into equal slabs of width between H and 2H. -/
theorem slab_widths {l u H : ℝ} (hH : 0 < H) (hu : H ≤ u-l) :
    ∃ (n : ℕ) (a : ℕ → ℝ), a 0 = l ∧ a n = u ∧
      ∀ i < n, H ≤ a (i+1)-a i ∧ a (i+1)-a i ≤ 2*H := by
  let n := ⌊(u-l)/H⌋₊
  have hratio : 1 ≤ (u-l)/H := (one_le_div hH).mpr hu
  have hn : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr ((Nat.one_le_floor_iff _).mpr hratio)
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  let w := (u-l)/n
  have hw₁ : H ≤ w := (le_div_iff₀' hn').mpr
    ((le_div_iff₀ hH).mp (Nat.floor_le (zero_le_one.trans hratio)))
  have hw₂ : w ≤ 2*H := by
    rw [div_le_iff₀ hn',mul_right_comm,← div_le_iff₀ hH,two_mul]
    exact (Nat.lt_floor_add_one _).le.trans (add_le_add le_rfl hn)
  let a (i : ℕ) := l + i*w
  refine ⟨n,a,by simp [a],?_,?_⟩
  · unfold a w
    rw [mul_div_cancel₀ _ hn'.ne',add_comm,sub_add_cancel]
  · intro i _
    unfold a
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,add_sub_cancel_left]
    exact ⟨hw₁,hw₂⟩

end DrumProof.LongSlab
