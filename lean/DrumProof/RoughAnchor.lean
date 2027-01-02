-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric
open scoped InnerProductSpace

set_option autoImplicit false

namespace Rough

/-- Moving along the normal at a flat frontier point gives an interior
ball and a nearby exterior ball within the same window. -/
theorem anchor {m : ℕ} {K : Set (E m)} (ho : IsOpen K) {w : ℝ} (hw : 32 ≤ w)
    {x : E m} (hx : x ∈ frontier K) (hp : Flat.Plane K (4*w) 1 x) :
    ∃ y : E m, dist y x ≤ w ∧ ball y (w/4) ⊆ K ∧
      ∃ z : E m, ball z (w/8) ⊆ ball y w \ K := by
  obtain ⟨v,b,hv,hplane⟩ := hp
  have proj (p q : E m) : ⟪p,v⟫_ℝ - ⟪q,v⟫_ℝ ≤ dist p q := by
    simpa only [inner_sub_left,hv,mul_one,← dist_eq_norm] using real_inner_le_norm (p-q) v
  rw [ho.frontier_eq] at hx
  have hH : 0 < 4*w := by linarith only [hw]
  have hb₀ : 0 ≤ b := by
    by_contra! hneg
    obtain ⟨p,hpK,hd⟩ := Metric.mem_closure_iff.mp hx.1 (min (4*w) (-b))
      (lt_min hH (neg_pos.mpr hneg))
    obtain ⟨hdx,hdb⟩ := lt_min_iff.mp hd
    have hle := (hplane p (mem_ball.mpr ((dist_comm p x).trans_lt hdx))).1 hpK
    rw [inner_sub_left] at hle
    linarith only [proj x p,hdb,hle]
  have hb₁ : b ≤ 1 := by
    have hle := (hplane x (mem_ball_self hH)).2 hx.2
    rw [sub_self,inner_zero_left] at hle
    linarith only [hle]
  have normal (t : ℝ) : ⟪t • v,v⟫_ℝ = t := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  let y := x - (w/2) • v
  let z := x + (w/4) • v
  have hy : dist y x = w/2 := by
    unfold y
    rw [dist_comm,dist_eq_norm,sub_sub_cancel,norm_smul,
      Real.norm_of_nonneg (by linarith only [hw]),hv,mul_one]
  have hz : dist z x = w/4 := by
    unfold z
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (by linarith only [hw]),hv,mul_one]
  refine ⟨y,by linarith only [hy,hw],?_,z,?_⟩
  · intro p hp
    have hpy := mem_ball.mp hp
    have hpx : p ∈ ball x (4*w) := mem_ball.mpr (by
      linarith only [dist_triangle p y x,hpy,hy,hw])
    by_contra hpK
    have hle := (hplane p hpx).2 hpK
    have h := proj p y
    simp only [y,inner_sub_left,normal] at h
    rw [inner_sub_left] at hle
    linarith only [hle,h,hpy,hb₀,hw]
  intro p hp
  have hpz := mem_ball.mp hp
  have hpx : dist p x < 3*w/8 := by linarith only [dist_triangle p z x,hpz,hz]
  refine ⟨mem_ball.mpr (by linarith only [dist_triangle p x y,dist_comm x y,hpx,hy,hw]),?_⟩
  intro hpK
  have hle := (hplane p (mem_ball.mpr (by linarith only [hpx,hw]))).1 hpK
  have h := proj z p
  simp only [z,inner_add_left,normal] at h
  rw [inner_sub_left] at hle
  linarith only [hle,h,dist_comm z p,hpz,hb₁,hw]

end Rough

end DrumProof.Grid.Frequency
