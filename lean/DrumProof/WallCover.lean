-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {t η a C H X Y A ε : ℝ}

/-- Integrated requirements on the slabs, independent of the test
space, local potential and choice of fine subdivision. -/
structure WallCover (F : Set (E d)) (t η H a C X Y : ℝ) where
  e : E d
  unit : ‖e‖ = 1
  f : Frame e
  n : ℕ
  l : ℕ → ℝ
  span : l 0 < l n
  width : ∀ i < n, l (i+1) - l i = H
  cover : ∀ x, (sectionAt F f x).Nonempty → x ∈ Ioo (l 0) (l n)
  w : ℕ → WallSection (d-1) t η
  prices : (∑ i ∈ Finset.range n, H*(w i).u) ≤ π*weyl d*vol F - a*X + C*(η*X+Y)
  tubes : (∑ i ∈ Finset.range n, H*(w i).p) ≤ C*(X+Y)
  discarded : (∑ i ∈ Finset.range n, H*(w i).c) ≤ C*(η*X+Y)
  opened : (∑ i ∈ Finset.range n, openingVolume F f (l i) (l (i+1)) (w i)) ≤ Y

def coverLoss (d : ℕ) (C A t : ℝ) :=
  C * (1 + bufferRate t) + C*A*logCost (d-1+3) t

theorem collect_cover {v U P B Z L R G : ℝ}
    (ha : 0 < A) (hc : 0 < C) (ht : 0 < t) (hH : 10 ≤ H)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hg : 0 ≤ G) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hη : 0 ≤ η) (hs : A*t*L ≤ ε) (he : ε < 1)
    (hu : U ≤ π*v - a*X + C*(η*X+Y))
    (hp : H*P ≤ C*(X+Y)) (hb : B ≤ C*(η*X+Y)) (hz : Z ≤ Y) :
    U + (A*t*L)*(H*P) + R*B + G*Z + A*L*P ≤
      π*v - (a-C*ε-(C*(1+R)+C*A*L)*η-(C*(1+R)+C*A*L)/H)*X +
        (C*(1+R)+C*A*L+C+G)*Y := by
  have hh : 0 < H := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ A*t*L by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hs (show 0 ≤ C*(X+Y) by positivity)
  have h₃ : A*L*P ≤ C*A*L/H*(X+Y) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ A*L by positivity)]
  have h₄ : C*A*L/H ≤ C*A*L :=
    div_le_self (by positivity) (by linarith)
  have h₅ : C*A*L/H ≤ (C*(1+R)+C*A*L)/H :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hh.le
  linarith only [hu,h₁,h₂,h₃,mul_le_mul_of_nonneg_left hb hr,
    mul_le_mul_of_nonneg_left hz hg,mul_le_mul_of_nonneg_right h₄ hy,
    mul_le_mul_of_nonneg_right h₅ hx,mul_nonneg (show 0 ≤ C*A*L*η by positivity) hx,
    mul_nonneg (show 0 ≤ C*(1-ε) from mul_nonneg hc.le (sub_nonneg.mpr he.le)) hy]

theorem WallCover.sum [NeZero (d-1)] (w : WallCover F t η H a C X Y)
    (g : SlabScale (d-1) t η) (ha : 0 < A) (hc : 0 < C) (ht : 0 < t)
    (hH : 10 ≤ H) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hη : 0 ≤ η)
    (hs : A*t*logCost (d-1+3) t ≤ ε) (he : ε < 1) :
    (∑ i ∈ Finset.range w.n, priceLine F w.f A (w.l i) (w.l (i+1)) g (w.w i)) ≤
      π*(weyl d * vol F) - (a-C*ε-coverLoss d C A t*η-coverLoss d C A t/H)*X +
        (coverLoss d C A t+C+g.move)*Y := by
  have hp := w.tubes
  rw [← Finset.mul_sum] at hp
  have hh := collect_cover (v := weyl d * vol F) ha hc ht hH
    (zero_le_one.trans (logCost_ge_one (d-1+3) t))
    (show 0 ≤ bufferRate t by unfold bufferRate; positivity) (g.move_nonneg ht)
    hx hy hη hs he (U := ∑ i ∈ Finset.range w.n, H*(w.w i).u) (a := a) (by rw [← mul_assoc π]; exact w.prices) hp w.discarded w.opened
  refine le_trans (le_of_eq ?_) hh
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [priceLine,w.width i (Finset.mem_range.mp hi)]
  ring

end DrumProof.Grid.Frequency
