-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AnchorOpening
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
variable {d m : ℕ} {F U K : Set (E d)} {e : E d} {h L t η A : ℝ}

/-- A common relative slab width keeps the endpoint cost below the
second copy of the term proportional to t. -/
def wallBudget (A : ℝ) (w : WallSection m t η) :=
  w.u + 2*A*t*logCost (m+3) t*w.p + bufferRate t*w.c

def GoodAnchor (f : Frame e) (U : Set (E d)) (t η A : ℝ) (q : ℝ → ℝ) (x : ℝ) :=
  ∃ w : WallSection (d-1) t η, w.K = sectionAt U f x ∧ w.σ = 0 ∧ wallBudget A w ≤ q x

private theorem same_width_mesh (hb : Bornology.IsBounded F)
    (he : ‖e‖ = 1) (f : Frame e) (hL : 0 < L) (hh : 0 < h) :
    ∃ (n : ℕ) (a : ℕ → ℝ), (∀ i, a (i+1) = a i + h) ∧ a 0 < a n ∧
      ∀ x, (sectionAt F f x).Nonempty → x ∈ Ioo (L*a 0) (L*a n) := by
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  obtain ⟨N,hN⟩ := exists_nat_gt (|R|/(L*h))
  have hp : |R| < N*(L*h) := (div_lt_iff₀ (by positivity)).mp hN
  let a (i : ℕ) := ((i:ℝ)-N)*h
  have h₁ : a 0 = -(N*h) := by simp [a]
  have h₂ : a (2*N) = N*h := by unfold a; push_cast; ring
  refine ⟨2*N,a,fun i => by unfold a; push_cast; ring,?_,?_⟩
  · rw [h₁,h₂]
    apply lt_of_mul_lt_mul_left _ hL.le
    linarith only [hp,abs_nonneg R]
  rintro x ⟨y,hy⟩
  have hn := mem_ball_zero_iff.mp (hR (show f.point (x,y) ∈ F from hy))
  have hx : |x| ≤ ‖f.point (x,y)‖ :=
    (WithLp.norm_fst_le ℝ (WithLp.toLp 2 (x,y))).trans_eq
      ((f.join he).norm_map (WithLp.toLp 2 (x,y))).symm
  rw [h₁,h₂,mem_Ioo]
  constructor <;> linarith only [hx,hn,hp,neg_le_abs x,le_abs_self x,le_abs_self R]

variable [NeZero (d-1)]

theorem anchor_price (g : SlabScale (d-1) t η) (w : WallSection (d-1) t η)
    (F : Set (E d)) (f : Frame e) (hA : 0 < A) (hL : 0 < L)
    {a b y : ℝ} (hab : a < b) (hl : 1 ≤ L*(b-a)*t) (hc : wallBudget A w ≤ y) :
    priceLine F f A (L*a) (L*b) g w ≤ L*((b-a)*y) +
      g.move * openingVolume F f (L*a) (L*b) w := by
  have hp := w.nonneg
  have ht' : 0 ≤ logCost (d-1+3) t := zero_le_one.trans (logCost_ge_one _ _)
  have he := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ A*logCost (d-1+3) t*w.p by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hc (mul_nonneg hL.le (sub_nonneg.mpr hab.le))
  unfold priceLine wallBudget at *
  linarith only [he,h₁]

theorem anchor_slabs (hb : Bornology.IsBounded F) (ho : IsOpen F)
    (he : ‖e‖ = 1) (f : Frame e) (hK : IsCompact K)
    (hA : 0 < A) (ht : 0 < t) (g : SlabScale (d-1) t η)
    {q : ℝ → ℝ} (hi : Integrable q) (hn : ∀ x, 0 ≤ q x)
    (hq : ∀ᵐ x, GoodAnchor f U t η A q x)
    (hL : 0 < L) (hh : 0 < h) (hl : 1 ≤ L*h*t)
    (hs : ∀ s x : ℝ, dist (s/L) x < h → sectionAt (stretch K e L) f s ⊆ sectionAt U f x) :
    ∃ (n : ℕ) (a : ℕ → ℝ) (w : ℕ → WallSection (d-1) t η),
      (∀ i < n, a i < a (i+1)) ∧ a 0 < a n ∧
      (∀ x, (sectionAt F f x).Nonempty → x ∈ Ioo (a 0) (a n)) ∧
      (∑ i ∈ Finset.range n, priceLine F f A (a i) (a (i+1)) g (w i)) ≤
        L*(∫ x, q x) + g.move*vol (F \ stretch K e L) := by
  obtain ⟨n,a,ha,ha',hd⟩ := same_width_mesh hb he f hL hh
  have hab (i) (_ : i < n) : a i < a (i+1) := by rw [ha]; exact lt_add_of_pos_right _ hh
  obtain ⟨x,hx,hcost⟩ := sample_mesh hi a hab (fun y _ => hn y) hq
  let b i := L * a i
  have hb' (i) (hi : i < n) : b i < b (i+1) := mul_lt_mul_of_pos_left (hab i hi) hL
  have hstep (i : ℕ) : ∃ w : WallSection (d-1) t η, i < n →
      wallBudget A w ≤ q (x i) ∧ w.σ = 0 ∧
      ∀ s ∈ Ioc (b i) (b (i+1)), sectionAt (stretch K e L) f s ⊆ w.K := by
    by_cases h : i < n
    · obtain ⟨⟨h₁,h₂⟩,w,hw,hσ,hc⟩ := hx i h
      refine ⟨w,fun _ => ⟨hc,hσ,?_⟩⟩
      rintro s ⟨hs₁,hs₂⟩
      rw [hw]
      apply hs
      have hs' : a i < s/L := (lt_div_iff₀' hL).mpr hs₁
      have hs'' : s/L ≤ a (i+1) := (div_le_iff₀' hL).mpr hs₂
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith only [ha i,hs',hs'',h₁,h₂]
    obtain ⟨_,w,_⟩ := hq.exists
    exact ⟨w,fun h' => (h h').elim⟩
  choose w hw using hstep
  refine ⟨n,b,w,hb',mul_lt_mul_of_pos_left ha' hL,hd,?_⟩
  have hk : IsCompact (stretch K e L) := hK.image (dilation e L).continuous_of_finiteDimensional
  have hopen := compact_slab_opening ho hb he f hk b hb' w fun i hi => (hw i hi).2
  refine (Finset.sum_le_sum (s := Finset.range n) fun i hi =>
    anchor_price g (w i) F f hA hL (hab i (Finset.mem_range.mp hi))
      (by rw [ha,add_sub_cancel_left]; exact hl) (hw i (Finset.mem_range.mp hi)).1).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hcost hL.le)
    (mul_le_mul_of_nonneg_left hopen (g.move_nonneg ht))

end DrumProof.Grid.Frequency
