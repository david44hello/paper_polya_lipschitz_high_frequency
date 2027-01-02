-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughSpeed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
variable {m : ℕ} {S D K T : Set (E m)} {w c t θ H ρ s γ : ℝ}

open Phase.Channel
open scoped symmDiff
variable [NeZero m] {b : Bump m} {ε τ η U V C : ℝ}
variable {q : E m} {F G E₀ K₀ D₀ : Set (E m)} {p r r₀ : ℝ}

/-- The cost of the fine section and the credit of the anchor are
separate integrable functions. The only joint term is the discrepancy. -/
def base (m : ℕ) (B C η v p r : ℝ) := π*weyl (m+1)*v + η*p + (C+π*weyl (m+1)+B)*r
def credit (A B d r : ℝ) := A*d - (2*A+B)*r

omit [NeZero m] in
theorem excess (hF : volume F ≠ ⊤) (hk : volume K ≠ ⊤) (hg : G ⊆ F)
    (hr : vol (F ∆ K)+vol D ≤ r) :
    vol (K ∪ G) ≤ vol F + r ∧ vol ((K ∪ G) \ K) + vol D ≤ r := by
  have hs : K ∪ G ⊆ F ∪ (F ∆ K) := by rw [symmDiff_def]; tauto_set
  have hv := measure_symmDiff_ne_top hF hk
  have h := (measureReal_mono hs (measure_union_ne_top hF hv)).trans (measureReal_union_le _ _)
  exact ⟨h.trans (add_le_add le_rfl ((le_add_of_nonneg_right (vol_nonneg D)).trans hr)),
    (add_le_add (measureReal_mono (by rw [symmDiff_def]; tauto_set :
      (K ∪ G) \ K ⊆ F ∆ K) hv) le_rfl).trans hr⟩

omit [NeZero m] in
theorem charges (hη : 0 < η) (hC : 0 < C) (he : 0 < ε) (hw : 0 < w)
    (hF : volume F ≠ ⊤) (hk : volume K ≠ ⊤) (hg : G ⊆ F)
    (h₀ : volume E₀ ≠ ⊤) (hr : vol (F ∆ K)+vol D ≤ r)
    (hr₀ : vol (E₀ ∆ K₀)+vol D₀ ≤ r₀)
    (hp : vol (tube K 1) ≤ p) {n l : ℝ}
    (hcount : change E₀ q ≤ n*(packVolume m*(20*w)^m) + 2*vol (E₀ ∆ K₀) + vol D₀)
    (hbad : (n-l)*(packVolume m*(w/16)^m) ≤ vol (K ∆ K₀)+vol D)
    {cost : ℝ}
    (hcost : cost + debitRate (m+1) γ (1/4)*vol ((K ∪ G) \ K) ≤
       η*vol (tube K 1)+C*(vol ((K ∪ G) \ K)+vol D)) :
    let A := gainRate m ε b.gain w
    let B := lossRate m ε w
    π*weyl (m+1)*vol (K ∪ G) - ε*b.gain/2*n + 50*ε*(n-l) + cost ≤
      base m B C η (vol F) p r + B*vol (F ∆ E₀) -
        credit A B (change E₀ q) r₀ - ε*b.gain/4*n - debitRate (m+1) γ (1/4)*vol ((K ∪ G) \ K) := by
  intro A B
  have hA : 0 < A := gain_pos _ he b.gain_pos hw
  have hB : 0 < B := loss_pos _ he hw
  have hcount' : A * change E₀ q ≤ ε*b.gain/4*n + A*(2*r₀) := by
    have hh : change E₀ q ≤ n*(packVolume m*(20*w)^m)+2*r₀ :=
      by linarith only [hcount,hr₀,vol_nonneg D₀]
    refine (mul_le_mul_of_nonneg_left hh hA.le).trans_eq ?_
    rw [mul_add,mul_comm n,← mul_assoc]
    unfold A gainRate
    rw [div_mul_cancel₀ _ (mul_pos (pack_pos m) (by positivity)).ne']
  have hbad' : 50*ε*(n-l) ≤ B*(vol (F ∆ E₀)+r+r₀) := by
    have hs := vol_triangle hF hk K₀
    rw [symmDiff_comm K F] at hs
    have ht := vol_triangle h₀ hF K₀
    have hh : (n-l)*(packVolume m*(w/16)^m) ≤ vol (F ∆ E₀)+r+r₀ :=
      by linarith only [hs,ht,hr,hr₀,hbad,vol_nonneg D₀]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh hB.le)
    rw [mul_comm (n-l),← mul_assoc]
    unfold B lossRate
    rw [div_mul_cancel₀ _ (mul_pos (pack_pos m) (by positivity)).ne']
  obtain ⟨hv,hz⟩ := excess hF hk hg hr
  unfold base credit
  linarith only [hcount',hbad',hcost,mul_le_mul_of_nonneg_left hv (mul_pos pi_pos (weyl_pos (m+1))).le,
    mul_le_mul_of_nonneg_left hz hC.le,mul_le_mul_of_nonneg_left hp hη.le]

end Rough

end DrumProof.Grid.Frequency
