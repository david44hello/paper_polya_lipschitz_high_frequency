-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Real
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H]
    {c C ℓ X X' W E edge : ℝ}

/-- Compare the free and occupied kernels on the strip. The ambient real Hilbert
space may be a space of square-integrable kernels. -/
theorem strip_gain (hx : 0 ≤ X) (hl : 0 < ℓ) (hl' : ℓ ≤ 1/4)
    (hcut : C*ℓ ≤ c/4) (u v : H) (hfree : c*ℓ*X ≤ ‖u‖^2)
    (henergy : 3/4*‖u-v‖^2 + edge ≤ E) (he : 0 ≤ edge)
    (hstrip : ‖v‖^2 ≤ 2*ℓ*edge + C*ℓ^2*X) :
    c*ℓ/8 * X ≤ E := by
  have ht : ‖u‖^2 ≤ 2*‖u-v‖^2 + 2*‖v‖^2 := by
    have hn := norm_sub_norm_le u v
    nlinarith only [pow_le_pow_left₀ (norm_nonneg u)
      (show ‖u‖ ≤ ‖u-v‖+‖v‖ by linarith) 2,sq_nonneg (‖u-v‖-‖v‖)]
  linarith only [ht,hfree,henergy,hstrip,he,sq_nonneg ‖u-v‖,
    mul_le_mul_of_nonneg_right hcut (mul_nonneg hl.le hx),
    mul_le_mul_of_nonneg_right hl' he]

def stripWidth (c C : ℝ) := min (1/8) (c/(4*C))
def fraction (c C : ℝ) := min (1/4) (c/C)
def wallGain (c C : ℝ) := fraction c C * (c*stripWidth c C/8)

theorem wallGain_pos (hc : 0 < c) (hC : 0 < C) : 0 < wallGain c C := by
  unfold wallGain stripWidth fraction
  positivity

def mass (x : ℝ) := max (1-x) 0
def first {n : ℕ} (v : Fin n → ℝ) := ∑ i, mass (v i)
def half {n : ℕ} (v : Fin n → ℝ) := ∑ i, √(mass (v i))

theorem compare_mode {β x y : ℝ} (hb : β ≤ 1/2) (hx : 0 ≤ x) (hy : x ≤ y) :
    √(mass y) - β*mass y ≤ √(mass x) - β*mass x := by
  have hm : mass y ≤ mass x := max_le_max (by linarith) le_rfl
  have hn : 0 ≤ mass y := le_max_right _ _
  have hu : mass x ≤ 1 := max_le (by linarith) zero_le_one
  have h₁ := sqrt_le_sqrt hm
  have h₂ : √(mass x) ≤ 1 := by simpa using sqrt_le_sqrt hu
  have h₃ : mass x - mass y ≤ 2*(√(mass x)-√(mass y)) := by
    nlinarith only [Real.sq_sqrt hn,Real.sq_sqrt (hn.trans hm),
      mul_le_mul_of_nonneg_right (show √(mass x)+√(mass y) ≤ 2 by linarith)
        (sub_nonneg.mpr h₁)]
  linarith only [h₃,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hm)]

theorem compare_lists {n : ℕ} (u v : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i) {β : ℝ} (hb : β ≤ 1/2) :
    half v - β*first v ≤ half u - β*first u := by
  unfold half first
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => compare_mode hb (hn i) (hv i)

/-- The loss in the first Riesz mean is measured at the original ends X.
The other two free estimates use the enlarged ends X', with no lower bound
on the number left after merging. -/
theorem wall_saving {n : ℕ} (u v : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (hc : 0 < c) (hC : 0 < C) (hx : 0 ≤ X) (hx' : 0 ≤ X') (hw : 0 ≤ W)
    {bulk₁ bulk₂ : ℝ} (h₁ : bulk₁-C*(X'+W) ≤ first u)
    (h₂ : half u ≤ bulk₂-c*X'+C*W)
    (hstrip : ∀ l : ℝ, 0 < l → l < 1/4 → ∃ (a b : H) (r : ℝ),
      c*l*X ≤ ‖a‖^2 ∧ 3/4*‖a-b‖^2 + r ≤ bulk₁-first v ∧
      0 ≤ r ∧ ‖b‖^2 ≤ 2*l*r + C*l^2*X) :
    half v ≤ bulk₂ - wallGain c C * X + 2*C*W := by
  let l := stripWidth c C
  let β := fraction c C
  have hl : 0 < l := by unfold l stripWidth; positivity
  have hl' : l < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hb : 0 < β := by unfold β fraction; positivity
  have hb' : β ≤ 1/4 := min_le_left _ _
  have hcut : C*l ≤ c/4 := by
    have ht : l ≤ c/(4*C) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp ht]
  obtain ⟨a,b,r,hf,hg,hr,hs⟩ := hstrip l hl hl'
  have he := strip_gain hx hl hl'.le hcut a b hf hg hr hs
  have hm := compare_lists u v hn hv (β := β) (by linarith)
  have hβ : β*C ≤ c := (le_div_iff₀ hC).mp (min_le_right _ _)
  change half v ≤ bulk₂ - β*(c*l/8)*X + 2*C*W
  linarith only [hm,h₂,mul_le_mul_of_nonneg_left he hb.le,mul_le_mul_of_nonneg_left h₁ hb.le,
    mul_le_mul_of_nonneg_right hβ hx',
    mul_le_mul_of_nonneg_right (show β ≤ 1 by linarith) (mul_nonneg hC.le hw)]

/-- Spectra below the free cutoff, including zero contributions of modes lifted
past the cutoff by the wall. The strip and free estimates are separate inputs. -/
structure Wall (c C X bulk : ℝ) where
  n : ℕ
  u : Fin n → ℝ
  v : Fin n → ℝ
  enlarged : ℝ
  faces : ℝ
  firstBulk : ℝ
  nonneg : ∀ i, 0 ≤ u i
  order : ∀ i, u i ≤ v i
  old : 0 ≤ X
  new : 0 ≤ enlarged
  sides : 0 ≤ faces
  freeFirst : firstBulk - C*(enlarged+faces) ≤ first u
  freeHalf : half u ≤ bulk-c*enlarged+C*faces
  space : Type
  [group : NormedAddCommGroup space]
  strip : ∀ l : ℝ, 0 < l → l < 1/4 → ∃ (a b : space) (r : ℝ),
      c*l*X ≤ ‖a‖^2 ∧ 3/4*‖a-b‖^2 + r ≤ firstBulk-first v ∧
      0 ≤ r ∧ ‖b‖^2 ≤ 2*l*r + C*l^2*X

attribute [instance] Wall.group

theorem Wall.bound {bulk : ℝ} (w : Wall c C X bulk) (hc : 0 < c) (hC : 0 < C) :
    half w.v ≤ bulk - wallGain c C * X + 2*C*w.faces :=
  wall_saving w.u w.v w.nonneg w.order hc hC w.old w.new w.sides w.freeFirst w.freeHalf w.strip

end DrumProof.Barrier
