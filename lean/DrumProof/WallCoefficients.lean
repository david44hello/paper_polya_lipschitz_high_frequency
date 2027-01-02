-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallTransfer
public import DrumProof.TrialPassage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real

set_option autoImplicit false

def fixedRate (m : ℕ) [NeZero m] (u γ p r t a c : ℝ) :=
  u + 2*γ*(|bandPrice m| * (4*p) + 4*r) + 2*(tubeRate m t p 0 + t*r + (1/a)*(16*c/t))

def moveRate (m : ℕ) [NeZero m] (γ a R ζ b : ℝ) :=
  π*weyl (m+1) + 8*γ*|bandPrice m| + 2*(tailConstant m + (1/a)*openingRate m R ζ) +
    debitRate (m+1) γ b

def localRate (m : ℕ) (a M : ℝ) := 2*(M*|lowCost m|/a)

theorem moveRate_nonneg (m : ℕ) [NeZero m] {γ a R ζ b : ℝ}
    (hg : 0 ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ moveRate m γ a R ζ b := by
  have hw := weyl_pos (m+1)
  have ht := tailConstant_pos m
  have hm := maskRate_nonneg (m+1)
  unfold moveRate debitRate openingRate
  positivity

theorem localRate_nonneg (m : ℕ) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) :
    0 ≤ localRate m a M := by
  unfold localRate
  positivity

theorem fixedRate_mono (m : ℕ) [NeZero m] {u u' γ p r r' t a c : ℝ}
    (hg : 0 ≤ γ) (ht : 0 ≤ t) (hu : u ≤ u') (hr : r ≤ r') :
    fixedRate m u γ p r t a c ≤ fixedRate m u' γ p r' t a c := by
  unfold fixedRate
  gcongr

theorem wall_rate_bound (m : ℕ) [NeZero m] {u γ p r t a c v o R ζ b M l : ℝ}
    (hg : 0 ≤ γ) (ha : 0 < a) (hp : 0 ≤ p) (hv : 0 ≤ v) (ho : 0 ≤ o)
    (hM : 0 ≤ M) (hl : 0 ≤ l) :
    wallRate m u γ p v r t a (openingRate m R ζ*(v+o)) (16*c/t) M l +
      debitRate (m+1) γ b * (v+o) ≤
    fixedRate m u γ p r t a c + moveRate m γ a R ζ b * (v+o) + localRate m a M*l := by
  have hw := weyl_pos (m+1)
  have ht := tailConstant_pos m
  have hband := sub_nonneg.mpr (le_abs_self (bandPrice m))
  have hlow := sub_nonneg.mpr (le_abs_self (lowCost m))
  have hgap : 0 ≤ (π*weyl (m+1) + 8*γ*|bandPrice m| + 2*tailConstant m)*o +
      8*γ*(|bandPrice m| - bandPrice m)*(p+v) + 2*M*(|lowCost m| - lowCost m)*l/a := by
    positivity
  refine (le_add_of_nonneg_right hgap).trans_eq ?_
  unfold wallRate fixedRate moveRate localRate tubeRate
  ring

end DrumProof.Grid.Frequency
