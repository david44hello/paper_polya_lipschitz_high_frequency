-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FarScale
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Module

variable {m : ℕ} {K : Set (E m)} {h B p L : ℝ} {z : ℂ}
    (hK : MeasurableSet K)

/-- A band of thickness 2(i+1) about the distance 2N+1 from the boundary.
For i at most N, the entire band stays away from the input. -/
def annulus (K : Set (E m)) (N i : ℕ) :=
  tube K (2*N+2+i) \ (K ∪ tube K (2*(N:ℝ)-i))

include hK in
theorem annulus_meas (N i : ℕ) : MeasurableSet (annulus K N i) :=
  (tube_measurable _ _).diff (hK.union (tube_measurable _ _))

def annulusNorm (N i : ℕ) (x y : FourierSpace m) :=
  let q := sectionMetric (annulus_meas hK N i)
  ‖q.Q x‖ + ‖q.Q y‖

def steps (h : ℝ) := ⌈7000*h⌉₊

/-- Estimate the far output in terms of the transition band by localization.
The growth allowance includes the reciprocal spectral gap. -/
def CutEstimate (L : ℝ) :=
  ∀ h : ℝ, 1 ≤ h → ∀ z : ℂ, GoodPole (exp (-2000*h)) z →
    ∀ x y, Helmholtz K z x y →
      ‖residual (hK.union (tube_measurable K (L*h))) x‖ ≤
        exp (2500*h) * annulusNorm hK (steps h) 0 x y

/-- Fixed accuracy on bands one unit apart. A different set of
conditions may be used at each distance. -/
def UnitContraction (p B : ℝ) :=
  ∀ h : ℝ, 1 ≤ h → ∀ z : ℂ, GoodPole (exp (-2000*h)) z →
    ∀ i : Fin (steps h), ∃ k : ℕ, k ≤ B*p*h^m ∧
      ∃ A : (FourierSpace m × FourierSpace m) →ₗ[ℝ] (Fin k → ℝ),
        ∀ x y, Helmholtz K z x y → A (x,y) = 0 →
          annulusNorm hK (steps h) i.val x y ≤
            exp (-1)*annulusNorm hK (steps h) (i.val+1) x y

theorem nested_decay (_hh : 1 ≤ h) {x y : FourierSpace m}
    (hd : ∀ i : Fin (steps h), annulusNorm hK (steps h) i.val x y ≤
      exp (-1)*annulusNorm hK (steps h) (i.val+1) x y) :
    exp (2500*h)*annulusNorm hK (steps h) 0 x y ≤ exp (-4020*h)*(‖x‖+‖y‖) := by
  let a := fun i => annulusNorm hK (steps h) i x y
  have he (k : ℕ) (hk : k ≤ steps h) : a 0 ≤ exp (-(k:ℝ))*a k := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply (ih (by omega)).trans
      have hu : a k ≤ exp (-1)*a (k+1) := hd ⟨k,hk⟩
      push_cast
      rw [neg_add,exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (exp_pos _).le
  have hf := he (steps h) le_rfl
  have ha : a (steps h) ≤ ‖x‖+‖y‖ := by
    let q := sectionMetric (annulus_meas hK (steps h) (steps h))
    exact add_le_add (q.restriction _) (q.restriction _)
  have hn : 7000*h ≤ (steps h:ℝ) := Nat.le_ceil _
  apply (mul_le_mul_of_nonneg_left hf (exp_pos (2500*h)).le).trans
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul (exp_le_exp.mpr (by linarith only [hn,_hh])) ha
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (exp_pos _).le

theorem local_estimate_of_bands (h₁ : CutEstimate hK L) (h₂ : UnitContraction hK p B)
    (hp : 0 ≤ p) (hb : 0 ≤ B) : LocalEstimate hK p (7001*B) L := by
  intro h hh z hz
  choose k hk A hA using h₂ h hh z hz
  let V := (i : Fin (steps h)) → Fin (k i) → ℝ
  have hd : finrank ℝ V = ∑ i, k i := by
    unfold V
    rw [finrank_pi_fintype]
    simp
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨∑ i, k i,?_,e.toLinearMap.comp (LinearMap.pi A),?_⟩
  · have hpos := zero_lt_one.trans_le hh
    have hn : (steps h : ℝ) ≤ 7001*h := by
      unfold steps
      linarith only [hh,Nat.ceil_lt_add_one (by positivity : 0 ≤ 7000*h)]
    push_cast
    apply (Finset.sum_le_sum fun i _ => hk i).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ B*p*h^m by positivity)]
  intro x y he hu
  have hw : LinearMap.pi A (x,y) = 0 := e.injective (by rw [map_zero]; exact hu)
  exact (h₁ h hh z hz x y he).trans
    (nested_decay hK hh (fun i => hA i x y he (congrFun hw i)))

end DrumProof.Grid.Frequency
