-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Module

set_option autoImplicit false

/-- If the cut estimate starts at scale d, use the nested bands at scale d*h.
The radius grows by d and the number of conditions by d^(m+1). -/
theorem local_scaled {m : ℕ} {K : Set (E m)} (hK : MeasurableSet K) {p B L d : ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ B) (hd : 1 ≤ d) (hc : UnitContraction hK p B)
    (hu : ∀ h : ℝ, d ≤ h → ∀ z : ℂ, GoodPole (exp (-2000*h)) z →
      ∀ x y, Helmholtz K z x y →
        ‖residual (hK.union (tube_measurable K (L*h))) x‖ ≤
          exp (2500*h) * annulusNorm hK (steps h) 0 x y) :
    LocalEstimate hK p (7001*B*d^(m+1)) (L*d) := by
  intro h hh z hz
  let h' := d*h
  have hd' : d ≤ h' := le_mul_of_one_le_right (zero_le_one.trans hd) hh
  have hh' : h ≤ h' := le_mul_of_one_le_left (zero_le_one.trans hh) hd
  have ht : 1 ≤ h' := hd.trans hd'
  have hg : exp (-2000*h') ≤ exp (-2000*h) := exp_le_exp.mpr (by linarith only [hh'])
  have hz' : GoodPole (exp (-2000*h')) z :=
    ⟨exp_pos _,hg.trans hz.2.1,hz.2.2.1,fun r hr => hg.trans (hz.2.2.2 r hr)⟩
  choose k hk A hA using hc h' ht z hz'
  let V := (i : Fin (steps h')) → Fin (k i) → ℝ
  have hrank : finrank ℝ V = ∑ i, k i := by
    unfold V
    rw [finrank_pi_fintype]
    simp
  let e := (finBasisOfFinrankEq ℝ _ hrank).equivFun
  refine ⟨∑ i, k i,?_,e.toLinearMap.comp (LinearMap.pi A),?_⟩
  · have hpos := zero_lt_one.trans_le ht
    have hn : (steps h' : ℝ) ≤ 7001*h' := by
      unfold steps
      linarith only [ht,Nat.ceil_lt_add_one (by positivity : 0 ≤ 7000*h')]
    push_cast
    apply (Finset.sum_le_sum fun i _ => hk i).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hn (show 0 ≤ B*p*h'^m by positivity)).trans_eq
    dsimp [h']
    rw [mul_pow,pow_succ d,pow_succ h]
    ring
  intro x y he h0
  have hw : LinearMap.pi A (x,y) = 0 := e.injective (by rw [map_zero]; exact h0)
  change ‖residual (hK.union (tube_measurable K (L*d*h))) x‖ ≤ _
  rw [mul_assoc L d h]
  apply (hu h' hd' z hz' x y he).trans
  apply (nested_decay hK ht (fun i => hA i x y he (congrFun hw i))).trans
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hh']))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

end DrumProof.Grid.Frequency
