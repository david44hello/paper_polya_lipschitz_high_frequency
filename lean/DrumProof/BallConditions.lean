-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BandCover
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Module Metric
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {K : Set (E m)} {p a : ℝ}
    (hK : MeasurableSet K)

/-- A real moment on a physical ball, represented by the zero-frequency
plane wave restricted to that ball. -/
def ballMoment (x : E m) (a : ℝ) : FourierSpace m →ₗ[ℝ] ℝ :=
  let h : MeasurableSet (ball x a) := measurableSet_ball
  (innerₗ _ (component h measure_ball_lt_top.ne 0 Complex.reCLM)).comp (sectionMetric h).Q

/-- The local analytic estimate still needed on the bands. Vanishing
ball averages of both components should give a fixed contraction when
the radius is sufficiently small. -/
def BallContraction (a : ℝ) :=
  ∀ h : ℝ, 1 ≤ h → ∀ z : ℂ, GoodPole (exp (-2000*h)) z →
    ∀ i : Fin (steps h), ∀ (k : ℕ) (c : Fin k → E m),
    (∀ u ∈ annulus K (steps h) i.val, ∃ j, u ∈ closedBall (c j) a) →
    ∀ x y, Helmholtz K z x y → (∀ j, ballMoment (c j) a x = 0) →
      (∀ j, ballMoment (c j) a y = 0) →
      annulusNorm hK (steps h) i.val x y ≤
        exp (-1)*annulusNorm hK (steps h) (i.val+1) x y

theorem contraction_of_moments (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤)
    (hp : vol (tube K 1) ≤ p) (ha : 0 < a) (ha' : a ≤ 1) (hc : BallContraction hK a) :
    UnitContraction hK p (2*annulusPrice m a) := by
  intro h hh z hz i
  obtain ⟨k,c,hk,he⟩ := band_cover hm hf hp hh ha ha'
  let U := LinearMap.pi fun j => ballMoment (c j) a
  have hd : finrank ℝ ((Fin k → ℝ) × (Fin k → ℝ)) = k+k := by simp [finrank_prod]
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨k+k,?_,e.toLinearMap.comp (U.prodMap U),?_⟩
  · push_cast
    linarith only [hk]
  intro x y hxy h0
  have hu : (U x,U y) = 0 := e.injective (by rw [map_zero]; exact h0)
  exact hc h hh z hz i k c (he i) x y hxy
    (fun j => congrFun (congrArg Prod.fst hu) j) (fun j => congrFun (congrArg Prod.snd hu) j)

theorem local_of_moments {L : ℝ} (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤)
    (hp : vol (tube K 1) ≤ p) (ha : 0 < a) (ha' : a ≤ 1)
    (hc : BallContraction hK a) (hu : CutEstimate hK L) :
    LocalEstimate hK p (7001*(2*annulusPrice m a)) L := by
  have := pack_pos m
  exact local_estimate_of_bands hK hu (contraction_of_moments hK hm hf hp ha ha' hc)
    ((vol_nonneg _).trans hp) (by unfold annulusPrice; positivity)

theorem ballMoment_integral (x : E m) (a : ℝ) (u : FourierSpace m) :
    let h : MeasurableSet (ball x a) := measurableSet_ball
    ballMoment x a u = ∫ y, ((sectionMetric h).Q u).val y := by
  intro h
  let v := (sectionMetric h).Q u
  have hv := section_integrable h measure_ball_lt_top.ne v
  change ⟪component h measure_ball_lt_top.ne 0 Complex.reCLM,v⟫_ℝ = _
  rw [real_inner_comm,component_pair,Real.fourier_eq']
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    one_smul]
  have hi : Integrable (toC v.val) := Complex.ofRealCLM.integrable_comp hv
  exact (Complex.reCLM.integral_comp_comm hi).symm

theorem core_of_moments {L γ : ℝ} {S : Set (E m)}
    (hS : MeasurableSet S) (hk : K ⊆ S) (hvol : volume S ≠ ⊤)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤)
    (hp : vol (tube K 1) ≤ p) (ha : 0 < a) (ha' : a ≤ 1) (hl : 0 ≤ L)
    (hc : BallContraction hK a) (hu : CutEstimate hK L) (Z : Set (E m)) :
    CoreApprox hS (hS.diff hK) Z γ
      (((1400000*(7001*(2*annulusPrice m a))+tubeCost m L)*rankIntegral m γ)*p) := by
  have := pack_pos m
  exact core_of_local hK hS hk hvol hg hg' hm hf hp hl (by unfold annulusPrice; positivity)
    (local_of_moments hK hm hf hp ha ha' hc hu) Z

end DrumProof.Grid.Frequency
