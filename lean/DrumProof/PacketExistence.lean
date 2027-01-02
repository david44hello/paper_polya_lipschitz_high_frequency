-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketModulation
public import DrumProof.PacketTranslate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Metric Real
open scoped Topology ContDiff

variable {m : ℕ} {u : E m → ℝ} {R q s : ℝ}

def spread (R : ℝ) (u : E m → ℝ) := u ∘ fun x : E m => R⁻¹ • x

theorem spread_test (hu : u ∈ testFunctions univ) (hr : 0 < R) :
    spread R u ∈ testFunctions univ :=
  ⟨hu.1.comp ((contDiff_const (c := R⁻¹)).smul contDiff_id),
    hu.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 R⁻¹ (by positivity))),
    subset_univ _⟩

theorem spread_pd (R : ℝ) (u : E m → ℝ) (j : Fin m) :
    pd j (spread R u) = R⁻¹ • spread R (pd j u) := by
  funext x
  have ht : fderiv ℝ (spread R u) x = R⁻¹ • fderiv ℝ u (R⁻¹ • x) := fderiv_comp_smul R⁻¹
  unfold pd
  rw [ht]
  rfl

theorem spread_lap (hu : u ∈ testFunctions univ) (hr : 0 < R) :
    lap (spread R u) = (R⁻¹)^2 • spread R (lap u) := by
  have hh (i : Fin m) :
      pd i (pd i (spread R u)) = R⁻¹^2 • spread R (pd i (pd i u)) := by
    rw [spread_pd]
    have hd := (spread_test (partial_test hu i) hr).1.differentiable (by simp)
    have h : pd i (R⁻¹ • spread R (pd i u)) = R⁻¹ • pd i (spread R (pd i u)) := by
      funext x
      change fderiv ℝ (R⁻¹ • spread R (pd i u)) x (EuclideanSpace.single i 1) = _
      rw [fderiv_const_smul (hd x)]
      rfl
    rw [h,spread_pd,smul_smul,sq]
  unfold lap
  simp_rw [hh]
  funext x
  simp only [Finset.sum_apply,spread,Function.comp_apply,Pi.smul_apply,Finset.smul_sum]

theorem spread_mass (hr : 0 < R) (a : ℝ) (u : E m → ℝ) :
    mass (a • spread R u) = a^2 * (R^m * mass u) := by
  have hh := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E m))
    (fun x => u x^2) hr.le
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at hh
  simp only [mass,Pi.smul_apply,smul_eq_mul,spread,Function.comp_apply,mul_pow,integral_const_mul,hh]

/-- One of the sine and cosine tests has a small relative residual.
Their summed squared norms remove the need for a lower bound on either mode. -/
theorem seed_exists [NeZero m] (hq : 0 < q) (hq' : q ≤ 1) (hs : 0 < s) :
    ∃ R C : ℝ, 0 < R ∧ Nonempty (Seed (ball (0:E m) R) q s C) := by
  let j : Fin m := 0
  let p := √(1-q^2)
  have hp : p^2 + q^2 = 1 := by unfold p; rw [sq_sqrt (by nlinarith)]; ring
  let b : ContDiffBump (0 : E m) := ⟨1,2,by norm_num,by norm_num⟩
  let u : E m → ℝ := b
  have hu : u ∈ testFunctions univ := ⟨b.contDiff,b.hasCompactSupport,subset_univ _⟩
  have hm : 0 < mass u := mass_positive hu (by
    intro h
    have he := congrFun h 0
    have hz : u 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by
      change (0:ℝ) ≤ 1; norm_num))
    exact one_ne_zero (hz.symm.trans he))
  let F := fun x : ℝ => (1+s)^2*((x^2)^2*mass (lap u)+4*p^2*x^2*mass (pd j u))
  have hc : Continuous F := by unfold F; fun_prop
  have ht : Tendsto (fun r : ℝ => F r⁻¹) atTop (𝓝 (F 0)) :=
    (hc.tendsto 0).comp tendsto_inv_atTop_zero
  have hh : F 0 < (s*q^2)^2 * mass u := by
    simp only [F,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero]
    positivity
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_lt_const hh)).exists
  have hv := spread_test hu hr
  obtain ⟨R,hR⟩ := hv.2.1.isCompact.isBounded.subset_ball (0:E m)
  have hb : spread r u ∈ testFunctions (ball 0 (max R 1)) :=
    ⟨hv.1,hv.2.1,hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have eq : mass (spread r u) = r^m * mass u := by simpa using spread_mass hr 1 u
  have hx : (1+s)^2 * (mass (lap (spread r u)) + 4*p^2*mass (pd j (spread r u))) <
      (s*q^2)^2 * mass (spread r u) := by
    rw [eq,spread_lap hu hr,spread_pd,spread_mass hr,spread_mass hr]
    change F r⁻¹ < _ at h
    unfold F at h
    linarith only [mul_lt_mul_of_pos_right h (show 0 < r^m by positivity)]
  obtain ⟨C,hC⟩ := seed_of_pair hb hp hq hs j hx
  exact ⟨max R 1,C,by positivity,hC⟩

end DrumProof.Grid.Frequency
