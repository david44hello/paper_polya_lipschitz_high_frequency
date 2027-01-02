-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallEigen
public import DrumProof.PlaneParseval
public import DrumProof.FreeTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric
open scoped InnerProductSpace ENNReal FourierTransform

set_option autoImplicit false

def unitCore (m : ℕ) := ball (0 : E m) (1 / (4 * π))

def firstBulk (m : ℕ) := ∫ ξ : E m, max (1 - kin ξ) 0

theorem vol_unitCore_pos (m : ℕ) : 0 < vol (unitCore m) := by
  unfold vol unitCore
  exact ENNReal.toReal_pos (measure_ball_pos (μ := volume) (0 : E m) (by positivity)).ne'
    measure_ball_lt_top.ne

theorem firstBulk_integrable (m : ℕ) :
    Integrable (fun ξ : E m => max (1 - kin ξ) 0) := by
  refine (phase_integral m).1.mono' (by unfold kin; fun_prop) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  have h := sq_le (show 0 ≤ kin ξ from sq_nonneg _)
  rwa [f,Real.sq_sqrt (le_max_right _ _)] at h

variable {m N : ℕ} {D : Set (E m)}

theorem kin_le_on_unitCore {ξ : E m} (hξ : ξ ∈ unitCore m) : kin ξ ≤ 1/4 := by
  rw [unitCore,mem_ball_zero_iff] at hξ
  have ht := (lt_div_iff₀ (by positivity : 0 < 4 * π)).mp hξ
  have hh : 2 * π * ‖ξ‖ ≤ 1/2 := by linarith
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans (by norm_num)

private theorem occupied_pointwise (V : ℝ) (p : E m → ℝ) (ξ : E m)
    (hp : 0 ≤ p ξ) (hd : 0 ≤ V - p ξ) :
    (1 - kin ξ) * p ξ + 3/4 * (unitCore m).indicator (fun y => V - p y) ξ ≤
      max (1 - kin ξ) 0 * V := by
  calc
    _ ≤ max (1 - kin ξ) 0 * p ξ + max (1 - kin ξ) 0 * (V - p ξ) := by
      refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) ?_
      by_cases hξ : ξ ∈ unitCore m
      · rw [indicator_of_mem hξ]
        exact mul_le_mul_of_nonneg_right
          (le_trans (by linarith only [kin_le_on_unitCore hξ]) (le_max_left _ _)) hd
      rw [indicator_of_notMem hξ,mul_zero]
      exact mul_nonneg (le_max_right _ _) hd
    _ = _ := by ring

/-- Each normalized mode contributes its occupied mass by Plancherel.
The unoccupied mass on the core and the mode remainders are paid together. -/
theorem occupied_loss (hD : MeasurableSet D) (hf : volume D ≠ ⊤)
    (e : Fin N → sectionSpace hD) (he : Orthonormal ℝ e)
    (lam r : Fin N → ℝ) (hlam : ∀ i, lam i ≤ 1) (_hr : ∀ i, 0 ≤ r i)
    (hi : ∀ i, Integrable (fun ξ => kin ξ * ‖𝓕 (toC (e i).val) ξ‖^2))
    (henergy : ∀ i, (∫ ξ, kin ξ * ‖𝓕 (toC (e i).val) ξ‖^2) + r i ≤ lam i)
    (hd : ∀ ξ, 0 ≤ vol D - ∑ i, ‖𝓕 (toC (e i).val) ξ‖^2) :
    let d := fun ξ => vol D - ∑ i, ‖𝓕 (toC (e i).val) ξ‖^2
    IntegrableOn d (unitCore m) ∧
      3/4 * (∫ ξ in unitCore m, d ξ) + ∑ i, r i ≤ firstBulk m * vol D - Barrier.first lam := by
  intro d
  let a (i : Fin N) (ξ : E m) := ‖𝓕 (toC (e i).val) ξ‖^2
  have ha (i : Fin N) : Integrable (a i) ∧ (∫ ξ, a i ξ) = 1 := by
    have h₁ : Integrable (toC (e i).val) :=
      Complex.ofRealCLM.integrable_comp (section_integrable hD hf _)
    obtain ⟨hint,heq⟩ := plancherel_core h₁ (Complex.ofRealCLM.comp_memLp (e i).val)
    refine ⟨hint,heq.trans ?_⟩
    have hn : ‖(e i).val‖ = 1 := he.1 i
    rw [← one_pow 2,← hn,output_sq (EventuallyEq.rfl : ⇑(e i).val =ᵐ[volume] (e i).val)]
    simp [toC]
  have hcore : MeasurableSet (unitCore m) := measurableSet_ball
  have hc : IntegrableOn (fun _ : E m => vol D) (unitCore m) :=
    integrableOn_const measure_ball_lt_top.ne
  have hid : IntegrableOn d (unitCore m) :=
    hc.sub (integrable_finsetSum Finset.univ fun i _ => (ha i).1.integrableOn)
  refine ⟨hid,?_⟩
  let g (i : Fin N) (ξ : E m) := a i ξ - kin ξ * a i ξ
  have hg (i : Fin N) : Integrable (g i) := (ha i).1.sub (hi i)
  have hm : Barrier.first lam + ∑ i, r i ≤ ∫ ξ, ∑ i, g i ξ := by
    rw [Barrier.first,← Finset.sum_add_distrib,integral_finsetSum _ (fun i _ => hg i)]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold g
    rw [integral_sub (ha i).1 (hi i),(ha i).2,Barrier.mass,max_eq_left (sub_nonneg.mpr (hlam i))]
    linarith only [henergy i]
  have hs := integrable_finsetSum Finset.univ (fun i _ => hg i)
  have ht := (hid.integrable_indicator hcore).const_mul (3/4 : ℝ)
  have hb := (firstBulk_integrable m).mul_const (vol D)
  have h := integral_mono (hs.add ht) hb (fun ξ => by
    change (∑ i, g i ξ) + 3/4 * (unitCore m).indicator d ξ ≤ max (1 - kin ξ) 0 * vol D
    have hp : 0 ≤ ∑ i, a i ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hx := occupied_pointwise (vol D) (fun y => ∑ i, a i y) ξ hp (hd ξ)
    simp only [g,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [sub_mul,one_mul] at hx
    exact hx)
  simp only [Pi.add_apply] at h
  rw [integral_add hs ht,integral_const_mul,integral_indicator hcore,integral_mul_const] at h
  unfold firstBulk
  linarith only [hm,h]

end DrumProof.Grid.Frequency
