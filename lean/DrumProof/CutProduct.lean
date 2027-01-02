-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketModulation
public import DrumProof.SmoothSeparator
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter
open scoped ContDiff

variable {m : ℕ} {D G : Set (E m)} {u θ : E m → ℝ} {L : ℝ}

theorem cut_product (ht : θ ∈ testFunctions G) (hu : u ∈ testFunctions D) :
    θ * u ∈ testFunctions D :=
  ⟨ht.1.mul hu.1,hu.2.1.mul_left,tsupport_mul_subset_right.trans hu.2.2⟩

theorem cut_partial (ht : θ ∈ testFunctions G) (hu : u ∈ testFunctions D)
    (i : Fin m) (x : E m) :
    pd i (θ*u) x = θ x * pd i u x + pd i θ x * u x := by
  have h := ((ht.1.differentiable (by simp)) x).hasFDerivAt.mul
    ((hu.1.differentiable (by simp)) x).hasFDerivAt
  unfold pd
  rw [h.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem cut_grad_integrable (hu : u ∈ testFunctions D) : Integrable (gradSq u) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have h := partial_test hu i
  exact (show MemLp (pd i u) 2 from
    h.1.continuous.memLp_of_hasCompactSupport h.2.1).integrable_sq

private theorem cut_pd_bound (ht : θ ∈ testFunctions G)
    (hb : ∀ i x, |pd i θ x| ≤ L) (i : Fin m) (x : E m) :
    (pd i θ x)^2 * u x^2 ≤ L^2 * G.indicator (fun y => u y^2) x := by
  by_cases h : x ∈ G
  · rw [indicator_of_mem h]
    exact mul_le_mul_of_nonneg_right ((sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (hb i x) 2)) (sq_nonneg _)
  have hz : pd i θ x = 0 := by
    by_contra hn
    exact h ((partial_test ht i).2.2 (subset_tsupport _ hn))
  simp [hz,h]

/-- A single multiplier on smooth tests. The error is charged only
where the multiplier is supported. -/
theorem cut_energy_bound (hG : MeasurableSet G) (ht : θ ∈ testFunctions G)
    (ha : ∀ x, |θ x| ≤ 1) (hb : ∀ i x, |pd i θ x| ≤ L)
    (hu : u ∈ testFunctions D) :
    energy (θ*u) ≤ 2*energy u + 2*(m*L^2)*(∫ x in G, u x^2) := by
  have hm : MemLp u 2 := hu.1.continuous.memLp_of_hasCompactSupport hu.2.1
  unfold energy
  rw [← integral_indicator hG,← integral_const_mul,← integral_const_mul,
    ← integral_add ((cut_grad_integrable hu).const_mul _)
      ((hm.integrable_sq.indicator hG).const_mul _)]
  refine integral_mono (cut_grad_integrable (cut_product ht hu))
    (((cut_grad_integrable hu).const_mul _).add ((hm.integrable_sq.indicator hG).const_mul _)) ?_
  intro x
  let b := G.indicator (fun y => u y^2) x
  have he (i : Fin m) : (pd i (θ*u) x)^2 ≤ 2*(pd i u x)^2 + 2*(L^2*b) := by
    rw [cut_partial ht hu]
    have h := mul_le_mul_of_nonneg_right
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (ha x) 2))
      (sq_nonneg (pd i u x))
    have hh : (pd i θ x)^2 * u x^2 ≤ L^2*b := cut_pd_bound ht hb i x
    linarith only [h,hh,sq_nonneg (θ x*pd i u x - pd i θ x*u x)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold gradSq b
  ring

/-- Polarization cancels the terms with one derivative on the
multiplier, leaving a square-gradient error. -/
theorem cut_energy_pair (hG : MeasurableSet G) (ht : θ ∈ testFunctions G)
    (hb : ∀ i x, |pd i θ x| ≤ L) (hu : u ∈ testFunctions D) :
    2*energy (θ*u) + energy u + energy (θ*(θ*u)) ≤
      energy (u + θ*(θ*u)) + 2*(m*L^2)*(∫ x in G, u x^2) := by
  have hm : MemLp u 2 := hu.1.continuous.memLp_of_hasCompactSupport hu.2.1
  have hv := cut_product ht hu
  have hw := cut_product ht hv
  have hs := (testFunctions D).add_mem hu hw
  have hi : Integrable (fun x => 2 * gradSq (θ*u) x + gradSq u x) :=
    ((cut_grad_integrable hv).const_mul 2).add (cut_grad_integrable hu)
  unfold energy
  rw [← integral_indicator hG,← integral_const_mul,← integral_const_mul,
    ← integral_add ((cut_grad_integrable hv).const_mul 2) (cut_grad_integrable hu),
    ← integral_add hi (cut_grad_integrable hw),
    ← integral_add (cut_grad_integrable hs) ((hm.integrable_sq.indicator hG).const_mul _)]
  refine integral_mono (hi.add (cut_grad_integrable hw))
    ((cut_grad_integrable hs).add ((hm.integrable_sq.indicator hG).const_mul _)) ?_
  intro x
  have he (i : Fin m) :
      2*(pd i (θ*u) x)^2 + (pd i u x)^2 + (pd i (θ*(θ*u)) x)^2 ≤
      (pd i (u + θ*(θ*u)) x)^2 + 2*(L^2 * G.indicator (fun y => u y^2) x) := by
    have hp : pd i (u + θ*(θ*u)) = pd i u + pd i (θ*(θ*u)) := by
      simpa using pd_add hu hw 1 i
    rw [hp, Pi.add_apply,cut_partial ht hv,cut_partial ht hu,Pi.mul_apply]
    linarith only [cut_pd_bound (u := u) ht hb i x]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  unfold gradSq
  linarith only [h]

end DrumProof.Grid.Frequency
