-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BandIntegral
public import DrumProof.BarrierStrip
public import DrumProof.Restriction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real LowBand
open scoped ENNReal

variable {Ξ Y H F W : Type} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {κ : Measure Ξ} {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {domain : Submodule ℝ H} {P : H →ₗ[ℝ] F} {R : H →ₗ[ℝ] W}
    {g : H →ₗ[ℝ] Ξ → ℂ}

def row (κ : Measure Ξ) (k u : Ξ → ℂ) : ℝ :=
  (∫ t, k t * u t ∂κ).re

theorem row_bound {k u : Ξ → ℂ} (hk : MemLp k 2 κ) (hu : MemLp u 2 κ) :
    row κ k u ^ 2 ≤ (∫ t, ‖k t‖^2 ∂κ) * (∫ t, ‖u t‖^2 ∂κ) := by
  have h := (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm
    (fun t => k t * u t) (μ := κ))
  simp_rw [norm_mul] at h
  have hc := DrumProof.Barrier.cross_bound hk.norm hu.norm
  simp only [abs_of_nonneg (norm_nonneg _)] at hc
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (h.trans hc) 2
  rw [sq_abs,mul_pow,sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  exact hsq

theorem row_sum {k : Ξ → ℂ} (hk : MemLp k 2 κ) {n : ℕ} (v : Fin n → H)
    (hv : ∀ i, MemLp (g (v i)) 2 κ) (c : Fin n → ℝ) :
    row κ k (g (∑ i, c i • v i)) = ∑ i, c i * row κ k (g (v i)) := by
  have e : (fun t => k t * g (∑ i, c i • v i) t) =
      fun t => ∑ i, c i • (k t * g (v i) t) := by
    funext t
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Finset.mul_sum,mul_smul_comm]
  unfold row
  have hi (i) : Integrable (fun t => c i • (k t * g (v i) t)) κ :=
    (hk.integrable_mul (hv i)).smul (c i)
  rw [e,integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_smul,Complex.re_sum,Complex.smul_re,smul_eq_mul]

private theorem row_bessel (hg : ∀ v ∈ domain, MemLp (g v) 2 κ)
    (hb : ∀ v ∈ domain, (∫ t, ‖g v t‖^2 ∂κ) ≤ ‖P v‖^2)
    {k : Ξ → ℂ} (hk : MemLp k 2 κ) {n : ℕ} (v : Fin n → H)
    (hv : ∀ i, v i ∈ domain) (hs : Short P v) :
    ∑ i, row κ k (g (v i)) ^ 2 ≤ ∫ t, ‖k t‖^2 ∂κ := by
  let c := fun i => row κ k (g (v i))
  let w := ∑ i, c i • v i
  have hw : w ∈ domain := Submodule.sum_mem _ fun i _ => domain.smul_mem _ (hv i)
  have he : row κ k (g w) = ∑ i, c i ^ 2 := by
    unfold w
    rw [row_sum hk v (fun i => hg _ (hv i)) c]
    simp only [sq,c]
  have ht := (row_bound hk (hg _ hw)).trans (mul_le_mul_of_nonneg_left
    ((hb _ hw).trans (hs c)) (integral_nonneg fun _ => sq_nonneg _))
  rw [he] at ht
  change ∑ i, c i ^ 2 ≤ _
  rcases (show 0 ≤ ∑ i, c i ^ 2 by exact Finset.sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h|h
  · rw [← h]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [sq] at ht
  exact le_of_mul_le_mul_right ht h

/-- A real Fourier restriction from a weighted complex amplitude. The output
measure may charge a union of faces. Its only cost here is its total mass. -/
theorem fourier_trace [IsFiniteMeasure ν] (k : Y → Ξ → ℂ)
    (hg : ∀ v ∈ domain, MemLp (g v) 2 κ)
    (hb : ∀ v ∈ domain, (∫ t, ‖g v t‖^2 ∂κ) ≤ ‖P v‖^2)
    (hk : ∀ y, MemLp (k y) 2 κ) {C : ℝ}
    (hc : ∀ y, (∫ t, ‖k y t‖^2 ∂κ) ≤ C)
    (hi : ∀ v ∈ domain, Integrable (fun y => row κ (k y) (g v) ^ 2) ν)
    (he : ∀ v ∈ domain, ‖R v‖^2 = ∫ y, row κ (k y) (g v) ^ 2 ∂ν) :
    TraceBound domain P R (C * ν.real univ) := by
  intro n v hv hs
  have he' i := he _ (hv i)
  simp_rw [he']
  rw [← integral_finsetSum _ (fun i _ => hi _ (hv i))]
  apply (integral_mono (integrable_finsetSum _ fun i _ => hi _ (hv i))
    (integrable_const C) fun y => (row_bessel hg hb (hk y) v hv hs).trans (hc y)).trans_eq
  rw [integral_const,smul_eq_mul,mul_comm]

end DrumProof.Grid.Frequency
