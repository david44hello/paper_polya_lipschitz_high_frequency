-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallRate
public import DrumProof.PotentialPassage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase Phase.Channel Module

variable {m : ℕ} [NeZero m] {D S K : Set (E m)}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {T : FourierSpace m →ₗ[ℝ] FourierSpace m}
    [FiniteDimensional ℝ (LinearMap.range (T-hemisphere m))]
    {hD : MeasurableSet D} {hS : MeasurableSet S} {hK : MeasurableSet K}
    {hKD : K ⊆ D} {hKS : K ⊆ S}
    {ν μ : Measure (E m)} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {t ζ γ b c a M h : ℝ} {i j : ℕ}

/-- The cost for one physical comparison interval including the low
potential. Only the localization and the ambient wall comparison are
needed in addition to the geometric and parameter bounds. -/
theorem wall_interval [FiniteDimensional ℝ V]
    (z : Localization (coreMaps hD hS hK hKD hKS) T (core hS)
      (wallForm γ b ν) (wallControl b ν) a t ζ γ c i j)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) (hc : 0 ≤ c)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/4) (hb : 1/4 ≤ b)
    (hsmall : 3*excess t γ c ζ ≤ a*t/8)
    (hd : volume D ≠ ⊤) (ho : IsOpen S) (hf : volume S ≠ ⊤) (hk : IsOpen K)
    (htube : volume (tube K 1) ≠ ⊤) (hν : volume.restrict (S \ K) ≤ ν)
    (hout : ∀ x, (sectionMetric hD).Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪hemisphere m x,x⟫_ℝ)
    (J : ℝ) (hM : 0 ≤ M) (μ : Measure (E m)) [IsFiniteMeasure μ] (hh : 0 < h)
    (x y : V →ₗ[ℝ] sectionSpace hS)
    (hx : ∀ v, x v ∈ core hS) (hy : ∀ v, y v ∈ core hS) :
    LimitPassage (traceFamily T ((sectionMetric hS).J.comp x))
      (traceFamily T ((sectionMetric hS).J.comp y)) (wallAction γ b ν J M μ h x y)
      (h * wallRate m (sectionPrice T hD) γ (vol (tube K 1)) (vol (S \ K))
        (finrank ℝ (LinearMap.range (T-hemisphere m))) t a i j M (μ.real univ)) := by
  let _ : FiniteDimensional ℝ (LinearMap.range (T-(sectionMetric hS).free)) :=
    inferInstanceAs (FiniteDimensional ℝ (LinearMap.range (T-hemisphere m)))
  obtain ⟨ι,e,u,w,he,hu,hw,hu',hw'⟩ := wall_basis z.cap hD hd hS hf hk hKD hKS htube hout J
  obtain ⟨hfin,hi,hidx⟩ := wall_index hS hf hK hKS htube ht ht' hg' hb hν
  obtain ⟨P,R,hP,_,hcost,heq⟩ := wall_potential hS hf γ b ν J M μ
  have hn (v : sectionSpace hS) : γ*⟪bandOp J hS v,v⟫_ℝ ≤ 1/2*‖v‖^2 := by
    have hv := (real_inner_le_norm (bandOp J hS v) v).trans
      (mul_le_mul_of_nonneg_right (band_contract J hS v) (norm_nonneg v))
    rw [← sq] at hv
    exact mul_le_mul (by linarith) hv (band_positive J hS v) (by norm_num)
  have h₀ := z.interval ht ha hc hg hsmall hfin hi (core_dense hS ho) (wall_quad hS hf γ b ν)
    e he hu (bandOp J hS) (band_symm J hS) (band_positive J hS) hn hw P R hP hcost hM hh x y hx hy
  rw [heq] at h₀
  refine h₀.mono (mul_le_mul_of_nonneg_left ?_ hh.le)
  unfold wallRate
  exact add_le_add (add_le_add (add_le_add hu' (mul_le_mul_of_nonneg_left hw' (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hidx le_rfl) le_rfl)
      (by norm_num))) le_rfl

end DrumProof.Grid.Frequency
