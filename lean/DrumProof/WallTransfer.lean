-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallLocalization
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase Phase.Channel Module

variable {m : ℕ} [NeZero m] {D S K : Set (E m)}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {T : FourierSpace m →ₗ[ℝ] FourierSpace m}
    {hD : MeasurableSet D} {hS : MeasurableSet S} {hK : MeasurableSet K}
    {hKD : K ⊆ D} {hKS : K ⊆ S}
    {ν μ : Measure (E m)} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {t ζ γ b c a M h : ℝ} {i j : ℕ}
    {e : E m} {σ : Measure (E m)} [IsFiniteMeasure σ] {C R : ℝ} {θ : E m → ℝ}

open scoped ContDiff

theorem wallRate_mono (m : ℕ) [NeZero m] (u γ p v r t a i j i' j' M l : ℝ)
    (ha : 0 < a) (hi : i ≤ i') (hj : j ≤ j') :
    wallRate m u γ p v r t a i j M l ≤ wallRate m u γ p v r t a i' j' M l := by
  unfold wallRate
  gcongr

/-- Transfer on a sampled section of a slab with a single ambient
metric. The two restriction costs are separate, so the opening price
can depend on the buffer width while the discarded-output price need not. -/
theorem wall_transfer [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ (LinearMap.range (T-hemisphere m))]
    (hw : WallComparison hD T σ t) (hdisc : DiscardBound hD hK T t c)
    (hcap : Cap T) (hlower : ∀ v, a * ⟪hemisphere m v,v⟫_ℝ ≤ ⟪T v,v⟫_ℝ)
    (hout : ∀ x, (sectionMetric hD).Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪hemisphere m x,x⟫_ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a) (he : ‖e‖ = 1) (houter : OuterBound e σ)
    (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (hKD : K ⊆ D) (hKS : K ⊆ S)
    (hd : volume D ≠ ⊤) (ho : IsOpen S) (hk : IsOpen K) (htube : volume (tube K 1) ≠ ⊤)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/4) (hR : 2 ≤ R)
    (hζ : 0 < ζ) (hc : 256 ≤ R * ζ^2) (hb : 16 ≤ b * ζ^2) (hb' : 1/4 ≤ b)
    (hθ : ContDiff ℝ ∞ θ) (htheta : ∀ x, 0 ≤ θ x ∧ θ x ≤ π/2 ∧ ‖gradient θ x‖ ≤ C)
    (hz : ∀ x ∈ K, θ x = 0) (hs : tsupport (fun x => cos (θ x)) ⊆ D)
    (hsmall : 3*excess t γ (1+C^2) ζ ≤ a*t/8)
    (J : ℝ) (hM : 0 ≤ M) (μ : Measure (E m)) [IsFiniteMeasure μ] (hh : 0 < h)
    (x y : V →ₗ[ℝ] sectionSpace hS)
    (hx : ∀ v, x v ∈ core hS) (hy : ∀ v, y v ∈ core hS) :
    LimitPassage (traceFamily T ((sectionMetric hS).J.comp x))
      (traceFamily T ((sectionMetric hS).J.comp y))
      (wallAction γ b (openingMeasure K S σ) J M μ h x y)
      (h * wallRate m (sectionPrice T hD) γ (vol (tube K 1)) (vol (S \ K))
        (finrank ℝ (LinearMap.range (T-hemisphere m))) t a
        (openingRate m R ζ * (vol (S \ K) + σ.real S)) (16*c/t) M (μ.real univ)) := by
  obtain ⟨i,j,hi,hj,⟨z⟩⟩ := wall_localization hw hdisc hcap hlower ht he houter hS hf
    hKD hKS hg (by linarith) hR hζ hc hb hθ htheta hz hs
  let _ := opening_finite hf K σ
  have hp := wall_interval z ht ht' ha (by positivity) hg hg' hb' hsmall hd ho hf hk htube
    (opening_lower K S σ) hout J hM μ hh x y hx hy
  refine hp.mono (mul_le_mul_of_nonneg_left ?_ hh.le)
  exact wallRate_mono m _ _ _ _ _ _ _ _ _ _ _ _ _ ha hi ((le_div_iff₀ ht).mpr hj)

end DrumProof.Grid.Frequency
