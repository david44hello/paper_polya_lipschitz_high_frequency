-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MovingPrice
public import DrumProof.CoarseTail
public import DrumProof.WallForm
public import DrumProof.WallBand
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

def tailConstant (m : ℕ) [NeZero m] := Classical.choose (coarseTail m)

theorem tailConstant_pos (m : ℕ) [NeZero m] : 0 < tailConstant m :=
  (Classical.choose_spec (coarseTail m)).1

def tubeRate (m : ℕ) [NeZero m] (t p v : ℝ) :=
  tailConstant m * (t * (1+|log t|)^(m+3) * p + v)

theorem wall_index (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hK : MeasurableSet K) (hks : K ⊆ S) (htube : volume (tube K 1) ≠ ⊤)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : γ ≤ 1/4) (hb : 1/4 ≤ b)
    (hν : volume.restrict (S \ K) ≤ ν) :
    (∀ s : ℝ, 0 < s → ∃ d, Projection.IndexLE (core hS) (wallForm γ b ν) (rawOperator hS) s d) ∧
    IntegrableOn (fun s => (shifted (core hS) (wallForm γ b ν) (rawOperator hS) s : ℝ)) (Ioo 0 t) ∧
    (∫ s in Ioo (0:ℝ) t, (shifted (core hS) (wallForm γ b ν) (rawOperator hS) s : ℝ)) ≤
      tubeRate m t (vol (tube K 1)) (vol (S \ K)) := by
  obtain ⟨h₁,h₂,h₃⟩ := coarseTail_compare (K := K) (L := wallForm γ b ν) hS hf
    (le_refl (core hS)) (fun _ hv => wall_le_section hv hg hb hν) t
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  rw [coarseTube_eq] at htube ⊢
  exact (Classical.choose_spec (coarseTail m)).2 hK hS hks hf htube ht ht'

def wallRate (m : ℕ) [NeZero m] (u γ p v r t a i j M l : ℝ) :=
  u + π*weyl (m+1)*v + 2*γ*(bandPrice m * (4*(p+v)) + 4*r) +
    2*(tubeRate m t p v + t*r + (1/a)*(i+j)) + 2*(M*(lowCost m*l)/a)

theorem wall_basis (ht : Cap T) (hD : MeasurableSet D) (hd : volume D ≠ ⊤)
    (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hk : IsOpen K) (hkd : K ⊆ D) (hks : K ⊆ S) (htube : volume (tube K 1) ≠ ⊤)
    (hout : ∀ x, (sectionMetric hD).Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪hemisphere m x,x⟫_ℝ) (J : ℝ) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ (sectionSpace hS)) (u w : ℝ),
      (∀ i, ∃ r : ℝ, 0 ≤ r ∧ (sectionMetric hS).cut T (e i) = r • e i) ∧
      HasSum (fun i => ⟪(sectionMetric hS).cut T (e i),e i⟫_ℝ) u ∧
      HasSum (fun i => ⟪bandOp J hS ((sectionMetric hS).cut T (e i)),e i⟫_ℝ) w ∧
      u ≤ sectionPrice T hD + π * weyl (m+1)*vol (S \ K) ∧
      w ≤ bandPrice m * (4*(vol (tube K 1)+vol (S \ K))) +
        4*finrank ℝ (LinearMap.range (T-hemisphere m)) := by
  let _ : FiniteDimensional ℝ (LinearMap.range (T-(sectionMetric hS).free)) :=
    inferInstanceAs (FiniteDimensional ℝ (LinearMap.range (T-hemisphere m)))
  obtain ⟨ι,_,e,he,hu⟩ := section_diagonal T ht hS hf
  obtain ⟨w,hw,hw'⟩ := wall_band_trace (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
    hS hf hk hks htube J ht e
  exact ⟨ι,e,_,w,he,hu,hw,moving_price T ht hD hS hd hf hkd hout,hw'⟩

end DrumProof.Grid.Frequency
