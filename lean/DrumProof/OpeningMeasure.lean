-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.OuterPortion
public import DrumProof.WallForm
public import DrumProof.SmoothWallCut
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier
variable {m : ℕ} {K S : Set (E m)} {u : E m → ℝ}
    {σ : Measure (E m)} [IsFiniteMeasure σ] {ζ b R : ℝ}

/-- Missing core volume and the part of the walls open in the section. -/
def openingMeasure (K S : Set (E m)) (σ : Measure (E m)) :=
  volume.restrict (S \ K) + σ.restrict S

theorem opening_finite (hf : volume S ≠ ⊤) (K : Set (E m)) (σ : Measure (E m))
    [IsFiniteMeasure σ] : IsFiniteMeasure (openingMeasure K S σ) := by
  let _ : IsFiniteMeasure (volume.restrict (S \ K)) :=
    ⟨by simpa using measure_lt_top_mono (show S \ K ⊆ S from sdiff_subset) hf.lt_top⟩
  unfold openingMeasure
  infer_instance

theorem opening_cost (hf : volume S ≠ ⊤) (K : Set (E m)) (σ : Measure (E m))
    [IsFiniteMeasure σ] :
    (openingMeasure K S σ).real univ = vol (S \ K) + σ.real S := by
  have hh : volume (S \ K) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hf
  simp [openingMeasure,Measure.real,vol,ENNReal.toReal_add hh (measure_ne_top σ S)]

theorem opening_lower (K S : Set (E m)) (σ : Measure (E m)) :
    volume.restrict (S \ K) ≤ openingMeasure K S σ :=
  Measure.le_add_right le_rfl

theorem opening_mass (hK : MeasurableSet K) (hS : MeasurableSet S)
    (hu : u ∈ testFunctions S) (σ : Measure (E m)) [IsFiniteMeasure σ] :
    (∫ x, u x ^ 2 ∂openingMeasure K S σ) =
      (∫ x in Kᶜ, u x ^ 2) + ∫ x, u x ^ 2 ∂σ := by
  have hm : MemLp u 2 σ := hu.1.continuous.memLp_of_hasCompactSupport hu.2.1
  have hi := hm.integrable_sq
  rw [openingMeasure,integral_add_measure (test_square hu).integrableOn hi.integrableOn,
    ← integral_indicator (hS.diff hK),← integral_indicator hS,← integral_indicator hK.compl]
  have h0 (x : E m) (hx : x ∉ S) : u x = 0 := by
    by_contra hn
    exact hx (hu.2.2 (subset_tsupport u hn))
  congr 1
  · apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ S <;> by_cases k : x ∈ K <;> simp [h,k,h0]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ S <;> simp [h,h0]

/-- A separated wall measure is used only through this directional
bound on the outer frequency portion of a smooth test. -/
def OuterBound (e : E m) (σ : Measure (E m)) : Prop :=
  ∀ {S : Set (E m)} {u : E m → ℝ}, u ∈ testFunctions S → ∀ R : ℝ, 2 ≤ R →
    let A := {ξ : E m | R < ‖ξ‖}
    (∫ x, portion A u x ^ 2 ∂σ) ≤ (∫ x, portion A u x ^ 2) +
      2*(√(∫ x, portion A u x ^ 2) * √(∫ x, portion A (along e u) x ^ 2))

theorem outer_bound {e : E m} (he : ‖e‖ = 1) (hw : OuterBound e σ)
    (hS : MeasurableSet S) (hu : u ∈ testFunctions S) (K : Set (E m))
    (hR : 2 ≤ R) (hζ : 0 < ζ) (hc : 256 ≤ R * ζ^2) (hb : 0 ≤ b) :
    (∫ x, portion {ξ : E m | R < ‖ξ‖} u x ^ 2 ∂openingMeasure K S σ) ≤
      (ζ/4)^2*(multiplier weight u + wallPenalty b (openingMeasure K S σ) u) := by
  let A := {ξ : E m | R < ‖ξ‖}
  let U := ∫ x, portion A u x ^ 2 ∂openingMeasure K S σ
  let G := multiplier weight u + wallPenalty b (openingMeasure K S σ) u
  have hu₀ : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hg : multiplier weight u ≤ G := le_add_of_nonneg_right (wall_penalty_nonneg hb _ _)
  have hg₀ : 0 ≤ G := le_trans (integral_nonneg fun _ =>
    mul_nonneg (weight_nonneg _) (sq_nonneg _)) hg
  have h1 := (portion_energy hu (outer_meas m R)).1
  obtain ⟨v,hv,hv'⟩ := section_test hS hu
  have h2 : Integrable (fun x => portion A u x ^ 2) σ := by
    rw [portion_congr hv' A]
    exact (wall_portion_mem hv (outer_meas m R) σ).integrable_sq
  have hi : U ≤ (∫ x, portion A u x ^ 2) + ∫ x, portion A u x ^ 2 ∂σ := by
    unfold U openingMeasure
    rw [integral_add_measure h1.integrableOn h2.integrableOn]
    exact add_le_add (setIntegral_le_integral h1 (Eventually.of_forall fun _ => sq_nonneg _))
      (setIntegral_le_integral h2 (Eventually.of_forall fun _ => sq_nonneg _))
  have h3 := mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ 4 by norm_num)
  have ht := tail_scale (G := √G) (U := √U)
    (A := ∫ x, portion A u x ^ 2) (B := ∫ x, portion A (along e u) x ^ 2)
    hR hζ hc (sqrt_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
    (by rw [sq_sqrt hg₀]; exact (outer_portion_mass hR hu).trans h3)
    (by rw [sq_sqrt hg₀]; exact (outer_portion_along hR he hu).trans h3)
    (by rw [sq_sqrt hu₀]; linarith only [hi,show (∫ x, portion A u x ^ 2 ∂σ) ≤ _
      from hw hu R hR])
  have heq := pow_le_pow_left₀ (sqrt_nonneg _) ht 2
  rw [sq_sqrt hu₀,mul_pow,sq_sqrt hg₀] at heq
  exact heq

end DrumProof.Grid.Frequency
