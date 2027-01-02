-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AnchorTrial
public import DrumProof.StableFamilies
public import DrumProof.VaryingDilates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open scoped symmDiff
variable {d : ℕ} {U : Set (E d)} {e : E d} {r : ℝ}

/-- A small increase of frequency admits compact strict trials of the
closed count. Positive frequency permits simultaneous dilation of both sets. -/
theorem stable_rate (hd : 1 ≤ d) (hU : Drum U) (he : ‖e‖ = 1) (hr : 0 < r)
    (hu : UnitStable (dilateSet r U) e)
    {V : ℕ → Set (E d)} (hv : ∀ i, Drum (V i))
    (hV : Tendsto (fun i => volume (V i ∆ U)) atTop (𝓝 0))
    {L k : ℕ → ℝ} (hL : ∀ i, 0 < L i) (hL' : Tendsto L atTop atTop)
    (hk : ∀ i, 0 < k i) (hk' : Tendsto k atTop (𝓝 r)) :
    ∀ᶠ i in atTop, countRate (V i) e (L i) (k i) < weyl d * vol U * k i^d := by
  let s := fun i => k i + 1 / ((i:ℝ)+1)
  have hs (i) : k i < s i := lt_add_of_pos_right _ (by positivity)
  have hp (i) := (hk i).trans (hs i)
  have ht : Tendsto s atTop (𝓝 r) := by
    simpa only [add_zero] using hk'.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b,hb,htrial⟩ := hu _ (fun i => (hv i).dilate (hp i))
    (Slice.varying_dilates hU hv hV hr hp ht) L hL hL'
  rw [vol_dilateSet hr,mul_comm (r^d),← mul_assoc] at hb
  have hlimit := (hk'.pow d).const_mul (weyl d * vol U)
  filter_upwards [htrial,hlimit.eventually (lt_mem_nhds hb)] with i hi hi'
  apply lt_of_le_of_lt _ hi'
  apply hi
  rw [Slice.stretch_dilate_comm _ _ _ _ (hp i).ne']
  exact trial_above hd (stretched_drum (hv i) he (hL i)) (hk i) (hs i)

theorem stable_singleton (hd : 1 ≤ d) (hU : Drum U) (he : ‖e‖ = 1)
    (h : ∀ r > 0, UnitStable (dilateSet r U) e) : StableFamily U {e} := by
  intro a ha _ _ _ L k hL hl r hr hk ht
  have heq : a = fun _ => e := funext fun i => ha i
  subst a
  have hv : Tendsto (fun _ : ℕ => volume (U ∆ U)) atTop (𝓝 0) := by simp
  filter_upwards [stable_rate hd hU he hr (h r hr) (V := fun _ => U) (fun _ => hU)
    hv hL hl hk ht] with i hi
  exact deficit_pos_of_rate he (hL i) hi

theorem stable_directions (hd : 1 ≤ d) (hU : Drum U)
    (h : ∀ (e : E d), ‖e‖ = 1 → ∀ r > 0,
      UnitStable (dilateSet r (Planar.turn e e ⁻¹' U)) e) :
    StableFamily U (sphere 0 1) := by
  intro a ha e he ht L k hL hl r hr hk hkr
  have he' : ‖e‖ = 1 := by simpa using he
  have hav (i) : ‖a i‖ = 1 := by simpa using ha i
  let V := Planar.turn e e ⁻¹' U
  have hv : Drum V := Planar.drum_preimage hU _
  have hvol : vol V = vol U := congrArg ENNReal.toReal
    ((Planar.turn e e).measurePreserving.measure_preimage hU.1.measurableSet.nullMeasurableSet)
  have hlim := stable_rate hd hv he' hr (h e he' r hr)
    (V := fun i => Planar.turn e (a i) ⁻¹' U) (fun _ => Planar.drum_preimage hU _)
    (Planar.rotated_convergence hU he' ht) hL hl hk hkr
  filter_upwards [hlim] with i hi
  rw [Planar.rate_rotate,Planar.turn_axis he' (hav i),hvol] at hi
  exact deficit_pos_of_rate (hav i) (hL i) hi

end DrumProof.Grid.Frequency
