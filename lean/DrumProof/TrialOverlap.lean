-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.OverlapBallTrace
public import DrumProof.FourierPair
public import DrumProof.ShiftMass
public import DrumProof.Axis
public import DrumProof.Subdivision
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace BV
open Rough
open scoped symmDiff
variable {d : ℕ} {U O : Set (E d)} {e : E d} {f : Frame e} {C : ℝ}
    {μ : Measure (E d)} {n : E d → E d}
    {ν : ℝ → Measure (E (d-1))} {σ : E (d-1) → Measure ℝ}

def overlapCost (d : ℕ) := 256 * vol (ball (0:E d) 16)

theorem overlapCost_pos (d : ℕ) : 0 < overlapCost d :=
  mul_pos (by norm_num) (Drum.vol_pos ⟨isOpen_ball,nonempty_ball.mpr (by norm_num),
    measure_ball_lt_top.ne⟩)

/-- A finite collection of constraints on the part in the overlap is
injective on any trial space at energy 3/2. -/
theorem trial_overlap {q : E d} (hu : Drum U) (hq : ‖q‖ ≤ 1)
    {j : ℕ} (ht : Trial U (3/2) j) :
    (j:ℝ) ≤ overlapCost d * vol (U ∩ shift U q) := by
  let Z := U ∩ shift U q
  have hz : MeasurableSet Z := hu.1.measurableSet.inter (by
    rw [shift_preimage]
    exact hu.1.measurableSet.preimage (measurable_id.add measurable_const))
  obtain ⟨l,A,hl,ha⟩ := ball_rank hz (measure_ne_top_of_subset inter_subset_left hu.2.2)
  obtain ⟨V,hV,hv,hn,he⟩ := ht
  have hmem (u : V) := test_memLp (hv u.property)
  let T : V →ₗ[ℝ] RealSpace d :=
    { toFun := fun u => (hmem u).toLp u.val
      map_add' := fun u v => by rw [← MemLp.toLp_add (hmem u) (hmem v)]; rfl
      map_smul' := fun c u => by
        rw [RingHom.id_apply,← MemLp.toLp_const_smul c (hmem u)]
        rfl }
  have ht' (u : V) : T u ∈ sectionSpace hu.1.measurableSet := by
    apply (section_iff _ _).mpr
    filter_upwards [(hmem u).coeFn_toLp] with x hx
    intro hn
    exact hx.trans (by_contra fun hx' => hn ((hv u.property).2.2
      (subset_tsupport _ (Function.mem_support.mpr hx'))))
  let L := A.comp ((pickup hu.1.measurableSet hz).comp (T.codRestrict _ ht'))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu'
    by_contra hn'
    have hne : u.val ≠ 0 := fun h => hn' (Subtype.ext h)
    have h₁ := shift_mass hu hq (hv u.property) (he _ u.property hne)
    have h₂ := ha (pickup hu.1.measurableSet hz (T.codRestrict _ ht' u)) hu'
    have h₃ := pair hz (hv u.property) (he _ u.property hne)
      (v := T u) (hmem u).coeFn_toLp h₂
    linarith only [h₁,h₃,mass_positive (hv u.property) hne]
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [hn,finrank_pi,Fintype.card_fin] at hd
  exact (Nat.cast_le.mpr hd).trans hl

theorem overlap_bound (hd : 1 ≤ d) (hu : Drum U) (he : ‖e‖ = 1)
    {k T : ℝ} (hk : 0 < k) (ht : 0 < T) (hkt : k*T ≤ 1) :
    (count U (k^2):ℝ) ≤ overlapCost d * k^d * overlap U e T := by
  have hU := hu.dilate hk
  have hq : ‖(k*T) • e‖ ≤ 1 := by
    rwa [norm_smul,Real.norm_of_nonneg (mul_pos hk ht).le,he,mul_one]
  have htrial : Trial (dilateSet k U) (3/2) (count (dilateSet k U) 1) := by
    have h := trial_above_frequency hd hU zero_lt_one
      (show (1:ℝ) < √(3/2) by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),sqrt_nonneg (3/2)])
    rwa [sq_sqrt (by norm_num),one_pow] at h
  have hh := trial_overlap hU hq htrial
  rw [count_dilateSet hk,mul_one] at hh
  have heq : overlap (dilateSet k U) e (k*T) = k^d*overlap U e T := by
    have hc := change_dilate hk U ((k*T) • e)
    rw [change_eq_overlap hU,← smul_smul,inv_smul_smul₀ hk.ne',change_eq_overlap hu,
      vol_dilateSet hk] at hc
    linarith only [hc]
  rw [mul_assoc,← heq]
  exact hh

end BV

end DrumProof.Grid.Frequency
