-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialPassage
public import DrumProof.WallChord
public import DrumProof.FreeChordPrice
public import DrumProof.WallPenaltyPrice
public import DrumProof.CellAction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Phase.Channel

set_option autoImplicit false

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {u : E d → ℝ}
    {C R l s δ γ b M : ℝ}

/-- Compare the wall chord with the true slices, averaging the low
potential over the cell and pushing the wall measure along the interval. -/
theorem trial_expense (f : Frame e) (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R)
    (hz : BoxUnion Z) (hu : u ∈ testFunctions F) (hc : 0 ≤ C) (hB : TrialBounds u C)
    (hl : l < s) (hd : 0 < δ) (hs : δ ≤ 1) (hδ : s-l ≤ δ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/4) (hb : 0 ≤ b) (hm : 0 < M)
    (J : ℝ) (ν : Measure (E (d-1))) [IsFiniteMeasure ν] :
    (∫ t in Ioc l s, wallChordDensity f γ b ν J (3*M) (intervalMeasure Z f l s) u l s t) ≤
      (∫ t in Ioc l s, sliceDensity f γ J u t) - 3*M * (∫ t in Ioc l s, localMass Z f u t) +
      b * (∫ y, portion (ringCylinder e (√2)) u y ^ 2 ∂intervalPush f l s ν) +
      (s-l) * ((freeChordRate (d-1) + 3*b*wallPenaltyPrice (d-1)*ν.real univ + 9*M) *
        δ * massRate (d-1) C R) := by
  have hn : 1 ≤ d := by
    by_contra! h
    have h0 : d = 0 := by omega
    subst d
    have : e = 0 := Subsingleton.elim _ _
    simp [this] at he
  let μ := intervalMeasure Z f l s
  let _ : IsFiniteMeasure μ := interval_finite hz he f l s
  have ha := wallChordDensity_integrable f he hf hu γ b ν J 0 μ l s
  have hlow : IntegrableOn (fun t => lowSquare μ (pathValue f u l s t)) (Ioc l s) := by
    have h₁ := wallChordDensity_integrable f he hf hu γ b ν J 1 μ l s
    have hdiff : IntegrableOn (fun t => wallChordDensity f γ b ν J 0 μ u l s t -
        wallChordDensity f γ b ν J 1 μ u l s t) (Ioc l s) := ha.sub h₁
    simpa only [wallChordDensity,zero_mul,sub_zero,one_mul,sub_sub_cancel] using hdiff
  obtain ⟨hw,hpush⟩ := intervalPush_penalty f ν he hu b l s
  have hslice := (density_energy hn f he hu γ J).1.integrableOn (s := Ioc l s)
  have hlocal := (local_total hn f he hz hu).1.integrableOn (s := Ioc l s)
  have horig : IntegrableOn (fun t => sliceDensity f γ J u t +
      wallPenalty b ν (sectionFn f u t)) (Ioc l s) := hslice.add hw
  let c := (freeChordRate (d-1) + 3*b*wallPenaltyPrice (d-1)*ν.real univ) *
    δ * massRate (d-1) C R
  have hprice (t) (ht : t ∈ Ioc l s) :
      wallChordDensity f γ b ν J 0 μ u l s t ≤
        sliceDensity f γ J u t + wallPenalty b ν (sectionFn f u t) + c := by
    have ht' := Ioc_subset_Icc_self ht
    have hfree := free_chord_price f he hf hu hc hB hl ht' hd hs hδ hg hg' J
    have hwall := wall_penalty_difference ν hb (slice_support f he hf hu t)
      (path_support f he hf hu l s t).1 hd hs (section_rates f he hf hu hB t).1
      (path_errors f he hf hu hc hB hl ht' hδ).1
    simp only [wallChordDensity,zero_mul,sub_zero,c]
    linarith only [hfree,(abs_le.mp hwall).2]
  have havg (t) (ht : t ∈ Ioc l s) :=
    low_average f he hf hz hu hc hB hl (Ioc_subset_Icc_self ht) hd hs hδ
  have h := Mask.cell_action hl (show 0 ≤ 3*M by positivity) ha horig hlow hlocal hprice havg
  rw [integral_sub horig (hlocal.const_mul _),integral_add hslice hw,integral_const_mul] at h
  rw [hpush]
  simp only [wallChordDensity,zero_mul,sub_zero] at h ⊢
  apply h.trans_eq
  unfold c
  ring

end DrumProof.Grid.Frequency
