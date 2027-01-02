-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionSpace
public import DrumProof.ThreeBands
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Submodule Set Filter
open scoped InnerProductSpace ENNReal ContDiff FourierTransform

variable {m : ℕ} {S : Set (E m)} (hS : MeasurableSet S)

/-- The smooth compactly supported representatives inside a section. -/
def core : Submodule ℝ (sectionSpace hS) where
  carrier := {v | ∃ u ∈ testFunctions S, u =ᵐ[volume] v.val}
  zero_mem' := ⟨0,(testFunctions S).zero_mem,(Lp.coeFn_zero ℝ 2 volume).symm⟩
  add_mem' := by
    rintro a b ⟨u,hu,ha⟩ ⟨v,hv,hb⟩
    exact ⟨u+v,(testFunctions S).add_mem hu hv,
      (ha.add hb).trans (Lp.coeFn_add a.val b.val).symm⟩
  smul_mem' := by
    rintro c a ⟨u,hu,ha⟩
    refine ⟨c • u,(testFunctions S).smul_mem c hu,?_⟩
    exact (ha.const_smul c).trans (Lp.coeFn_smul c a.val).symm

theorem section_test {u : E m → ℝ} (hu : u ∈ testFunctions S) :
    ∃ v ∈ core hS, u =ᵐ[volume] v.val := by
  have hi : MemLp u 2 := hu.1.continuous.memLp_of_hasCompactSupport hu.2.1
  have hh : hi.toLp _ ∈ sectionSpace hS := by
    apply (section_iff hS _).mpr
    filter_upwards [hi.coeFn_toLp] with x hx
    intro hn
    rw [hx]
    by_contra h
    exact hn (hu.2.2 (subset_tsupport u (Function.mem_support.mpr h)))
  exact ⟨⟨_,hh⟩,⟨u,hu,hi.coeFn_toLp.symm⟩,hi.coeFn_toLp.symm⟩

theorem core_total (ho : IsOpen S) : (core hS)ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have hi := ((Lp.memLp v.val).locallyIntegrable one_le_two).locallyIntegrableOn S
  have hz : ∀ᵐ x, x ∈ S → v.val x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
    intro u hs hc ht
    obtain ⟨w,hw,he⟩ := section_test hS (u := u) ⟨hs,hc,ht⟩
    have hh : ⟪w.val,v.val⟫_ℝ = 0 := (mem_orthogonal _ _).mp hv w hw
    rw [L2.inner_def] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [he] with x hx
    rw [hx,Real.inner_apply,smul_eq_mul,mul_comm]
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hz,section_support hS v,Lp.coeFn_zero ℝ 2 (volume : Measure (E m))]
    with x h₁ h₂ hx
  exact (Classical.byCases (fun h => h₁ h) (fun h => h₂ h)).trans hx.symm

theorem core_dense (ho : IsOpen S) : Dense (core hS : Set (sectionSpace hS)) := by
  have he : (core hS).topologicalClosure = ⊤ := by
    rw [← orthogonal_orthogonal_eq_closure,orthogonal_eq_top_iff,core_total hS ho]
  intro x
  change x ∈ (core hS).topologicalClosure
  rw [he]
  exact mem_top

theorem amplitude_congr {u v : E m → ℝ} (h : u =ᵐ[volume] v) :
    amplitude u = amplitude v := by
  have hc : toC u =ᵐ[volume] toC v := h.fun_comp Complex.ofReal
  funext ξ
  rw [amplitude,amplitude,Real.fourier_congr_ae hc]

theorem low_congr {u v : E m → ℝ} (h : u =ᵐ[volume] v) : low u = low v := by
  unfold low
  rw [amplitude_congr h]

theorem portion_congr {u v : E m → ℝ} (h : u =ᵐ[volume] v) (A : Set (E m)) :
    portion A u = portion A v := by
  unfold portion
  rw [amplitude_congr h]

theorem multiplier_congr {u v : E m → ℝ} (h : u =ᵐ[volume] v) (b : ℝ → ℝ) :
    multiplier b u = multiplier b v := by
  unfold multiplier
  rw [amplitude_congr h]

end DrumProof.Grid.Frequency
