-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.ComparedPaths
public import DrumProof.SectionEnergies
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real
open Frequency

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {H α : ℝ} {p : ℝ → ℝ} {V : Submodule ℝ (E d → ℝ)}
    (w : Partition F f I H α p V) {u : E d → ℝ}

theorem empty_section (f : Frame e) (hu : u ∈ testFunctions F) {t : ℝ}
    (ht : ¬ (sectionAt F f t).Nonempty) : sectionFn f u t = 0 := by
  funext y
  by_contra hn
  exact ht ⟨y,hu.2.2 (subset_tsupport u (Function.mem_support.mpr hn))⟩

/-- The cells account for the full integral of a function vanishing on empty sections. -/
theorem interval_total {g : ℝ → ℝ} (hg : Integrable g)
    (h0 : ∀ t, ¬ (sectionAt F f t).Nonempty → g t = 0) :
    (∑ j : Fin w.n, ∫ t in Ioc (w.a j) (w.a (j.val+1)), g t) = ∫ t, g t := by
  have ha : MonotoneOn w.a (Iic w.n) := (strictMonoOn_Iic_of_lt_succ w.step).monotoneOn
  have hle : w.a 0 ≤ w.a w.n := ha (Nat.zero_le _) (le_refl w.n) (Nat.zero_le _)
  calc
    _ = ∑ j : Fin w.n, ∫ t in w.a j..w.a (j.val+1), g t :=
      Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_of_le (w.step j j.isLt).le).symm
    _ = ∫ t in w.a 0..w.a w.n, g t := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ∫ t in w.a j..w.a (j+1), g t)]
      exact intervalIntegral.sum_integral_adjacent_intervals (a := w.a) (n := w.n)
        (fun _ _ => hg.intervalIntegrable)
    _ = ∫ t, g t := by
      rw [intervalIntegral.integral_of_le hle]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      exact fun t ht => h0 t fun h => ht (Ioo_subset_Ioc_self (w.domain t h))

theorem density_sum (hd : 1 ≤ d) (he : ‖e‖ = 1) (hu : u ∈ testFunctions F) (γ J : ℝ) :
    (∑ j : Fin w.n, ∫ t in Ioc (w.a j) (w.a (j.val+1)), sliceDensity f γ J u t) =
      energy u - mass u - γ * (axialKinetic e J u + transverseExcess e u) := by
  obtain ⟨hi,heq⟩ := density_energy hd f he hu γ J
  refine (w.interval_total hi ?_).trans heq
  intro t ht
  simp [sliceDensity,empty_section f hu ht,empty_section f (along_test e hu) ht,
    energy,gradSq,pd,mass,multiplier,amplitude,Real.fourier_eq,toC]

end DrumProof.Grid.Mask.Partition
