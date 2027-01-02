-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialPassage
public import DrumProof.WindowSum
public import DrumProof.LocalPotential
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

variable {d : ℕ} {e : E d}

/-- The trial net energy contributed by the heights in (l,s]. -/
def netInterval (f : Frame e) (Z : Set (E d)) (γ M J : ℝ)
    {V : Submodule ℝ (E d → ℝ)} (l s : ℝ) (z : V) :=
  (∫ t in Ioc l s, sliceDensity f γ J z.val t) -
    3*M * (∫ t in Ioc l s, localMass Z f z.val t)

variable {F Z : Set (E d)} {V : Submodule ℝ (E d → ℝ)} {γ M J l s r : ℝ}

private theorem dim_of_unit_axis (he : ‖e‖ = 1) : 1 ≤ d := by
  cases d with
  | zero => simp [Subsingleton.elim e 0] at he
  | succ n => exact Nat.succ_pos n

theorem netInterval_self (f : Frame e) (Z : Set (E d)) (γ M J l : ℝ) :
    netInterval (V := V) f Z γ M J l l = 0 := by
  funext z
  simp [netInterval]

theorem netInterval_add (f : Frame e) (he : ‖e‖ = 1) (hz : BoxUnion Z)
    (hv : V ≤ testFunctions F) (hl : l ≤ s) (hs : s ≤ r) :
    netInterval (V := V) f Z γ M J l s + netInterval f Z γ M J s r =
      netInterval f Z γ M J l r := by
  have hsplit {g : ℝ → ℝ} (hg : Integrable g) :
      (∫ t in Ioc l s, g t) + (∫ t in Ioc s r, g t) = ∫ t in Ioc l r, g t := by
    have hdis : Disjoint (Ioc l s) (Ioc s r) :=
      disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
    rw [← Ioc_union_Ioc_eq_Ioc hl hs,
      setIntegral_union hdis measurableSet_Ioc hg.integrableOn hg.integrableOn]
  funext z
  have hd := dim_of_unit_axis he
  have hu := hv z.property
  simp only [Pi.add_apply,netInterval]
  rw [sub_add_sub_comm,hsplit (density_energy hd f he hu γ J).1,← mul_add,
    hsplit (local_total hd f he hz hu).1]

/-- An interval containing every nonempty section accounts for the full net energy. -/
theorem netInterval_total (f : Frame e) (he : ‖e‖ = 1) (hz : BoxUnion Z)
    (hv : V ≤ testFunctions F) (hdom : ∀ t, (sectionAt F f t).Nonempty → t ∈ Ioo l s) :
    netInterval (V := V) f Z γ M J l s = TrialPassage.net f Z γ M J := by
  have htotal {g : ℝ → ℝ} (h0 : ∀ t, ¬ (sectionAt F f t).Nonempty → g t = 0) :
      (∫ t in Ioc l s, g t) = ∫ t, g t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun t ht => h0 t fun h => ht (Ioo_subset_Ioc_self (hdom t h))
  funext z
  have hd := dim_of_unit_axis he
  have hu := hv z.property
  have hdens : ∀ t, ¬ (sectionAt F f t).Nonempty → sliceDensity f γ J z.val t = 0 := by
    intro t ht
    simp [sliceDensity,Mask.Partition.empty_section f hu ht,
      Mask.Partition.empty_section f (along_test e hu) ht,
      energy,gradSq,pd,mass,multiplier,amplitude,Real.fourier_eq,toC]
  rw [netInterval,TrialPassage.net,htotal hdens,(density_energy hd f he hu γ J).2,
    htotal (g := localMass Z f z.val) (fun _ => local_empty f Z hu),
    (local_total hd f he hz hu).2]

end DrumProof.Grid.Frequency
