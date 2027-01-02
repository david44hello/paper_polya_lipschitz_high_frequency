-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set Metric

set_option autoImplicit false

/-- A finite-dimensional space of test functions has a common compact support
whose sections stay inside the open set under small shifts along the frame axis. -/
theorem node_margin {d : ℕ} {F : Set (E d)} {e : E d}
    {V : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ V]
    (hF : IsOpen F) (he : ‖e‖ = 1) (f : Frame e) (hV : V ≤ testFunctions F) :
    ∃ K : Set (E d), IsCompact K ∧ K ⊆ F ∧ V ≤ testFunctions K ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, dist s t < δ → sectionAt K f s ⊆ sectionAt F f t := by
  let B := Module.finBasis ℝ V
  let K := ⋃ i, tsupport (B i).val
  have hK : IsCompact K := isCompact_iUnion fun i => (hV (B i).2).2.1
  have hKF : K ⊆ F := iUnion_subset fun i => (hV (B i).2).2.2
  refine ⟨K, hK, hKF, ?_, ?_⟩
  · have htop : (⊤ : Submodule ℝ V) ≤ (testFunctions K).comap V.subtype := by
      rw [← B.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨(hV (B i).2).1, (hV (B i).2).2.1, subset_iUnion (fun j => tsupport (B j).val) i⟩
    exact fun v hv => htop (show (⟨v, hv⟩ : V) ∈ (⊤ : Submodule ℝ V) by simp)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hF hKF
  refine ⟨δ, hδ, ?_⟩
  intro s t hst y hy
  change t • e + f.trans y ∈ F
  refine hsub (mem_thickening_iff.mpr ⟨s • e + f.trans y, hy, ?_⟩)
  rw [dist_comm, dist_eq_norm, add_sub_add_right_eq_sub, ← sub_smul, norm_smul, he, mul_one]
  exact (dist_eq_norm s t) ▸ hst

end DrumProof.Grid
