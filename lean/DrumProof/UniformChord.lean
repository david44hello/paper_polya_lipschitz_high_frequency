-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChordSum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency PhysicalSlice

variable {d : ℕ} [NeZero (d-1)] {F Z : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ M A : ℝ}
    {V : Submodule ℝ (E d → ℝ)}

theorem uniform_chord (a : Prototype d α H γ ε q r) (g : Prototype.Rates d γ A)
    (hε : ε ≤ 1/8) (hγ : γ ≤ 1/8) (hF : Drum F) (hb : Bornology.IsBounded F)
    (he : ‖e‖ = 1) (hz : BoxUnion Z) (hm : 0 < M) (hi : Activation F f H α I)
    (hv : Negative F Z M V) (L : Coordinates V) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {p : ℝ → ℝ} (w : Partition F f I H α p V),
      (∀ j < w.n, w.width j < δ) → ∀ x, w.Admissible x →
      ∀ (v : w.Slices x) (J : ℝ) (u : V),
        w.chordAction a v Z M J u ≤ w.comparisonEnergy a v Z M J u.val + τ * ‖L u‖^2 := by
  let _ := hv.1
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  obtain ⟨y,hy⟩ := hF.2.1
  have hr := (norm_nonneg _).trans (mem_ball_zero_iff.mp (hR hy)).le
  obtain ⟨η,hη,hs⟩ := covered_uniform hF.1 he f hv.2.1
  obtain ⟨C,hC,hb'⟩ := uniform_trial_bounds hv.2.1 L
  let K := 2*(R+1)*chordRate (d-1) ε γ M * massRate (d-1) C R
  have hk : 0 ≤ K := by
    have := massRate_nonneg (d-1) C R
    have := chordRate_nn hm a.scale.eps a.scale.kinetic (d-1)
    unfold K
    positivity
  let δ := min η (min 1 (τ/(K+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ η := min_le_left _ _
  have h₂ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : δ * K ≤ τ := by
    have hx : δ ≤ τ/(K+1) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < K+1)).mp hx,hd]
  refine ⟨δ,hd,?_⟩
  intro p w hw x hx v J u
  have hc : 0 ≤ C*‖L u‖ := mul_nonneg (zero_le_one.trans hC) (norm_nonneg _)
  have hw' (j : Fin w.n) := hs (v j) (hx j j.isLt).1 ((hw _ j.isLt).trans_le h₁)
  have h := w.chord_sum a v g hε hγ he hR hr hz hm J hi hx hc u (hv.2.1 u.property)
    (hb' u) hd h₂ (fun j hj => (hw j hj).le) hw'
  refine h.trans (add_le_add le_rfl ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖L u‖))
  unfold K massRate
  exact le_of_eq (by ring)

/-- A uniform margin survives interpolation for every sufficiently fine
partition after imposing the joint conditions. -/
theorem negative_chord (a : Prototype d α H γ ε q r) (g : Prototype.Rates d γ A)
    (hε : ε ≤ 1/8) (hγ : γ ≤ 1/8) (hF : Drum F) (hb : Bornology.IsBounded F)
    (he : ‖e‖ = 1) (hz : BoxUnion Z) (hm : 0 < M) (hi : Activation F f H α I)
    (hv : Negative F Z M V) (hA : maskRate d ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {p : ℝ → ℝ} (w : Partition F f I H α p V),
      (∀ j < w.n, w.width j < δ) → ∀ x, w.Admissible x →
      ∀ (v : w.Slices x) (J : ℝ), √2 ≤ J → 3*M ≤ γ*(J^2-1) →
      ∃ n : ℕ, π*n ≤ potentialRate d M γ J * vol Z +
        ∑ j : Fin w.n, w.width j * charge A (2*α*H^(d-1)) (activeCount I (x j)) (p (x j)) ∧
      ∃ D : V →ₗ[ℝ] (Fin n → ℝ), ∀ u, D u = 0 → u ≠ 0 → w.chordAction a v Z M J u < 0 := by
  obtain ⟨c,L,hc,hmargin⟩ := trial_margin hv
  obtain ⟨δ,hd,hδ⟩ := uniform_chord a g hε hγ hF hb he hz hm hi hv L (half_pos hc)
  refine ⟨δ,hd,?_⟩
  intro p w hw x hx v J hj hcut
  obtain ⟨n,hn,D,hD⟩ := w.joint_mesh a v he hz hv hA hm hj hcut
  refine ⟨n,hn,D,?_⟩
  intro u hu hne
  have hp : 0 < ‖L u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr
    (fun h => hne (L.injective (h.trans (map_zero L).symm))))
  linarith only [hδ w hw x hx v J u,hD u hu,hmargin u,mul_pos hc hp]

end DrumProof.Grid.Mask.Partition
