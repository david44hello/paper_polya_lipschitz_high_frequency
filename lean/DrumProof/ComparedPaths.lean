-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.JointMesh
public import DrumProof.RepairedCut
public import DrumProof.TrialMargin
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Frequency

variable {d : ℕ} [NeZero (d-1)] {F Z : Set (E d)} {e : E d} {f : Frame e}
  {I : Index d → Set ℝ} {V : Submodule ℝ (E d → ℝ)}
  {H α γ ε q r A J M : ℝ} {p : ℝ → ℝ} {x : ℕ → ℝ}

abbrev Coordinates (V : Submodule ℝ (E d → ℝ)) :=
  V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)

namespace Partition

/-- Interval data before imposing the strict sign. The comparison is
tested on the retained trials and may lose an arbitrarily small quadratic
error by refining the mesh. -/
def Realization (w : Partition F f I H α p V) (a : Prototype d α H γ ε q r)
    (g : Prototype.Rates d γ A) (hz : BoxUnion Z) (he : ‖e‖ = 1) (M J : ℝ)
    (x : ℕ → ℝ) (v : w.Slices x) (L : Coordinates V) (τ : ℝ)
    {n : ℕ} (D : V →ₗ[ℝ] (Fin n → ℝ)) :=
  let u := w.atNode a g hz he J v
  ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    ∀ k : ∀ j, (u j).u.Enlargement (u j).nodes (3*M) γ ρ, ∀ η : ℝ, 0 < η →
    ∃ (b : ℕ → Boundary (LinearMap.ker D)) (P : ∀ j, Segment (b j) (b (j+1))),
      Module.finrank ℝ (b 0).space = 0 ∧
      (∀ z, (b 0).value z ≤ (b w.n).value z) ∧
      (∀ j < w.n, (b (j+1)).metric.form =
        (P j).terminal.metric.form.comp (P j).opening (P j).opening) ∧
      (∀ j : Fin w.n, ∃ s : IntervalData (P j), Corresponds s (u := u j) (k j) (w.width j) η) ∧
      ∀ z : LinearMap.ker D, (∑ j ∈ Finset.range w.n, (P j).energy z) ≤
        w.comparisonEnergy a v Z M J z.val.val + τ * ‖L z.val‖^2

theorem transfer_of_realization (w : Partition F f I H α p V)
    (a : Prototype d α H γ ε q r) (g : Prototype.Rates d γ A) (hz : BoxUnion Z)
    (he : ‖e‖ = 1) (hv : Negative F Z M V) (hA : maskRate d ≤ A) (hm : 0 < M)
    (hj : √2 ≤ J) (hcut : 3*M ≤ γ*(J^2-1)) (v : w.Slices x)
    (L : Coordinates V) {c : ℝ} (hc : 0 < c)
    (hmargin : ∀ z : V, energy z.val - mass z.val - M * (∫ y in Z ∩ F, z.val y ^ 2) ≤
      -c * ‖L z‖^2)
    (h : ∀ {n : ℕ} (D : V →ₗ[ℝ] (Fin n → ℝ)), w.Realization a g hz he M J x v L (c/2) D) :
    w.Transfer a g hz he M J (potentialRate d M γ J) x v := by
  obtain ⟨n,hn,D,hD⟩ := w.joint_mesh a v he hz hv hA hm hj hcut
  filter_upwards [h D] with ρ hp
  intro k η hη
  obtain ⟨b,P,h0,hl,heq,hs,hb⟩ := hp k η hη
  have hn' (z : LinearMap.ker D) (hz' : z ≠ 0) :
      (∑ j ∈ Finset.range w.n, (P j).energy z) < 0 := by
    have hpos : 0 < ‖L z.val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr
      (fun hy => hz' (Subtype.ext (L.injective (hy.trans (map_zero L).symm)))))
    have ht := (hD z.val z.property).trans (hmargin _)
    linarith only [hb z,ht,mul_pos hc hpos]
  exact ⟨⟨n,D,b,P,h0,hl,hn',heq⟩,hs,hn⟩

end Partition

/-- Residual path problem. The Fourier restrictions and ranks have
already been handled for every choice of samples satisfying the geometry. -/
def RegularPaths (d : ℕ) [NeZero (d-1)] : Prop :=
  ∀ {ε q r γ A H α : ℝ}, ε ≤ 1/8 → q ≤ 1/2 → r < q/4 → γ < 1/8 →
    10 ≤ H → 0 < α → α < 1/10 → ∀ (a : Prototype d α H γ ε q r) (g : Prototype.Rates d γ A),
    ∀ {M J : ℝ}, 0 < M → 2 < J → 3*M ≤ γ*(J^2-1) →
    ∀ {F : Set (E d)}, Drum F → Bornology.IsBounded F → ∀ {e : E d} (he : ‖e‖ = 1),
    ∀ {f : Frame e} {I}, Activation F f H α I → finiteIntervals I →
    ∀ {Z : Set (E d)} (hz : BoxUnion Z) {V}, Negative F Z M V →
    ∀ (L : Coordinates V) (τ : ℝ), 0 < τ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {p : ℝ → ℝ} (w : Partition F f I H α p V),
        (∀ j < w.n, w.width j < δ) → ∀ x, w.Admissible x →
        ∀ (v : w.Slices x) {n : ℕ} (D : V →ₗ[ℝ] (Fin n → ℝ)),
          w.Realization a g hz he M J x v L τ D

theorem paths_of_regular (h : RegularPaths d) : PathComparison d := by
  intro ε q r γ _ hε _ hq _ hr hg hg'
  refine ⟨maskRate d,?_⟩
  intro A hA g H α hh ha ha' a M hm
  let J := 3 + √(3*M/γ+1)
  have hj : 2 < J := by unfold J; linarith [sqrt_nonneg (3*M/γ+1)]
  have hc : 3*M ≤ γ*(J^2-1) := by
    rw [← div_le_iff₀' hg]
    unfold J
    nlinarith only [sq_sqrt (show 0 ≤ 3*M/γ+1 by positivity),sqrt_nonneg (3*M/γ+1)]
  refine ⟨J,potentialRate d M γ J,by unfold potentialRate; positivity,?_⟩
  intro F hF hb e he f I hi hf Z hz V hv
  obtain ⟨c,L,hm',hmarg⟩ := trial_margin hv
  obtain ⟨δ,hδ,hu⟩ := h hε hq hr hg' hh ha ha' a g hm hj hc hF hb he hi hf hz hv L _ (half_pos hm')
  refine ⟨δ,hδ,?_⟩
  intro p w hw x hx v
  have hs : √2 ≤ J := (show √(2:ℝ) ≤ 2 by norm_num).trans hj.le
  exact w.transfer_of_realization a g hz he hv hA hm hs hc v L hm' hmarg (hu w hw x hx v)

theorem directional_of_regular (hd : 2 ≤ d) (hl : SlabConstruction d) (h : RegularPaths d) :
    Potential d ∧ Directional d :=
  directional_of_paths hd hl (paths_of_regular h)

end DrumProof.Grid.Mask
