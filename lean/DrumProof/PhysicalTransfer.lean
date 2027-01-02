-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PhysicalMesh
public import DrumProof.MeshReduction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency Phase

variable {d : ℕ} [NeZero (d-1)] {F Z : Set (E d)} {e : E d} {f : Frame e}
  {I : Index d → Set ℝ} {V : Submodule ℝ (E d → ℝ)}
  {H α γ ε q r A B J M D : ℝ} {p : ℝ → ℝ} {x : ℕ → ℝ}

namespace Partition

variable (w : Partition F f I H α p V) (a : Prototype d α H γ ε q r)
    (g : Prototype.Rates d γ A) (hz : BoxUnion Z) (he : ‖e‖ = 1)

/-- The interval obligation on the concrete sampled spaces. Only the joint
conditions, trial energy and regular transfer are required here. The low
potential cost of all sections is already accounted for separately. -/
def Transfer (M J D : ℝ) (x : ℕ → ℝ) (v : w.Slices x) :=
  let u := w.atNode a g hz he J v
  ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    ∀ b : ∀ j, (u j).u.Enlargement (u j).nodes (3*M) γ ρ, ∀ η : ℝ, 0 < η →
    ∃ h : Retained V w.n,
      (∀ j : Fin w.n, ∃ s : IntervalData (h.I j), Corresponds s (u := u j) (b j) (w.width j) η) ∧
      π*h.m ≤ D*vol Z + ∑ j : Fin w.n, w.width j *
        charge A (2*α*H^(d-1)) (activeCount I (x j)) (p (x j))

theorem family (hm : 0 < M) (v : w.Slices x)
    (h : w.Transfer a g hz he M J D x v) :
    Family V w.n ε q r γ (3*M) A (2*α*H^(d-1)) ((D + 12*M*|lowCost (d-1)|)*vol Z)
      w.width (fun j => π*weyl d*vol (sectionAt F f (x j))) (fun j => activeCount I (x j))
      (fun j => activeCount (partialTimes F f H I) (x j)) (fun j => p (x j)) := by
  refine ⟨w.atNode a g hz he J v,?_⟩
  filter_upwards [h] with ρ hρ
  intro b η hη
  obtain ⟨z,hs,hc⟩ := hρ b η hη
  refine ⟨z,hs,?_⟩
  linarith only [hc,w.potential_sum a g hz he J v hm]

end Partition

/-- Remaining physical comparison on arbitrarily fine grids. The rates A
are selected before the endpoint threshold or the potential. -/
def PathComparison (d : ℕ) [NeZero (d-1)] : Prop :=
  ∀ ε q r γ : ℝ, 0 < ε → ε ≤ 1/8 → 0 < q → q ≤ 1/2 →
    0 < r → r < q/4 → 0 < γ → γ < 1/8 →
    ∃ A₀ : ℝ, ∀ {A : ℝ}, A₀ ≤ A → ∀ g : Prototype.Rates d γ A,
    ∀ {H α : ℝ}, 10 ≤ H → 0 < α → α < 1/10 → ∀ a : Prototype d α H γ ε q r,
    ∀ M : ℝ, 0 < M → ∃ J D : ℝ, 0 ≤ D ∧
      ∀ {F : Set (E d)}, Drum F → Bornology.IsBounded F → ∀ {e : E d} (he : ‖e‖ = 1),
      ∀ {f : Frame e} {I}, Activation F f H α I → finiteIntervals I →
      ∀ {Z : Set (E d)} (hz : BoxUnion Z) {V}, Negative F Z M V →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {p : ℝ → ℝ} (w : Partition F f I H α p V),
        (∀ j < w.n, w.width j < δ) → ∀ x, w.Admissible x →
        ∀ v : w.Slices x, w.Transfer a g hz he M J D x v

def Prototype.Rates.increase (g : Prototype.Rates d γ A) (h : A ≤ B) :
    Prototype.Rates d γ B :=
  ⟨g.C,g.nonneg,g.base.trans h,g.low.trans h,g.tail.trans h,g.upper.trans h,g.coreBound⟩

theorem sections_of_paths (hd : 2 ≤ d) (h : PathComparison d) : SectionConstruction d := by
  refine ⟨1/8,1/2,by norm_num,le_rfl,by norm_num,le_rfl,?_⟩
  intro q r γ hq hq' hab hr hr' hg hg'
  obtain ⟨A₀,hpath⟩ := h _ _ _ _ (by norm_num) le_rfl hq hq' hr hr' hg hg'
  obtain ⟨A,hA,⟨g⟩⟩ := Prototype.rates d hd hg (by linarith)
  let g' := g.increase (le_max_right A₀ A)
  obtain ⟨H₀,hH₀,hh⟩ := prototypes d hg (by linarith) (by norm_num : (0:ℝ) < 1/8)
    (by norm_num) hq (by linarith) hr (by linarith) hab
  refine ⟨H₀,hH₀,?_⟩
  intro H hH
  obtain ⟨α₀,hα₀,hα⟩ := hh H hH
  have ht := hH₀.trans hH
  have hp : 0 < H := by linarith
  obtain ⟨B,hB,hgeo⟩ := majority_budget d hp
  refine ⟨α₀,max A₀ A,hα₀,hA.trans_le (le_max_right _ _),?_⟩
  intro α ha ha' ha''
  obtain ⟨a⟩ := hα α ha ha'
  refine ⟨B,hB,?_⟩
  intro M hm
  obtain ⟨J,D,hD,htr⟩ := hpath (le_max_left _ _) g' ht ha ha'' a M hm
  refine ⟨D + 12*M*|lowCost (d-1)|,by positivity,?_⟩
  intro F hF hb e he f I hi hf Z hz V hv
  let _ := hv.1
  obtain ⟨δ,hδ,hu⟩ := htr hF hb he hi hf hz hv
  obtain ⟨p,hp',hint,hcost,hreg⟩ := hgeo hF he f
  obtain ⟨w,hw⟩ := fine_partition hF.1 hb he hp ha hi hf hv.2.1 p hδ
  refine ⟨⟨p,hp',hint,hcost,w.n,w.a,w.step,w.cover,
    fun t => HeightControl F f H t (p t),hreg,?_⟩⟩
  intro x hx
  let v := w.chooseSlices hx
  exact w.family a g' hz he hm v (hu w hw x hx v)

end DrumProof.Grid.Mask
