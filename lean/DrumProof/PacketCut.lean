-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketSpeed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Packets
open Module
open scoped InnerProductSpace

variable {H Y X Y' X' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y']
    [NormedAddCommGroup X'] [InnerProductSpace ℝ X']
    (p : Packets H Y X) (q : Packets H Y' X')

theorem metric_pair (ε : ℝ) (v w : Y) :
    ⟪p.metric ε v,w⟫_ℝ =
    (⟪p.T (p.J v),p.J w⟫_ℝ + ⟪p.T (p.shrink ε (p.J v)),p.shrink ε (p.J w)⟫_ℝ)/2 := by
  simp only [metric,raw,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
    real_inner_smul_left,inner_add_left,p.section_adj,p.shrink_symm ε _ _]
  ring

/-- Two sections may have different ambient embeddings and different packet lists.
Equality of the projected positions on the trace space gives zero metric cost at the cut. -/
theorem at_cut (ε : ℝ) (hT : p.T = q.T)
    (v w : Y) (v' w' : Y') (hv : p.J v = q.J v') (hw : p.J w = q.J w')
    (hp : p.ambientProjection (p.J v) = q.ambientProjection (q.J v'))
    (hq : p.ambientProjection (p.J w) = q.ambientProjection (q.J w')) :
    ⟪p.metric ε v,w⟫_ℝ = ⟪q.metric ε v',w'⟫_ℝ := by
  have he {y : Y} {z : Y'} (h : p.J y = q.J z)
      (h' : p.ambientProjection (p.J y) = q.ambientProjection (q.J z)) :
      p.shrink ε (p.J y) = q.shrink ε (q.J z) :=
    congrArg₂ (· - ·) h (congrArg (ε • ·) h')
  rw [p.metric_pair,q.metric_pair,he hv hp,he hw hq,hv,hw,hT]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem projection_sum (e : OrthonormalBasis ι ℝ X) (u : H) :
    p.ambientProjection u = ∑ i, ⟪p.R (e i),u⟫_ℝ • p.R (e i) := by
  change p.R (p.A u) = _
  rw [← e.sum_repr' (p.A u),map_sum]
  simp only [map_smul,p.packet_adj]

/-- Packets that enter or leave at the cut must annihilate its traces.
An equivalence between the unchanged packets then suffices for equality. -/
theorem switched (e : OrthonormalBasis ι ℝ X) (f : OrthonormalBasis κ ℝ X')
    (s : Finset ι) (t : Finset κ) (g : s ≃ t)
    (fixed : ∀ i : s, p.R (e i) = q.R (f (g i)))
    (u : H) (left : ∀ i ∉ s, ⟪p.R (e i),u⟫_ℝ = 0)
    (right : ∀ i ∉ t, ⟪q.R (f i),u⟫_ℝ = 0) :
    p.ambientProjection u = q.ambientProjection u := by
  rw [p.projection_sum e,q.projection_sum f,
    ← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by rw [left i hi,zero_smul]),
    ← Finset.sum_subset (Finset.subset_univ t) (fun i _ hi => by rw [right i hi,zero_smul]),
    ← s.sum_attach,← t.sum_attach]
  exact Fintype.sum_equiv g _ _ (fun i => by rw [fixed i])

end DrumProof.Grid.Packets
