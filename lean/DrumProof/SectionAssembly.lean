-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PhysicalEstimates
public import DrumProof.MotionCost
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Columns
open MeasureTheory Set Frequency Real LowBand
open scoped InnerProductSpace ENNReal

variable {d : ℕ} [NeZero (d-1)] {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Set (E d)} {e : E d} {f : Frame e} {H α C h : ℝ}
    {S Z : Set (E (d-1))} {w : Columns F f ι H α C h}
    {γ ε q r s A J bulk bad p : ℝ}

/-- Remaining inputs on the physical section. The two oscillatory inequalities
are imposed on the original, unmasked synthesis. The geometric estimates
are for the volume, extra set and partially filled active cubes. -/
structure SectionBounds (w : Columns F f ι H α C h) (ho : IsOpen S) (Z : Set (E (d-1)))
    (γ ε q r s A J bulk bad p : ℝ) where
  finite : volume S ≠ ⊤
  extra : volume Z ≠ ⊤
  extraBound : vol Z ≤ p
  large : |lowCost (d-1)| ≤ A
  volumeBound : π*weyl (d-1+1)*vol S ≤ bulk + A*p
  cells : Finset ι
  partialBound : (cells.card : ℝ) ≤ bad
  full : ∀ i ∉ cells, cube H (w.cells i) ⊆ S
  nodes : Submodule ℝ (sectionSpace ho.measurableSet)
  [finiteNodes : FiniteDimensional ℝ nodes]
  sub : nodes ≤ core ho.measurableSet
  primal : ∀ a, ‖(w.physical ho.measurableSet).T (w.original a) - q • w.original a‖ ≤ s*‖a‖
  dual : ∀ v ∈ core ho.measurableSet, ∀ a, |⟪w.original a,
      (w.physical ho.measurableSet).T ((w.physical ho.measurableSet).J v) -
      q • (w.physical ho.measurableSet).J v⟫_ℝ| ≤ s*‖a‖*control γ (w.exceptional Z) v
  movement : Motion S p (2*p)
  bandCost : heightCost (d-1) * (3*((d-1:ℕ) * ((d-1:ℕ) + (2:ℝ)))) ≤ A
  shiftedBound : (∫ t in Ioi (0:ℝ), (shifted (core ho.measurableSet)
      (sectionForm γ (w.exceptional Z)) (rawOperator ho.measurableSet) t : ℝ)) ≤
    A * (p + 2*α*H^(d-1)*Fintype.card ι)

attribute [instance] SectionBounds.finiteNodes

structure Scales (α H h γ ε q r s : ℝ) : Prop where
  threshold : 0 ≤ α
  kinetic : 0 < γ
  kineticSmall : γ ≤ 1/2
  eps : 0 < ε
  epsSmall : ε ≤ 1
  frequency : 0 < q
  tolerance : 0 ≤ r
  narrow : r ≤ q
  absorb : 12*ε^2*q ≤ penalty ε/2
  original : 0 ≤ s
  near : s + 2*(1+q)*h ≤ r
  relative : 2*(s+h*(1+q*(3/√γ))) ≤ r

variable {ho : IsOpen S}

/-- Assemble the section using actual functions, masks and the dense smooth
domain. Both the nodal space and the vector space of packets are retained. -/
def assemble (a : SectionBounds w ho Z γ ε q r s A J bulk bad p) (g : Scales α H h γ ε q r s) :
    Inputs w ho.measurableSet ε q r A (2*α*H^(d-1)) bulk bad p := by
  have he := w.masked_estimates ho.measurableSet a.finite a.extra g.kinetic g.kineticSmall
    g.eps g.epsSmall g.frequency g.tolerance g.narrow g.absorb g.original g.near g.relative
    a.primal a.dual
  let n := he.choose
  have hd := he.choose_spec.2
  have hcost : (n : ℝ) ≤ A*(p+2*α*H^(d-1)*Fintype.card ι) := by
    have := g.threshold
    have := w.side
    have hz : 0 ≤ vol Z := vol_nonneg _
    exact he.choose_spec.1.trans (mul_le_mul a.large (add_le_add a.extraBound le_rfl)
      (by positivity) ((abs_nonneg _).trans a.large))
  have hp : 0 ≤ p := (vol_nonneg Z).trans a.extraBound
  have hm : 1 ≤ d-1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have ht := motion_leak ho.measurableSet a.finite hm a.movement hp (by positivity) J
  have hb : TraceBound ⊤ LinearMap.id
      ((upperMap J (d-1)).comp (sectionMetric ho.measurableSet).leak) (A*p) := by
    intro k u hu hc
    exact (ht k u hu hc).trans (by
      linarith only [mul_le_mul_of_nonneg_right a.bandCost hp])
  exact {
    finite := a.finite
    domain := core ho.measurableSet
    dense := core_dense _ ho
    nodes := a.nodes
    sub := a.sub
    L := sectionForm γ (w.exceptional Z)
    G := control γ (w.exceptional Z)
    form := form_quad _ a.finite _ _
    n := n
    D := hd.choose
    estimates := hd.choose_spec
    conditions := hcost
    partialCubes := a.cells
    fullCube := a.full
    partialBound := a.partialBound
    volumeBound := a.volumeBound
    N := bandOp J ho.measurableSet
    contract := band_contract _ _
    nonneg := band_positive _ _
    symm := band_symm _ _
    band := fun b => offband_trace _ a.finite J hb b
    index := fun _ ht => ⟨_,index_finite _ a.finite g.kinetic.le g.kineticSmall _ ht⟩
    integrable := index_integrable _ a.finite g.kinetic.le g.kineticSmall _
    tail := a.shiftedBound
  }

theorem physical_sample (a : SectionBounds w ho Z γ ε q r s A J bulk bad p)
    (g : Scales α H h γ ε q r s) (ν : Measure (E (d-1))) [IsFiniteMeasure ν] :
    ∃ u : Sample ε q r A (2*α*H^(d-1)) bulk (Fintype.card ι) bad p,
      u.u.c = lowCost (d-1) * ν.real univ :=
  ⟨sample (assemble a g) ν,sample_cost _ _⟩

end DrumProof.Grid.Mask.Columns
