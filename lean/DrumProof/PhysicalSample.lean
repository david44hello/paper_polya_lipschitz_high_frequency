-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MaskedMetric
public import DrumProof.SectionFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Columns
open Module MeasureTheory Set Frequency Projection Phase Real
open scoped InnerProductSpace ENNReal

variable {d : ℕ} [NeZero (d-1)] {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Set (E d)} {e : E d} {f : Frame e} {H α C h : ℝ}
    {w : Columns F f ι H α C h} {S : Set (E (d-1))} {hS : MeasurableSet S}
    {ε q r A η bulk bad p : ℝ}

/-- Data still required at a sampled height. The section is the subspace
of L² supported in S. The packet list is determined by the original columns
and their endpoint sets. The shifted index and band bounds are open inputs. -/
structure Inputs (w : Columns F f ι H α C h) (hS : MeasurableSet S)
    (ε q r A η bulk bad p : ℝ) where
  finite : volume S ≠ ⊤
  domain : Submodule ℝ (sectionSpace hS)
  dense : Dense (domain : Set (sectionSpace hS))
  nodes : Submodule ℝ (sectionSpace hS)
  [finiteNodes : FiniteDimensional ℝ nodes]
  sub : nodes ≤ domain
  L : sectionSpace hS → ℝ
  G : sectionSpace hS → ℝ
  form : QuadraticOn (fun v : domain => L v)
  n : ℕ
  D : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ)
  estimates : (w.physical hS).Estimates domain L G D ε q r
  conditions : (n : ℝ) ≤ A*(p + η * Fintype.card ι)
  partialCubes : Finset ι
  fullCube : ∀ i ∉ partialCubes, cube H (w.cells i) ⊆ S
  partialBound : (partialCubes.card : ℝ) ≤ bad
  volumeBound : π*weyl (d-1+1)*vol S ≤ bulk + A*p
  N : sectionSpace hS →ₗ[ℝ] sectionSpace hS
  contract : ∀ v, ‖N v‖ ≤ ‖v‖
  nonneg : ∀ v, 0 ≤ ⟪N v,v⟫_ℝ
  symm : N.IsSymmetric
  band : ∀ {κ : Type} (b : HilbertBasis κ ℝ (sectionSpace hS)), ∃ t : ℝ, t ≤ A*p ∧
    HasSum (fun i => ⟪N ((w.physical hS).raw (b i)),b i⟫_ℝ) t
  index : ∀ s : ℝ, 0 < s → ∃ k, IndexLE domain L (w.physical hS).raw s k
  integrable : IntegrableOn (fun s => (shifted domain L (w.physical hS).raw s : ℝ)) (Ioi 0)
  tail : (∫ s in Ioi (0:ℝ), (shifted domain L (w.physical hS).raw s : ℝ)) ≤
    A*(p + η * Fintype.card ι)

attribute [instance] Inputs.finiteNodes

variable (a : Inputs w hS ε q r A η bulk bad p)
    (ν : Measure (E (d-1))) [IsFiniteMeasure ν]

abbrev asSpace (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] : Space :=
  { carrier := Y }

/-- The supplied data determine a sample with the given nodes, masks and section.
The potential constant depends on the total mass of the restriction measure. -/
def sample (a : Inputs w hS ε q r A η bulk bad p)
    (ν : Measure (E (d-1))) [IsFiniteMeasure ν] :
    Sample ε q r A η bulk (Fintype.card ι) bad p := by
  let E₀ := EuclideanSpace.basisFun ι ℝ
  have he := packet_basis hS w.iso a.finite a.estimates.eps a.estimates.eps_le E₀
  let b := he.choose_spec.choose
  have hb := he.choose_spec.choose_spec
  have ht := a.band b
  have hm := compressed_potential a.finite (sectionSpace hS).subtypeₗᵢ (section_support hS) ν
  let P := hm.choose
  let R := hm.choose_spec.choose
  have hr := hm.choose_spec.choose_spec
  let u : SectionBase ε q r := {
    H := asSpace (FourierSpace (d-1))
    Y := asSpace (sectionSpace hS)
    X := asSpace (EuclideanSpace ℝ ι)
    F := asSpace (LowSpace (d-1))
    W := asSpace (Lp ℝ 2 ν)
    p := w.physical hS
    domain := a.domain
    L := a.L
    G := a.G
    Z := a.n
    D := a.D
    estimates := a.estimates
    contraction := packet_contraction hS w.iso
    κ := he.choose
    b := b
    ι := ι
    e := E₀
    bad := a.partialCubes
    normal := fun _ => packet_normal _ _ _
    support := fun i hi => w.full hS i (a.fullCube i hi)
    t := π*weyl (d-1+1)*vol S
    w := ht.choose
    base := hb.2
    N := a.N
    band := a.contract
    bandTrace := ht.choose_spec.2
    finiteIndex := a.index
    integrableIndex := a.integrable
    P := P
    R := R
    factor := hr.1
    c := lowCost (d-1)*ν.real univ
    restriction := fun n v _ => hr.2.2 n v (fun _ => Submodule.mem_top)
  }
  refine { u := u
           regular := ⟨a.dense,a.form,a.nonneg,a.symm,hb.1⟩
           nodes := a.nodes
           withinDomain := a.sub
           count := ?_
           partial_bound := a.partialBound
           raw_bound := a.volumeBound
           band_bound := ht.choose_spec.1
           tail_bound := a.tail
           conditions := a.conditions }
  change (finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = _
  simp

theorem sample_cost : (sample a ν).u.c = lowCost (d-1)*ν.real univ := rfl

def values {m : ℕ} (μ : Measure (E m)) (v : Lp ℝ 2 μ) : E m → ℝ := v

theorem sample_output (v : sectionSpace hS) :
    values ν ((sample a ν).u.R v) =ᵐ[ν] low v.val :=
  (compressed_potential a.finite (sectionSpace hS).subtypeₗᵢ
    (section_support hS) ν).choose_spec.choose_spec.2.1 v

end DrumProof.Grid.Mask.Columns
