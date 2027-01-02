-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketExistence
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Frequency Set MeasureTheory Real Metric Filter Columns
open scoped ENNReal InnerProductSpace

variable {d : ℕ} [NeZero (d-1)] {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Set (E d)} {e : E d} {f : Frame e} {H α C h R : ℝ}
    {S Z : Set (E (d-1))} {γ ε q r s A J bulk bad p : ℝ}

/-- One prototype, shared by all lists at this scale. -/
structure Prototype (d : ℕ) (α H γ ε q r : ℝ) where
  R : ℝ
  C : ℝ
  h : ℝ
  s : ℝ
  seed : Seed (ball (0:E (d-1)) R) q s C
  fits : 2*R ≤ H
  side : 0 < H
  maskError : 0 ≤ h
  small : h ≤ 1/2
  loss : 2*α*H^(d-1)*C^2 ≤ h^2
  scale : Scales α H h γ ε q r s
  unit : q ≤ 1

theorem prototypes (d : ℕ) [NeZero (d-1)] (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (he : 0 < ε) (he' : ε ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hr : 0 < r) (hr' : r ≤ q) (hab : 12*ε^2*q ≤ penalty ε/2) :
    ∃ H₀ : ℝ, 10 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
        Nonempty (Prototype d α H γ ε q r) := by
  obtain ⟨s,hs,h⟩ := thresholds d hq hr
  obtain ⟨R,C,_,⟨a⟩⟩ := seed_exists (m := d-1) hq hq' hs
  refine ⟨max 10 (2*R),le_max_left _ _,?_⟩
  intro H hh
  have hp : 0 < H := by linarith [(max_le_iff.mp hh).1]
  obtain ⟨b,α₀,hb,hb',ha,h₁,h₂,hf⟩ := h (3/√γ) (by positivity) C H hp
  exact ⟨α₀,ha,fun α hα hα' => ⟨⟨R,C,b,s,a,(max_le_iff.mp hh).2,hp,hb.le,hb',hf α hα hα',
    ⟨hα.le,hg,hg',he,he',hq,hr.le,hr',hab,hs.le,h₁,h₂⟩,hq'⟩⟩⟩

structure ActiveCells (F : Set (E d)) {e : E d} (f : Frame e) (ι : Type) (H α : ℝ) where
  openSet : IsOpen F
  cell : ι → Index d
  distinct : Function.Injective cell
  l : ι → ℝ
  r : ι → ℝ
  left : ∀ i, occupied F f H (cell i) (l i) ≤ α*H^(d-1)
  right : ∀ i, occupied F f H (cell i) (r i) ≤ α*H^(d-1)

namespace Prototype
variable (a : Prototype d α H γ ε q r) (b : ActiveCells F f ι H α)

def list : Columns F f ι H α a.C a.h where
  openSet := b.openSet
  side := a.side
  cells := b.cell
  distinct := b.distinct
  l := b.l
  r := b.r
  u i := (a.seed.atCell (b.cell i) a.fits).v
  support i := (a.seed.atCell (b.cell i) a.fits).vs
  norm i := (a.seed.atCell (b.cell i) a.fits).unit
  bound i := (a.seed.atCell (b.cell i) a.fits).uniform
  left := b.left
  right := b.right
  error := a.maskError
  small := a.small
  loss := a.loss

def waves : Waves (a.list b) q a.s where
  a i := (a.seed.atCell (b.cell i) a.fits).a
  support i := (a.seed.atCell (b.cell i) a.fits).asupp
  spectral i := (a.seed.atCell (b.cell i) a.fits).spectral
  error i := (a.seed.atCell (b.cell i) a.fits).error

/-- Assemble actual samples with the prescribed nodal space. The shifted index
bound is the remaining spectral input. The band estimate uses the motion of S. -/
def inputs (J : ℝ) (ho : IsOpen S) (hf : volume S ≠ ⊤) (hz : volume Z ≠ ⊤)
    (he : vol Z ≤ p) (ha : |lowCost (d-1)| ≤ A)
    (hv : π*weyl (d-1+1)*vol S ≤ bulk + A*p)
    (cells : Finset ι) (hb : (cells.card : ℝ) ≤ bad)
    (hc : ∀ i ∉ cells, cube H (b.cell i) ⊆ S)
    (nodes : Submodule ℝ (sectionSpace ho.measurableSet)) [FiniteDimensional ℝ nodes]
    (hn : nodes ≤ core ho.measurableSet)
    (ht : Motion S p (2*p))
    (hprice : heightCost (d-1) * (3*((d-1:ℕ) * ((d-1:ℕ) + (2:ℝ)))) ≤ A)
    (hi : (∫ t in Ioi (0:ℝ), (shifted (core ho.measurableSet)
      (sectionForm γ ((a.list b).exceptional Z)) (rawOperator ho.measurableSet) t : ℝ)) ≤
      A * (p + 2*α*H^(d-1)*Fintype.card ι)) :
    Inputs (a.list b) ho.measurableSet ε q r A (2*α*H^(d-1)) bulk bad p :=
  assemble (J := J) (ho := ho) (Z := Z) (w := a.list b) {
    finite := hf
    extra := hz
    extraBound := he
    large := ha
    volumeBound := hv
    cells := cells
    partialBound := hb
    full := hc
    nodes := nodes
    sub := hn
    primal := (a.waves b).primal _ a.scale.frequency.le a.unit a.scale.original
    dual := fun v hm => (a.waves b).dual _ a.scale.frequency.le a.unit a.scale.original
      a.scale.kinetic.le _ v hm
    movement := ht
    bandCost := hprice
    shiftedBound := hi
  } a.scale

end Prototype
end DrumProof.Grid.Mask
