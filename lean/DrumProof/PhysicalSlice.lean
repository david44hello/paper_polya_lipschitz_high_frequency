-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MajorityInputs
public import DrumProof.NodeMargin
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency Columns

/-- Data of a sampled comparison section and its two traces in the original
trial space. Endpoints of an activation can lie beyond this one mesh cell. -/
structure PhysicalSlice {d : ℕ} (F : Set (E d)) {e : E d} (f : Frame e)
    (I : Index d → Set ℝ) (H α l r t p : ℝ) (V : Submodule ℝ (E d → ℝ)) where
  regular : HeightControl F f H t p
  k : ℕ
  b : ActiveCells F f (Fin k) H α
  cells : Finset (Fin k)
  count : (k:ℝ) = activeCount I t
  partialCount : (cells.card:ℝ) = activeCount (partialTimes F f H I) t
  indices : ∀ j, t ∈ I j ↔ ∃ i, b.cell i = j
  endpoints : ∀ i, t ∈ Ioo (b.l i) (b.r i) ∧ b.r i - b.l i ≤ 1 ∧
    Ioo (b.l i) (b.r i) ⊆ I (b.cell i)
  partialCells : ∀ i, i ∈ cells ↔ t ∉ active F f H (1/2) (b.cell i)
  L : V →ₗ[ℝ] sectionSpace (enlarged_open (f := f) (H := H) (t := t) b.openSet).measurableSet
  R : V →ₗ[ℝ] sectionSpace (enlarged_open (f := f) (H := H) (t := t) b.openSet).measurableSet
  nodes : Submodule ℝ (sectionSpace (enlarged_open (f := f) (H := H) (t := t) b.openSet).measurableSet)
  [finite : FiniteDimensional ℝ nodes]
  sub : nodes ≤ core _
  left : LinearMap.range L ≤ nodes
  right : LinearMap.range R ≤ nodes
  leftTrace : ∀ v : V, (fun y => v.val (f.point (l,y))) =ᵐ[volume] (L v).val
  rightTrace : ∀ v : V, (fun y => v.val (f.point (r,y))) =ᵐ[volume] (R v).val

attribute [instance] PhysicalSlice.finite

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {V : Submodule ℝ (E d → ℝ)} {H α γ ε q r A p t l s : ℝ}

theorem physical_slices [FiniteDimensional ℝ V] (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (he : ‖e‖ = 1) (hh : 0 < H) (ha : 0 < α) (hi : Activation F f H α I)
    (hv : V ≤ testFunctions F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l s t p : ℝ, t ∈ Ioo l s → s-l < δ →
      HeightControl F f H t p → Nonempty (PhysicalSlice F f I H α l s t p V) := by
  obtain ⟨K,_,_,hk,δ,hd,hm⟩ := node_margin ho he f hv
  refine ⟨δ,hd,?_⟩
  intro l s t p ht hw hp
  obtain ⟨k,b,c,hk',hc,he',h1,h2⟩ := active_list ho hb he hh ha hi t
  have ho' : IsOpen (enlarged F f H t) := enlarged_open ho
  have hl := hm l t (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2])
  have hr := hm s t (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2])
  obtain ⟨L,R,N,hn,hn',hL,hR,hL',hR'⟩ := node_pair f hk ho'.measurableSet l s
    (hl.trans subset_union_left) (hr.trans subset_union_left)
  let _ : FiniteDimensional ℝ N := hn
  exact ⟨⟨hp,k,b,c,hk',hc,he',h1,h2,L,R,N,hn',hL,hR,hL',hR'⟩⟩

namespace PhysicalSlice
variable [NeZero (d-1)] (a : Prototype d α H γ ε q r) (g : Prototype.Rates d γ A)
    (w : PhysicalSlice F f I H α l s t p V) (J : ℝ)
    (ν : Measure (E (d-1))) [IsFiniteMeasure ν]

def data := a.atHeight g w.b J w.regular w.cells w.partialCount.le
  (fun i hi => not_not.mp (mt (w.partialCells i).mpr hi)) w.nodes w.sub

def sample : Sample ε q r A (2*α*H^(d-1)) (π*weyl d*vol (sectionAt F f t))
    (activeCount I t) (activeCount (partialTimes F f H I) t) p := by
  let v := Columns.sample (data a g w J) ν
  have heq : (Fintype.card (Fin w.k) : ℝ) = activeCount I t := by
    rw [Fintype.card_fin]; exact w.count
  exact { v with
    count := v.count.trans heq
    tail_bound := by rw [← heq]; exact v.tail_bound
    conditions := by rw [← heq]; exact v.conditions }

theorem cost : (sample a g w J ν).u.c = lowCost (d-1) * ν.real univ := rfl

theorem left_mem (v : V) :
    (show (sample a g w J ν).u.Y.carrier from w.L v) ∈ (sample a g w J ν).nodes :=
  w.left (LinearMap.mem_range_self _ _)

theorem right_mem (v : V) :
    (show (sample a g w J ν).u.Y.carrier from w.R v) ∈ (sample a g w J ν).nodes :=
  w.right (LinearMap.mem_range_self _ _)

end PhysicalSlice

end DrumProof.Grid.Mask
