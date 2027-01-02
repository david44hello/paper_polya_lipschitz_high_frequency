-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GridPacket
public import DrumProof.Sampling
public import DrumProof.ActivationGeometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {H α : ℝ}
    {I : Index d → Set ℝ}

/-- Enumerate the cells active at a given height, retaining a short interval
for each cell and marking the cells below or at half occupancy. -/
theorem active_list (ho : IsOpen F) (hb : Bornology.IsBounded F) (he : ‖e‖ = 1)
    (hh : 0 < H) (ha : 0 < α) (hi : Activation F f H α I) (t : ℝ) :
    ∃ (k : ℕ) (b : ActiveCells F f (Fin k) H α) (s : Finset (Fin k)),
      (k : ℝ) = activeCount I t ∧
      (s.card : ℝ) = activeCount (partialTimes F f H I) t ∧
      (∀ j, t ∈ I j ↔ ∃ i, b.cell i = j) ∧
      (∀ i, t ∈ Set.Ioo (b.l i) (b.r i) ∧ b.r i - b.l i ≤ 1 ∧
        Set.Ioo (b.l i) (b.r i) ⊆ I (b.cell i)) ∧
      ∀ i, i ∈ s ↔ t ∉ active F f H (1/2) (b.cell i) := by
  classical
  have count (A : Index d → Set ℝ) (v : Finset (Index d))
      (hv : ∀ j, j ∈ v ↔ t ∈ A j) : (v.card : ℝ) = activeCount A t := by
    rw [activeCount,tsum_eq_sum (s := v)]
    · have hone (j) (hj : j ∈ v) : (A j).indicator (1 : ℝ → ℝ) t = 1 :=
        indicator_of_mem ((hv j).mp hj) _
      rw [Finset.sum_congr rfl hone,Finset.sum_const,nsmul_eq_mul,mul_one]
    intro j hj
    exact indicator_of_notMem (mt (hv j).mpr hj) _
  have hfin : {j | t ∈ I j}.Finite :=
    (finite_active hb he hh ha f).subset fun j hj => ⟨t,hi.subset j hj⟩
  let u := hfin.toFinset
  have hu (j) : j ∈ u ↔ t ∈ I j := hfin.mem_toFinset
  let cell : Fin u.card → Index d := fun i => (u.equivFin.symm i).val
  have hinj : Function.Injective cell := fun _ _ h => u.equivFin.symm.injective (Subtype.ext h)
  have hmem (i) : t ∈ I (cell i) := (hu _).mp (u.equivFin.symm i).property
  have hlist (j) : t ∈ I j ↔ ∃ i, cell i = j := by
    constructor
    · intro hj
      exact ⟨u.equivFin ⟨j,(hu j).mpr hj⟩,by simp [cell]⟩
    rintro ⟨i,rfl⟩
    exact hmem i
  choose l r ht hlen hsub _ hl hr using fun i => (hi (cell i)).2 t (hmem i)
  let b : ActiveCells F f (Fin u.card) H α := ⟨ho,cell,hinj,l,r,hl,hr⟩
  let s := Finset.univ.filter fun i => t ∉ active F f H (1/2) (cell i)
  have hs (i) : i ∈ s ↔ t ∉ active F f H (1/2) (cell i) := by simp [s]
  refine ⟨u.card,b,s,count I u hu,?_,hlist,fun i => ⟨ht i,hlen i,hsub i⟩,hs⟩
  rw [← Finset.card_image_of_injective s hinj]
  apply count
  intro j
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,hi',rfl⟩
    exact ⟨hmem i,(hs i).mp hi'⟩
  rintro ⟨hj,hn⟩
  obtain ⟨i,rfl⟩ := (hlist j).mp hj
  exact ⟨i,(hs i).mpr hn,rfl⟩

end DrumProof.Grid.Mask
