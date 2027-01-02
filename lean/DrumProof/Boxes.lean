-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Grid
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid
open TopologicalSpace
variable {d : ℕ}

def box (p : E d × E d) : Set (E d) := {x | ∀ i, p.1 i < x i ∧ x i < p.2 i}

theorem open_box (p : E d × E d) : IsOpen (box p) := by
  rw [box, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)

theorem exists_box {U : Set (E d)} (ho : IsOpen U) {x : E d} (hx : x ∈ U) :
    ∃ p, x ∈ box p ∧ box p ⊆ U := by
  let f := @WithLp.toLp 2 (Fin d → ℝ)
  have hc : Continuous f := PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (ho.preimage hc) x.ofLp hx
  refine ⟨(f (fun i => x i - r), f (fun i => x i + r)),?_,?_⟩
  · intro i
    exact ⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩
  · intro y hy
    apply (show y.ofLp ∈ Metric.ball x.ofLp r → y ∈ U from fun ht => h ht)
    rw [Metric.mem_ball,dist_pi_lt_iff hr]
    intro i
    have hi : x i - r < y i ∧ y i < x i + r := hy i
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith

/-- Increasing cover by finite unions of bounded boxes. -/
theorem exhaustion {U : Set (E d)} (ho : IsOpen U) :
    ∃ (ι : Type) (_ : Nonempty ι) (_ : Countable ι) (_ : SemilatticeSup ι)
      (Z : ι → Set (E d)), (∀ i, IsOpen (Z i) ∧ BoxUnion (Z i) ∧ Z i ⊆ U) ∧
        Monotone Z ∧ ⋃ i, Z i = U := by
  classical
  let P := {p : E d × E d | box p ⊆ U}
  obtain ⟨T,hT,ht,hcover⟩ := isOpen_biUnion_countable
    P box (fun p _ => open_box p)
  let Z := fun s : Finset T => ⋃ p ∈ s, box p.val
  refine ⟨Finset T,inferInstance,by let := ht.to_subtype; infer_instance,inferInstance,Z,?_,?_,?_⟩
  · intro s
    refine ⟨isOpen_biUnion (fun p _ => open_box _),⟨s.image Subtype.val,?_⟩,?_⟩
    · simp [Z,box]
    · intro x hx
      obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp hx
      exact hT p.property hp
  · exact fun i j hij => biUnion_subset_biUnion_left hij
  · ext x
    constructor
    · intro hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp hs
      exact hT p.property hp
    · intro hx
      obtain ⟨p,hxp,hp⟩ := exists_box ho hx
      have he : x ∈ ⋃ p ∈ T, box p := by rw [hcover]; exact mem_iUnion₂.mpr ⟨p,hp,hxp⟩
      obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp he
      let v : T := ⟨q,hq⟩
      exact mem_iUnion.mpr ⟨{v},mem_iUnion₂.mpr ⟨v,Finset.mem_singleton_self _,hxq⟩⟩

end Grid
end DrumProof
