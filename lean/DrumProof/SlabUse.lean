-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabIntegral
public import DrumProof.SlabCharge
public import DrumProof.EndLayers
public import DrumProof.ConvexSlabs
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {d : ℕ} {e : E d} {U : Set (E d)} {t η A b T M δ l u : ℝ}

theorem half_inball (hd : 1 ≤ d) (hU : Body U) :
    ∃ z, ball z (inradius U/2) ⊆ U := by
  have hne : {r : ℝ | 0 ≤ r ∧ ∃ z, ball z r ⊆ U}.Nonempty :=
    ⟨0,le_rfl,0,by simp⟩
  obtain ⟨r,⟨_,z,hz⟩,hr⟩ := exists_lt_of_lt_csSup hne (half_lt_self (hU.inradius_pos hd))
  exact ⟨z,(ball_subset_ball hr.le).trans hz⟩

theorem slice_body (hU : Body U) (he : ‖e‖=1) (f : Frame e)
    {x : ℝ} (hx : x ∈ heights U f) :
    Body (sectionAt U f x) := by
  refine ⟨Slice.open_section hU.1 _ _,hx,
    (shadow_body hU he f).2.2.1.subset (subset_iUnion (sectionAt U f) x),
    Slice.convex_slice he f ?_⟩
  intro y hy z hz a c ha hc hac
  refine ⟨hU.2.2.2 hy.1 hz.1 ha hc hac,?_⟩
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hy.2,hz.2,← add_mul,hac,one_mul]

/-- A slab not in the end layers sees a section containing a ball of
radius T. In either layer one can use the coarser trace bound. -/
theorem section_budget (hd : 3 ≤ d) (hU : Body U) (he : ‖e‖ = 1) (f : Frame e)
    (heq : heights U f = Ioo l u) (hT : 1 ≤ T) (hr : T < inradius U/2)
    (h : ∀ {Z K : Set (E (d-1))}, Body Z → 2 ≤ inradius Z → Body K → K ⊆ Z →
      ∀ E : Prop, ∀ [Decidable E], (¬E → T ≤ inradius K) →
      ∃ w : WallSection (d-1) t η, w.K = K ∧ w.σ = 0 ∧
        wallBudget A w ≤ π*weyl (d-1+1)*vol K - b*surface K +
          δ*(vol Z/inradius Z) + if E then M*(vol Z/inradius Z) else 0) :
    ∀ x ∈ Ioo l u, GoodAnchor f U t η A
      (sectionBudget U f l u (T/(inradius U/2)*diam U) b δ M
        (vol (shadow U f)/inradius (shadow U f))) x := by
  classical
  intro x hx
  have hx' : x ∈ heights U f := heq.symm ▸ hx
  have hr' : 2 ≤ inradius (shadow U f) :=
    (show 2 ≤ inradius U by linarith only [hr,hT]).trans (inradius_shadow (by omega) hU he f)
  let w := T/(inradius U/2)*diam U
  have hgood (hn : x ∉ stripEnds l u w) : T ≤ inradius (sectionAt U f x) := by
    obtain ⟨z,hz⟩ := half_inball (by omega) hU
    exact end_clearance (by omega) hU he f heq (by linarith) (by linarith) hr hz
      (of_not_not fun h => hn ⟨hx,h⟩)
  obtain ⟨v,hk,hσ,hc⟩ := h (shadow_body hU he f) hr' (slice_body hU he f hx')
    (subset_iUnion (sectionAt U f) x) (x ∈ stripEnds l u w) hgood
  refine ⟨v,hk,hσ,hc.trans_eq ?_⟩
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ d),sectionBudget,indicator_of_mem hx]
  by_cases hx'' : x ∈ stripEnds l u w
  · rw [ite_eq_left hx'',indicator_of_mem hx'']
  rw [ite_eq_right hx'',indicator_of_notMem hx'']

end DrumProof.LongSlab
