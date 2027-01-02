-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid
variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}

theorem component_ends {S : Set ℝ} (ho : IsOpen S) (hb : BddBelow S) (ha : BddAbove S)
    {t : ℝ} (ht : t ∈ S) :
    let I := connectedComponentIn S t
    I = Ioo (sInf I) (sSup I) ∧ sInf I ∉ S ∧ sSup I ∉ S := by
  intro I
  have hsub : I ⊆ S := connectedComponentIn_subset _ _
  have hI : IsOpen I := ho.connectedComponentIn
  have hmem : t ∈ I := mem_connectedComponentIn ht
  have hlo := hb.mono hsub
  have hhi := ha.mono hsub
  have hn : I.Nonempty := ⟨_,hmem⟩
  have hc : IsConnected I := ⟨hn,isPreconnected_connectedComponentIn⟩
  have hstrict : I ⊆ Ioo (sInf I) (sSup I) := by
    intro x hx
    obtain ⟨a,b,⟨hl,hr⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hx)
    obtain ⟨u,hu,hu'⟩ := exists_between hl
    obtain ⟨v,hv,hv'⟩ := exists_between hr
    exact ⟨lt_of_le_of_lt (csInf_le hlo (h ⟨hu,hu'.trans hr⟩)) hu',
      lt_of_lt_of_le hv (le_csSup hhi (h ⟨hl.trans hv,hv'⟩))⟩
  have hclosed (x) (hx : x ∈ closure I) (hs : x ∈ S) : x ∈ I := by
    have hconn := hc.2.subset_closure (subset_insert x I) (insert_subset hx subset_closure)
    exact hconn.subset_connectedComponentIn (subset_insert x I hmem) (insert_subset hs hsub)
      (mem_insert _ _)
  exact ⟨hstrict.antisymm (hc.Ioo_csInf_csSup_subset hlo hhi),
    fun h => (lt_irrefl _ (hstrict (hclosed _ (csInf_mem_closure hn hlo) h)).1),
    fun h => (lt_irrefl _ (hstrict (hclosed _ (csSup_mem_closure hn hhi) h)).2)⟩

theorem short_open (ho : IsOpen U) (hH : 0 < H) (ha : 0 < α) (f : Frame e) (j : Index d) :
    IsOpen (shortTimes U f H α j) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,hsmall⟩
  have hc : IsOpen (connectedComponentIn (active U f H α j) x) :=
    (active_open ho f hH ha j).connectedComponentIn
  apply mem_of_superset (hc.mem_nhds (mem_connectedComponentIn hx))
  intro y hy
  exact ⟨connectedComponentIn_subset _ _ hy,by rwa [← connectedComponentIn_eq hy]⟩

/-- An open activation set is the disjoint union of its component intervals.
For each active height require such an interval with the two endpoint tests. -/
def Activation (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) (A : Index d → Set ℝ) : Prop :=
  ∀ j, IsOpen (A j) ∧ ∀ t ∈ A j, ∃ a b : ℝ, t ∈ Ioo a b ∧ b-a ≤ 1 ∧
    Ioo a b ⊆ A j ∧ Ioo a b ⊆ active U f H α j ∧
    occupied U f H j a ≤ α * H^(d-1) ∧ occupied U f H j b ≤ α * H^(d-1)

theorem short_activation (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (he : ‖e‖ = 1) (hH : 0 < H) (ha : 0 < α) (f : Frame e) :
    Activation U f H α (shortTimes U f H α) := by
  intro j
  refine ⟨short_open ho hH ha f j,?_⟩
  rintro t ⟨ht,hl⟩
  let S := active U f H α j
  let I := connectedComponentIn S t
  have hmem : t ∈ I := mem_connectedComponentIn ht
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hsub := active_inside hR he hH ha f j
  obtain ⟨hI,hlow,hhigh⟩ := component_ends (active_open ho f hH ha j)
    (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub) ht
  have heq : I = Ioo (sInf I) (sSup I) := hI
  have hs : t ∈ Ioo (sInf I) (sSup I) := heq ▸ hmem
  have hvol : volume.real I = sSup I - sInf I :=
    (congrArg volume.real heq).trans (Real.volume_real_Ioo_of_le (hs.1.trans hs.2).le)
  refine ⟨_,_,hs,?_,?_,?_,le_of_not_gt hlow,le_of_not_gt hhigh⟩
  · exact hvol.ge.trans hl.le
  · rw [← heq]
    intro y hy
    exact ⟨connectedComponentIn_subset _ _ hy,by rwa [← connectedComponentIn_eq hy]⟩
  · rw [← heq]; exact connectedComponentIn_subset _ _

def duration (A : Index d → Set ℝ) : ℝ :=
  ∫ t, ∑' j, ((A j).indicator (1 : ℝ → ℝ)) t

theorem total_duration (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (he : ‖e‖ = 1) (hH : 0 < H) (ha : 0 < α) (f : Frame e) :
    massShort U f H α = H^(d-1) * duration (shortTimes U f H α) := by
  classical
  let s := (finite_active hb he hH ha f).toFinset
  let A := shortTimes U f H α
  have hz : ∀ j ∉ s, A j = ∅ := by
    intro j hj
    apply Set.eq_empty_of_forall_notMem
    intro t ht
    exact hj ((finite_active hb he hH ha f).mem_toFinset.mpr ⟨t,ht.1⟩)
  have heq (t : ℝ) : ∑' j, (A j).indicator (1 : ℝ → ℝ) t =
      ∑ j ∈ s, (A j).indicator 1 t :=
    tsum_eq_sum fun i hi => by simp [hz i hi]
  have hi (j) : Integrable ((A j).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1:ℝ)) ((regular_of_bounded ho hb he hH ha f).2.2 j)).integrable_indicator
      (short_open ho hH ha f j).measurableSet
  change _ * (∑' j, volume.real (A j)) = _ * duration A
  unfold duration
  simp_rw [heq]
  rw [integral_finsetSum s (fun j _ => hi j),
    tsum_eq_sum (s := s) (fun j hj => by rw [hz j hj]; simp)]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    (integral_indicator_one (short_open ho hH ha f j).measurableSet).symm

/-- The comparison of Proposition B6.1 as used before passing to arbitrary
measurable potential supports. No boundary regularity of the active cells is required. -/
def MaskedComparison (d : ℕ) : Prop :=
  ∃ b H₀ : ℝ, 0 < b ∧ ∀ H : ℝ, H₀ ≤ H → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ B : ℝ, 0 < B ∧
      ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧ ∀ F : Set (E d), IsOpen F →
        Bornology.IsBounded F → ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e,
        ∀ A, Activation F f H α A →
        ∀ Z : Set (E d), BoxUnion Z → ∀ V, Negative F Z M V →
          b * duration A - B * transverse F e 1 - D * vol Z ≤ Gap F V

theorem short_of_masked (h : MaskedComparison d) : ShortBound d := by
  obtain ⟨b,H₀,hb,h⟩ := h
  refine ⟨max 10 H₀,?_⟩
  intro H hH
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hH
  have hpos : 0 < H := by linarith
  obtain ⟨α₀,hα₀,hα⟩ := h H h₂
  refine ⟨α₀,hα₀,?_⟩
  intro α ha hle
  obtain ⟨B,hB,hM⟩ := hα α ha hle
  refine ⟨b/H^(d-1),B,by positivity,hB,?_⟩
  intro M hm
  obtain ⟨D,hD,hF⟩ := hM M hm
  refine ⟨D,hD,?_⟩
  intro F ho hf e he f Z hZ V hv
  rw [total_duration ho hf he hpos ha f,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact hF F ho hf e he f _ (short_activation ho hf he hpos ha f) Z hZ V hv

theorem directional_of_masked (hd : 2 ≤ d) (hL : LongBound d) (hS : MaskedComparison d) :
    Potential d ∧ Directional d :=
  directional_from_rows hd hL (short_of_masked hS)

end Grid
end DrumProof
