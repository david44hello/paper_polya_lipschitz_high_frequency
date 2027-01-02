-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GridGeometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid

variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}

theorem active_witness (hH : 0 < H) (ha : 0 < α)
    {j : Index d} {t : ℝ} (ht : t ∈ active U f H α j) :
    ∃ y ∈ cube H j, f.point (t,y) ∈ U := by
  by_contra hn
  have hempty : {y ∈ cube H j | t • e + f.trans y ∈ U} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => hn ⟨y,hy.1,hy.2⟩
  have hp : α * H^(d-1) < occupied U f H j t := ht
  simp [occupied,vol,hempty] at hp
  exact (not_lt_of_ge (by positivity)) hp

theorem active_inside {R : ℝ} (hU : U ⊆ Metric.ball 0 R) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (f : Frame e) (j : Index d) :
    active U f H α j ⊆ Icc (-R) R := by
  intro t ht
  obtain ⟨y,_,hy⟩ := active_witness hH ha ht
  have h := abs_real_inner_le_norm (t • e + f.trans y) e
  rw [inner_add_left,real_inner_smul_left,f.orthogonal,real_inner_self_eq_norm_sq,
    he,one_pow,mul_one,add_zero,mul_one] at h
  have hl : ‖t • e + f.trans y‖ < R := by simpa [Metric.mem_ball,Frame.point] using hU hy
  exact abs_le.mp (h.trans hl.le)

theorem finite_active (hU : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (f : Frame e) :
    {j | (active U f H α j).Nonempty}.Finite := by
  obtain ⟨R,hR⟩ := hU.subset_ball 0
  obtain ⟨n,hn⟩ := exists_nat_gt (2*R/H+1)
  have hmax : 2*R < ((n:ℝ)-1)*H := (div_lt_iff₀ hH).mp (by linarith)
  refine (Set.Finite.pi' (t := fun _ : Fin (d-1) => Icc (-(n:ℤ)) n)
    (fun _ => finite_Icc _ _)).subset ?_
  rintro j ⟨t,ht⟩ i
  obtain ⟨y,hy,hu⟩ := active_witness hH ha ht
  have hx : ‖t • e + f.trans y‖ < R := by simpa [Metric.mem_ball,Frame.point] using hR hu
  have ht' := abs_le.mpr (active_inside hR he hH ha f j ht)
  have hh := norm_sub_le (t • e + f.trans y) (t • e)
  rw [add_sub_cancel_left,f.trans.norm_map,norm_smul,Real.norm_eq_abs,he,mul_one] at hh
  have hy' := PiLp.norm_apply_le y i
  rw [Real.norm_eq_abs] at hy'
  have hi : -(n:ℝ) ≤ j i ∧ (j i:ℝ) ≤ n := by
    constructor
    · apply le_of_mul_le_mul_left _ hH
      linarith [(hy i).2,(abs_le.mp hy').1]
    · apply le_of_mul_le_mul_left _ hH
      linarith [(hy i).1,(abs_le.mp hy').2]
  exact_mod_cast hi

theorem few_long {S : Set ℝ} (ho : IsOpen S) (hv : volume S ≠ ⊤) :
    {I | ∃ x ∈ S, I = connectedComponentIn S x ∧ 1 ≤ volume.real I}.Finite := by
  classical
  by_contra hinf
  obtain ⟨n,hn⟩ := exists_nat_gt (volume.real S)
  obtain ⟨T,hT,hfin,hcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf n
  let s := hfin.toFinset
  have hh : ∀ I ∈ s, ∃ x ∈ S, I = connectedComponentIn S x ∧ 1 ≤ volume.real I :=
    fun I hi => hT (hfin.mem_toFinset.mp hi)
  have hs (I) (hi : I ∈ s) : I ⊆ S := by
    obtain ⟨x,_,rfl,_⟩ := hh I hi
    exact connectedComponentIn_subset _ _
  have hm (I) (hi : I ∈ s) : MeasurableSet I := by
    obtain ⟨x,_,rfl,_⟩ := hh I hi
    exact ho.connectedComponentIn.measurableSet
  have hd : PairwiseDisjoint (↑s : Set (Set ℝ)) (fun I => I) := by
    intro I hi J hj hne
    obtain ⟨x,_,rfl,_⟩ := hh I hi
    obtain ⟨y,_,rfl,_⟩ := hh J hj
    exact Set.disjoint_left.mpr fun z hz hz' =>
      hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  have hu := measureReal_mono (iUnion₂_subset hs) hv
  rw [measureReal_biUnion_finset hd hm (fun I hi => measure_ne_top_of_subset (hs I hi) hv)] at hu
  have hle : ∑ _I ∈ s, (1:ℝ) ≤ ∑ I ∈ s, volume.real I := by
    refine Finset.sum_le_sum fun I hi => ?_
    obtain ⟨_,_,_,h⟩ := hh I hi
    exact h
  have he : s.card = n := (Set.ncard_eq_toFinset_card _ hfin).symm.trans hcard
  exact hn.not_ge (by simpa [he] using hle.trans hu)

theorem regular_of_bounded (ho : IsOpen U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (f : Frame e) : regular U f H α := by
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hf (j : Index d) : volume (active U f H α j) ≠ ⊤ :=
    measure_ne_top_of_subset (active_inside hR he hH ha f j) (by simp)
  have hl := finite_active hb he hH ha f
  constructor
  · let L := fun j : Index d => {I | ∃ x ∈ active U f H α j,
      I = connectedComponentIn (active U f H α j) x ∧ 1 ≤ volume.real I}
    have hfin (j) : (L j).Finite := few_long (active_open ho f hH ha j) (hf j)
    refine (hl.biUnion (fun j _ => (hfin j).image (fun I => (j,I)))).subset ?_
    rintro ⟨j,I⟩ ⟨x,hx,heq,hv⟩
    exact mem_iUnion₂.mpr ⟨j,⟨x,hx⟩,I,⟨x,hx,heq,hv⟩,rfl⟩
  constructor
  · apply summable_of_ne_finset_zero (s := hl.toFinset)
    intro j hj
    have ht : shortTimes U f H α j = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hj (hl.mem_toFinset.mpr ⟨x,hx.1⟩)
    simp [ht]
  · exact fun j => measure_ne_top_of_subset (fun _ hx => hx.1) (hf j)

end Grid
end DrumProof
