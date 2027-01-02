-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Cubes
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

namespace Grid
variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}

abbrev ProductSpace (d : ℕ) := ℝ × E (d-1)

def marked (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) : Set (ProductSpace d) :=
  ⋃ j : Index d, (active U f H α j) ×ˢ (cube H j)

theorem marked_open (hU : IsOpen U) (f : Frame e) (hH : 0 < H) (ha : 0 < α) :
    IsOpen (marked U f H α) :=
  isOpen_iUnion fun j => (active_open hU f hH ha j).prod (cube_open _ _)

theorem active_bddBelow (hU : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (j : Index d) :
    BddBelow (active U f H α j) := by
  obtain ⟨R,hR⟩ := hU.subset_ball 0
  refine ⟨-R,?_⟩
  intro t ht
  have hn : {y ∈ cube H j | t • e + f.trans y ∈ U}.Nonempty := by
    by_contra hn
    have hm : α * H^(d-1) < occupied U f H j t := ht
    simp [occupied,vol,Set.not_nonempty_iff_eq_empty.mp hn] at hm
    exact (not_lt_of_ge (by positivity)) hm
  obtain ⟨y,_,hy⟩ := hn
  have h := abs_real_inner_le_norm (t • e + f.trans y) e
  rw [inner_add_left,real_inner_smul_left,f.orthogonal,real_inner_self_eq_norm_sq,
    he,one_pow,mul_one,add_zero,mul_one] at h
  have hl : ‖t • e + f.trans y‖ < R := by simpa [Metric.mem_ball] using hR hy
  exact (abs_lt.mp (h.trans_lt hl)).1.le

theorem missed_end {S : Set ℝ} (hs : BddBelow S) {x t : ℝ} (hx : x ∈ S)
    (ht : t ∈ Icc (0:ℝ) 1) (hn : x-t ∉ S) :
    x ∈ Icc (sInf (connectedComponentIn S x)) (sInf (connectedComponentIn S x) + 1) := by
  have hsub := connectedComponentIn_subset S x
  have hmem := mem_connectedComponentIn hx
  refine ⟨csInf_le (hs.mono hsub) hmem,?_⟩
  by_contra! hbad
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt ⟨x,hmem⟩
    (show sInf (connectedComponentIn S x) < x-t by linarith [ht.2])
  exact hn (hsub (isPreconnected_connectedComponentIn.ordConnected.out hy hmem
    ⟨hy'.le,by linarith [ht.1]⟩))

def heads (p : Index d × Set ℝ) (H : ℝ) : Set (ProductSpace d) :=
  (Icc (sInf p.2) (sInf p.2 + 1)) ×ˢ (cube H p.1)

def advance (t : ℝ) (A : Set (ProductSpace d)) : Set (ProductSpace d) :=
  (fun z => z - (t,0)) ⁻¹' A

theorem missed_cover (hU : Bornology.IsBounded U) (he : ‖e‖ = 1) (f : Frame e)
    (hH : 0 < H) (ha : 0 < α) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    marked U f H α \ advance t (marked U f H α) ⊆
      (⋃ p ∈ longRows U f H α, heads p H) ∪
      (⋃ j : Index d, shortTimes U f H α j ×ˢ cube H j) := by
  rintro ⟨x,y⟩ ⟨hm,hn⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  obtain ⟨hx,hy⟩ := hj
  change x ∈ active U f H α j at hx
  have hn' : x-t ∉ active U f H α j := by
    intro hh
    apply hn
    change (x-t,y-0) ∈ marked U f H α
    rw [sub_zero]
    exact mem_iUnion.mpr ⟨j,hh,hy⟩
  rcases le_or_gt 1 (volume.real (connectedComponentIn (active U f H α j) x)) with h|h
  · exact .inl (mem_iUnion₂.mpr ⟨(j,connectedComponentIn (active U f H α j) x),
      ⟨x,hx,rfl,h⟩,missed_end (active_bddBelow hU he hH ha j) hx ht hn',hy⟩)
  · exact .inr (mem_iUnion.mpr ⟨j,⟨hx,h⟩,hy⟩)

theorem heads_measure (p : Index d × Set ℝ) (H : ℝ) :
    volume (heads p H) = ENNReal.ofReal H ^ (d-1) := by
  rw [heads,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,cube_measure]
  simp

theorem missed_volume (hU : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hg : regular U f H α) :
    volume (marked U f H α \ advance t (marked U f H α)) ≤
      ENNReal.ofReal (massLong U f H α + massShort U f H α) := by
  have hl : volume (⋃ p ∈ longRows U f H α, heads p H) ≤ ENNReal.ofReal (massLong U f H α) := by
    classical
    let s := hg.1.toFinset
    have hf : (↑s : Set (Index d × Set ℝ)) = longRows U f H α := hg.1.coe_toFinset
    have h := measure_biUnion_finset_le (μ := volume) s (fun p => heads p H)
    rw [← hf]
    simp only [Finset.mem_coe]
    apply h.trans
    simp only [heads_measure,Finset.sum_const,nsmul_eq_mul,massLong,
      ENNReal.ofReal_mul (pow_nonneg hH.le (d-1)), ENNReal.ofReal_pow hH.le, ENNReal.ofReal_natCast]
    rw [mul_comm,Set.ncard_eq_toFinset_card _ hg.1]
  have hs : volume (⋃ j : Index d, shortTimes U f H α j ×ˢ cube H j) ≤
      ENNReal.ofReal (massShort U f H α) := by
    refine (measure_iUnion_le _).trans ?_
    rw [massShort, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hH.le,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hg.2.1, ← ENNReal.tsum_mul_left]
    apply le_of_eq
    refine tsum_congr fun j => ?_
    rw [Measure.volume_eq_prod,Measure.prod_prod,cube_measure,Measure.real,
      ENNReal.ofReal_toReal (hg.2.2 j),mul_comm]
  have hn : 0 ≤ massLong U f H α := by unfold massLong; positivity
  have hy : 0 ≤ massShort U f H α :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ => measureReal_nonneg)
  rw [ENNReal.ofReal_add hn hy]
  exact (measure_mono (missed_cover hU he f hH ha ht)).trans
    ((measure_union_le _ _).trans (add_le_add hl hs))

end Grid
end DrumProof
