-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {F : Set (E (n+2))} {e : E (n+2)} {f : Frame e}
    {H α y : ℝ} {s : Finset (Row n)} {k : ℤ}

private theorem slabBand_index {j : ℤ} (hH : 0 < H)
    (hj : y ∈ slabBand H j) (hk : y ∈ slabBand H k) : j = k := by
  have h₁ := (mul_lt_mul_iff_right₀ hH).mp (hj.1.trans hk.2)
  have h₂ := (mul_lt_mul_iff_right₀ hH).mp (hk.1.trans hj.2)
  have ha : j < k + 1 := by exact_mod_cast h₁
  have hb : k < j + 1 := by exact_mod_cast h₂
  omega

/-- Swapping the first two coordinates slices the long cylinders exactly
into the base region of the rows in the slab containing `y`. -/
theorem longPart_slice_eq_baseRegion (hs : (s : Set (Row n)) = longRows F f H α)
    (hH : 0 < H) (g : ℝ × E (n+1) → ℝ × E (n+1))
    (hg : ∀ (x y : ℝ) (z : E n),
      g (y,(firstFrame n).point (x,z)) = (x,(firstFrame n).point (y,z)))
    (hy : y ∈ slabBand H k) :
    {v : E (n+1) | g (y,v) ∈ longPart F f H α} = baseRegion H (slabRows s k) := by
  have hmem (p : Row n) : p ∈ s ↔ p ∈ longRows F f H α := Set.ext_iff.mp hs p
  ext v
  rw [mem_ofPred_eq, longPart_eq_iUnion hH, baseRegion]
  constructor
  · intro hv
    obtain ⟨⟨x,z⟩,rfl⟩ := (firstFrame n).point_surjective (firstAxis_norm n) v
    rw [hg] at hv
    obtain ⟨p,hp,hx,hc⟩ := mem_iUnion₂.mp hv
    obtain ⟨hj,hz⟩ := (firstFrame_point_mem_cube H p.1 y z).mp hc
    have hk : p.1 (0 : Fin (n+1)) = k := slabBand_index hH hj hy
    exact mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨(hmem p).mpr hp,hk⟩,
      (x,z),⟨hx,hz⟩,rfl⟩
  · intro hv
    obtain ⟨p,hp,⟨x,z⟩,⟨hx,hz⟩,rfl⟩ := mem_iUnion₂.mp hv
    obtain ⟨hps,hk⟩ := Finset.mem_filter.mp hp
    rw [hg]
    refine mem_iUnion₂.mpr ⟨p,(hmem p).mp hps,hx,
      (firstFrame_point_mem_cube H p.1 y z).mpr ⟨?_,hz⟩⟩
    rw [hk]
    exact hy

/-- Components giving distinct rows above a fixed cube are disjoint. -/
theorem separatedRows_of_longRows (hs : (s : Set (Row n)) = longRows F f H α)
    (ho : IsOpen F) (hb : Bornology.IsBounded F) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) : separatedRows s := by
  have hmem (p : Row n) (hp : p ∈ s) : p ∈ longRows F f H α :=
    (Set.ext_iff.mp hs p).mp hp
  constructor
  · intro p hp
    obtain ⟨hI,hl,_⟩ := longRow_endpoints ho hb he hH ha (hmem p hp)
    exact ⟨hI,hl⟩
  · intro p hp q hq hj hne
    obtain ⟨x,_,hpI,_⟩ := hmem p hp
    obtain ⟨y,_,hqI,_⟩ := hmem q hq
    refine Set.disjoint_left.mpr fun t htp htq => hne (Prod.ext hj ?_)
    rw [hpI] at htp
    rw [hqI] at htq
    rw [hpI,hqI,connectedComponentIn_eq htp,connectedComponentIn_eq htq,hj]

theorem separatedRows_slabRows (hs : separatedRows s) (k : ℤ) :
    separatedRows (slabRows s k) := by
  have hsub : slabRows s k ⊆ s := Finset.filter_subset _ _
  exact ⟨fun p hp => hs.1 p (hsub hp),
    fun p hp q hq => hs.2 p (hsub hp) q (hsub hq)⟩

private theorem firstFrame_point_embedding (n : ℕ) :
    MeasurableEmbedding (firstFrame n).point := by
  have he : Topology.IsClosedEmbedding (firstFrame n).point :=
    ((firstFrame n).join (firstAxis_norm n)).isometry.isClosedEmbedding.comp
      (WithLp.homeomorphProd 2 ℝ (E n)).symm.isClosedEmbedding
  exact he.measurableEmbedding

theorem baseRegion_measurable (hs : separatedRows s) (_hH : 0 < H) :
    MeasurableSet (baseRegion H s) := by
  apply s.measurableSet_biUnion
  intro p hp
  apply (firstFrame_point_embedding n).measurableSet_image'
  apply MeasurableSet.prod
  · rw [(hs.1 p hp).1]
    exact measurableSet_Ioo
  · exact (cube_open (d := n+1) H (fun i => p.1 i.succ)).measurableSet

theorem baseRegion_finite (hs : separatedRows s) (_hH : 0 < H) :
    volume (baseRegion H s) ≠ ⊤ := by
  apply measure_biUnion_ne_top s.finite_toSet
  intro p hp
  have hem := firstFrame_point_embedding n
  rw [← ((firstFrame n).measure_preserving (firstAxis_norm n)).measure_preimage_emb hem,
    hem.injective.preimage_image, Measure.volume_eq_prod, Measure.prod_prod]
  apply ENNReal.mul_ne_top
  · rw [(hs.1 p hp).1, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  · exact cube_finite (d := n+1) H (fun i => p.1 i.succ)

end DrumProof.Grid.Frequency
