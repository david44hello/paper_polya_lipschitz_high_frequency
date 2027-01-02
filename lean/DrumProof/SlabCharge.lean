-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabRiesz
public import DrumProof.ConvexTubeCost
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {m : ℕ} {K Z : Set (E m)} {t η A b T B C δ : ℝ}

private theorem tube_unit (K : Set (E m)) : tube K 1 ⊆ tube K 2 := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨y,hy,ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hxy⟩

private theorem surface_shadow (h : InballArea m) (hmono : SurfaceMono m)
    (hK : Body K) (hZ : Body Z) (hr : 2 ≤ inradius Z) (hs : K ⊆ Z) :
    surface K ≤ m*(vol Z/inradius Z) := by
  rw [← mul_div_assoc]
  exact (hmono _ _ hK hZ hs).trans ((le_div_iff₀' (by linarith)).mpr (h Z hZ))

private theorem charge_error {p X p' y q e D N : ℝ} (hp : 0 ≤ p)
    (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hx : p' ≤ B*η*p) (hy : y ≤ q + D*p' + e)
    (hs : X*B + (D+N)*B*η ≤ δ) :
    y + X*(B*p) + N*p' ≤ q + δ*p + e := by
  linarith only [hy,mul_le_mul_of_nonneg_left hx (add_nonneg hD hN),
    mul_le_mul_of_nonneg_right hs hp]

/-- The comparison on an arbitrary nonempty section of the same outer
projection. Only the term for short end layers has a fixed positive
coefficient. All other errors can be made arbitrarily small. -/
theorem slab_charge (hm : 2 ≤ m) (hl : LayerBound m) (hmono : SurfaceMono m)
    (hcp : ParallelCoarea m) (hia : InballArea m)
    (hb : 0 < b) (hT : 1 ≤ T)
    (h : ∀ S : Set (E m), Body S → T ≤ inradius S →
      halfMean S 1 ≤ π * weyl (m+1) * vol S - b * surface S)
    (hA : 0 < A) (hδ : 0 < δ) :
    ∃ t η M : ℝ, 0 < t ∧ t ≤ 1/250 ∧ 0 < η ∧ 0 ≤ M ∧
      ∀ {Z K : Set (E m)}, Body Z → 2 ≤ inradius Z → Body K → K ⊆ Z →
      ∀ E : Prop, ∀ [Decidable E], (¬E → T ≤ inradius K) →
      ∃ w : WallSection m t η, w.K = K ∧ w.σ = 0 ∧
        wallBudget A w ≤ π*weyl (m+1)*vol K - b*surface K +
          δ*(vol Z/inradius Z) + if E then M*(vol Z/inradius Z) else 0 := by
  have hm' : 1 ≤ m := by omega
  obtain ⟨B,hB,hcost⟩ := convex_tube_cost hm hmono hcp hia
  obtain ⟨C,hC,hw⟩ := priced_wall m hm'
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨t,η,ht,ht',hη,hη',hs⟩ := price_scales m hA hC' hB hδ
  have hd := densityRate_pos m
  have hT' := zero_lt_one.trans_le hT
  let M := (densityRate m*T+b)*m
  refine ⟨t,η,M,ht,ht',hη,by unfold M; positivity,?_⟩
  intro Z K hZ hr hK hk E _ he
  let p := vol Z / inradius Z
  have hp : 0 ≤ p := div_nonneg (vol_nonneg _) (by linarith)
  obtain ⟨h₀,h₁⟩ := hcost hZ hr hk hK.1 hK.2.2.2
  have hfin : volume (tube K 2) ≠ ⊤ := by
    rw [tube,← thickening_eq_biUnion_ball]
    exact (hK.2.2.1.closure.subset frontier_subset_closure).thickening.measure_lt_top.ne
  obtain ⟨w,v,hk',hσ,hp',hc,hu⟩ := hw hK.1 hK.2.2.1 ht' hη
    ((measureReal_mono (tube_unit K) hfin).trans h₀)
    ((measureReal_mono (buffer_tube K hη hη') hfin).trans h₀)
  have h₂ := half_section hm' hb hT hl hmono h hK hη v he
  have h₃ : (if E then (densityRate m*T+b)*surface K else 0) ≤
      if E then M*p else 0 := by
    split
    · unfold M
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (surface_shadow hia hmono hK hZ hr hk) (by positivity)
    exact le_rfl
  let N := bufferRate t*densityRate m
  let X := 2*A*(t*logCost (m+3) t)*C
  have hN : 0 ≤ N := by unfold N bufferRate; positivity
  have hD : 0 ≤ π*weyl (m+1)+densityRate m := add_nonneg
    (mul_nonneg pi_pos.le (weyl_pos _).le) hd.le
  have hh := charge_error (X := X) hp hD hN (h₁ η hη hη'.le)
    (h₂.trans (add_le_add le_rfl h₃)) hs
  refine ⟨w,hk',hσ,?_⟩
  apply le_trans _ hh
  rw [wallBudget,hp',hu,hc]
  unfold p X N densityRate
  exact le_of_eq (by ring)

end DrumProof.LongSlab
