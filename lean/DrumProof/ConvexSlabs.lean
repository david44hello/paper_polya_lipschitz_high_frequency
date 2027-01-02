-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabWidths
public import DrumProof.ConvexOpening
public import DrumProof.EndLayers
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {d : ℕ} [NeZero (d-1)] {U : Set (E d)} {e : E d}
    {l u t η H A : ℝ}

private theorem sample_cost (hU : Body U) (he : ‖e‖ = 1) (f : Frame e)
    (heq : heights U f = Ioo l u) (hlu : l < u)
    (ht : 0 < t) (g : SlabScale (d-1) t η) (hA : 0 < A)
    (hw : t⁻¹ ≤ inradius U)
    {q : ℝ → ℝ} (hi : Integrable q) (hn : ∀ x ∉ Ioc l u, 0 ≤ q x)
    (h : ∀ x ∈ Ioo l u, GoodAnchor f U t η A q x) :
    ∃ (n : ℕ) (a : ℕ → ℝ) (w : ℕ → WallSection (d-1) t η),
      (∀ i < n, a i < a (i+1)) ∧ a 0 = l ∧ a n = u ∧
      (∑ i ∈ Finset.range n, priceLine U f A (a i) (a (i+1)) g (w i)) ≤
        (∫ x, q x) + (g.move*(2*(2*t⁻¹)))*vol (shadow U f) := by
  obtain ⟨n,a,hl,hu,ha⟩ := slab_widths (inv_pos.mpr ht)
    (hw.trans (height_lower hU he f heq))
  have hab (i) (hi : i < n) := sub_pos.mp ((inv_pos.mpr ht).trans_le (ha i hi).1)
  obtain ⟨x,hx,hcost⟩ := sample_mesh hi a hab (by rw [hl,hu]; exact hn)
    (ok := fun _ => True) (by simp)
  have hm := strictMonoOn_Iic_of_lt_succ hab
  have hstep (i) : ∃ w : WallSection (d-1) t η, i < n →
      w.K = sectionAt U f (x i) ∧ w.σ = 0 ∧ wallBudget A w ≤ q (x i) := by
    by_cases h' : i < n
    · have hi : 0 ≤ i := Nat.zero_le _
      have h₁ : l ≤ a i := hl ▸ hm.monotoneOn (Nat.zero_le n) h'.le hi
      have h₂ : a (i+1) ≤ u := hu ▸ hm.monotoneOn h' self_mem_Iic h'
      obtain ⟨w,hw⟩ := h (x i) ⟨h₁.trans_lt (hx i h').1.1,(hx i h').1.2.trans_le h₂⟩
      exact ⟨w,fun _ => hw⟩
    obtain ⟨y,hy⟩ := nonempty_Ioo.mpr hlu
    obtain ⟨w,_⟩ := h _ hy
    exact ⟨w,fun hi => (h' hi).elim⟩
  choose w hw' using hstep
  refine ⟨n,a,w,hab,hl,hu,?_⟩
  have ho := convex_opening hU he f (by positivity : 0 < 2*t⁻¹) a hab
    (fun i hi => (ha i hi).2) w fun i hi => ⟨(hw' i hi).2.1,x i,(hx i hi).1,(hw' i hi).1⟩
  have hp (i) (hi : i < n) :
      priceLine U f A (a i) (a (i+1)) g (w i) ≤
        (a (i+1)-a i)*q (x i) + g.move * openingVolume U f (a i) (a (i+1)) (w i) := by
    have h₁ : 1 ≤ 1*(a (i+1)-a i)*t := by
      rw [one_mul]
      exact (inv_le_iff_one_le_mul₀ ht).mp (ha i hi).1
    simpa only [one_mul] using anchor_price g (w i) U f hA zero_lt_one
      (hab i hi) h₁ (hw' i hi).2.2
  apply (Finset.sum_le_sum fun i hi => hp i (Finset.mem_range.mp hi)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc g.move]
  exact add_le_add hcost (mul_le_mul_of_nonneg_left ho (g.move_nonneg ht))

/-- Variable samples for one convex body. Every axial fiber misses
at most two slab widths of the comparison, without repeated enlargement. -/
theorem convex_trial (d : ℕ) [NeZero (d-1)] :
    ∃ A : ℝ, 0 < A ∧ ∀ {t η : ℝ}, 0 < t → t ≤ 1/250 → 0 < η →
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {U : Set (E d)} {e : E d} {l u : ℝ},
      Body U → ‖e‖ = 1 → ∀ f : Frame e, heights U f = Ioo l u → l < u →
      t⁻¹ ≤ inradius U → ∀ q : ℝ → ℝ, Integrable q → (∀ x ∉ Ioc l u, 0 ≤ q x) →
      (∀ x ∈ Ioo l u, GoodAnchor f U t η A q x) →
      ∀ n : ℕ, Trial U 1 n → π*n ≤ (∫ x, q x) + P*vol (shadow U f) := by
  obtain ⟨A,hA,h⟩ := wall_count d
  refine ⟨A,hA,?_⟩
  intro t η ht ht' hη
  obtain ⟨g⟩ := scale_exists (d-1) ht ht' hη
  have := g.move_nonneg ht
  refine ⟨g.move*(2*(2*t⁻¹)),by positivity,?_⟩
  intro U e l u hU he f heq hlu hw q hi hn hq n htrial
  obtain ⟨N,a,w,ha,hl,hu,hcost⟩ := sample_cost hU he f heq hlu ht g hA hw hi hn hq
  obtain ⟨V,hV,hv,hN,hE⟩ := htrial
  have hz : BoxUnion (∅ : Set (E d)) := ⟨∅,by simp⟩
  have hneg : Negative U ∅ 1 V := ⟨hV,hv,by simpa using hE⟩
  obtain ⟨D,_,hcount⟩ := h ht ht' hη g 1 zero_lt_one
  have hh := hcount hU.1 hU.2.2.1 f he hz hneg a ha (by rwa [hl,hu])
    (by rw [hl,hu,← heq]; exact fun _ hx => hx) w
  rw [hN,show vol (∅ : Set (E d)) = 0 by simp [vol],mul_zero,add_zero] at hh
  exact hh.trans hcost

end DrumProof.LongSlab
