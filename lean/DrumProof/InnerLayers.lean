-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.HighRank
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {t : ℝ}

theorem innerLayer_subset (ht : 0 ≤ t) : innerLayer U t ⊆ U := by
  rintro x ⟨r,hr,h⟩
  exact h (Metric.mem_ball_self (ht.trans_lt hr))

theorem innerLayer_open (U : Set (E d)) (t : ℝ) : IsOpen (innerLayer U t) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r,hr,h⟩
  refine ⟨(r-t)/2,by linarith,?_⟩
  intro y hy
  refine ⟨(r+t)/2,by linarith, ?_⟩
  intro z hz
  apply h
  rw [Metric.mem_ball] at hz hy ⊢
  linarith [dist_triangle z y x]

theorem innerLayer_convex (hc : Convex ℝ U) (t : ℝ) : Convex ℝ (innerLayer U t) := by
  rintro x ⟨r,hr,hx⟩ y ⟨s,hs,hy⟩ a b ha hb hab
  refine ⟨min r s, lt_min hr hs,?_⟩
  intro z hz
  let v := z - (a • x + b • y)
  have hv : ‖v‖ < min r s := by simpa [v,dist_eq_norm] using hz
  have h₁ := hx (show x + v ∈ Metric.ball x r by
    simpa [Metric.mem_ball,dist_eq_norm] using (lt_min_iff.mp hv).1)
  have h₂ := hy (show y + v ∈ Metric.ball y s by
    simpa [Metric.mem_ball,dist_eq_norm] using (lt_min_iff.mp hv).2)
  have h := hc h₁ h₂ ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at h
  simpa only [v,add_sub_cancel] using h

theorem Body.inner (hU : Body U) (ht : 0 < t) (hr : t < inradius U) :
    Body (innerLayer U t) := by
  obtain ⟨x,hx⟩ := hU.2.1
  have hne : {r : ℝ | 0 ≤ r ∧ ∃ y, Metric.ball y r ⊆ U}.Nonempty :=
    ⟨0,le_rfl,x,by simp⟩
  obtain ⟨r,⟨_,y,hy⟩,htr⟩ := exists_lt_of_lt_csSup hne hr
  exact ⟨innerLayer_open U _,⟨y,r,htr,hy⟩,hU.2.2.1.subset (innerLayer_subset ht.le),
    innerLayer_convex hU.2.2.2 _⟩

theorem surface_nonneg (U : Set (E d)) : 0 ≤ surface U := by
  unfold surface vol
  positivity

/-- Section 4, the inner parallel layer argument. -/
theorem inner_layer_bound (hd : 1 ≤ d) (hco : DistanceCoarea d) (hmono : SurfaceMono d) :
    LayerBound d := by
  intro U hU
  have hr := hU.inradius_pos hd
  calc
    vol U = _ := hco U hU
    _ ≤ ∫ _t in Ioo 0 (inradius U), surface U := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun t => surface_nonneg _)
        (integrableOn_const (s := Ioo 0 (inradius U)) (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hmono _ _ (hU.inner ht.1 ht.2) hU (innerLayer_subset ht.1.le)
    _ = _ := by simp [hr.le, smul_eq_mul]

theorem high_rank_three_of_coarea (h₁ : Eccentric 3) (h₉ : UniformSurface 3)
    (hJohn : JohnExistence 3) (hco : DistanceCoarea 3) (hmono : SurfaceMono 3) :
    HighVolume 3 ∧ HighRank3 :=
  theorem_11_1 h₁ h₉ hJohn (inner_layer_bound (by decide) hco hmono)

end DrumProof
