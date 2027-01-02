-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MaskBalance
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set MeasureTheory
open scoped ENNReal

variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e} {A : Index d → Set ℝ}

def finiteIntervals (A : Index d → Set ℝ) : Prop :=
  ∃ s : Finset (Index d × ℝ × ℝ), ∀ j t,
    t ∈ A j ↔ ∃ p ∈ s, p.1 = j ∧ t ∈ Ioo p.2.1 p.2.2

theorem row_finite (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (hs : ∀ j, A j ⊆ active U f H α j) :
    volume (rowSet A H) ≠ ⊤ := by
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  let B := fun j : Index d => Icc (-R) R ×ˢ cube H j
  have hf : ∀ j, volume (B j) ≠ ⊤ := by
    intro j
    unfold B
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (cube_finite _ _)
  have hu : volume (⋃ j ∈ {j | (active U f H α j).Nonempty}, B j) ≠ ⊤ :=
    measure_biUnion_ne_top (finite_active hb he hH ha f) (fun j _ => hf j)
  refine measure_ne_top_of_subset ?_ hu
  rintro ⟨t,y⟩ h
  obtain ⟨j,hj,hy⟩ := mem_iUnion.mp h
  exact mem_iUnion₂.mpr ⟨j,⟨t,hs j hj⟩,active_inside hR he hH ha f j (hs j hj),hy⟩

theorem row_mono {B : Index d → Set ℝ} (h : ∀ j, A j ⊆ B j) :
    rowSet A H ⊆ rowSet B H := by
  intro p hp
  obtain ⟨j,hj,hy⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨j,h j hj,hy⟩

theorem duration_mono (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) {B : Index d → Set ℝ}
    (hm : ∀ j, MeasurableSet (A j)) (hn : ∀ j, MeasurableSet (B j))
    (hs : ∀ j, B j ⊆ active U f H α j) (h : ∀ j, A j ⊆ B j) :
    duration A ≤ duration B := by
  have hd := measureReal_mono (row_mono (H := H) h) (row_finite hb he hH ha hs)
  rw [duration_volume hb he hH ha hm (fun j => (h j).trans (hs j)),
    duration_volume hb he hH ha hn hs] at hd
  exact le_of_mul_le_mul_left hd (by positivity)

theorem compact_subfamily (hA : Activation U f H α A)
    {K : Set (ProductSpace d)} (hc : IsCompact K) (hk : K ⊆ rowSet A H) :
    ∃ B, Activation U f H α B ∧ finiteIntervals B ∧ (∀ j, B j ⊆ A j) ∧ K ⊆ rowSet B H := by
  classical
  let rows := {p : Index d × ℝ × ℝ |
    p.2.2 - p.2.1 ≤ 1 ∧ Ioo p.2.1 p.2.2 ⊆ A p.1 ∧
    Ioo p.2.1 p.2.2 ⊆ active U f H α p.1 ∧
    occupied U f H p.1 p.2.1 ≤ α * H^(d-1) ∧ occupied U f H p.1 p.2.2 ≤ α * H^(d-1)}
  let box := fun p : Index d × ℝ × ℝ => Ioo p.2.1 p.2.2 ×ˢ cube H p.1
  have hcover : K ⊆ ⋃ p ∈ rows, box p := by
    rintro ⟨t,y⟩ ht
    obtain ⟨j,hj,hy⟩ := mem_iUnion.mp (hk ht)
    obtain ⟨a,b,hab,hr⟩ := (hA j).2 t hj
    exact mem_iUnion₂.mpr ⟨(j,a,b),hr,hab,hy⟩
  obtain ⟨s₀,hs₀,hsf,hK₀⟩ := hc.elim_finite_subcover_image (c := box) (b := rows)
    (fun p _ => isOpen_Ioo.prod (cube_open _ _)) hcover
  let s := hsf.toFinset
  have hs : (s : Set (Index d × ℝ × ℝ)) ⊆ rows := by simpa [s] using hs₀
  have hK : K ⊆ ⋃ i ∈ s, box i := by simpa [s] using hK₀
  let B := fun j => {t | ∃ p ∈ s, p.1 = j ∧ t ∈ Ioo p.2.1 p.2.2}
  have hb (j) : B j ⊆ A j := by
    rintro _ ⟨p,hp,rfl,ht⟩
    exact (hs hp).2.1 ht
  refine ⟨B,?_,⟨s,fun _ _ => Iff.rfl⟩,hb,?_⟩
  · intro j
    constructor
    · rw [isOpen_iff_mem_nhds]
      rintro t ⟨p,hp,hj,ht⟩
      exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ hh => ⟨p,hp,hj,hh⟩
    rintro t ⟨p,hp,rfl,ht⟩
    exact ⟨_,_,ht,(hs hp).1,(fun _ hh => ⟨p,hp,rfl,hh⟩),(hs hp).2.2⟩
  intro p hp
  obtain ⟨z,hz,h₁,h₂⟩ := mem_iUnion₂.mp (hK hp)
  exact mem_iUnion.mpr ⟨z.1,⟨z,hz,rfl,h₁⟩,h₂⟩

theorem lower_finite (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (hA : Activation U f H α A)
    {t : ℝ} (ht : 0 ≤ t) (hlt : t < duration A) :
    ∃ B, Activation U f H α B ∧ finiteIntervals B ∧ (∀ j, B j ⊆ A j) ∧ t < duration B := by
  have ho : IsOpen (rowSet A H) := isOpen_iUnion fun j =>
    (hA j).1.prod (cube_open _ _)
  have hf := row_finite hb he hH ha hA.subset
  have heq := duration_volume hb he hH ha (fun j => (hA j).1.measurableSet) hA.subset
  have h₁ : ENNReal.ofReal (H^(d-1)*t) < volume (rowSet A H) := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hf).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    change H^(d-1)*t < volume.real (rowSet A H)
    rw [heq]
    exact mul_lt_mul_of_pos_left hlt (by positivity)
  obtain ⟨K,hk,hc,h₂⟩ := ho.exists_lt_isCompact h₁
  obtain ⟨B,hB,hs,hw,h₃⟩ := compact_subfamily hA hc hk
  refine ⟨B,hB,hs,hw,?_⟩
  have h₄ := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
    (row_finite hb he hH ha hB.subset)).mpr (h₂.trans_le (measure_mono h₃))
  rw [ENNReal.toReal_ofReal (by positivity)] at h₄
  change H^(d-1)*t < volume.real (rowSet B H) at h₄
  rw [duration_volume hb he hH ha (fun j => (hB j).1.measurableSet) hB.subset] at h₄
  exact lt_of_mul_lt_mul_left h₄ (by positivity)

/-- Exhaust the activation intervals. It is enough to prove a linear estimate for
finite families. The coefficient of the total duration need not have a prescribed sign. -/
theorem exhaust_activation (ho : IsOpen U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (hA : Activation U f H α A)
    {a b c : ℝ} (hb' : 0 ≤ b)
    (h : ∀ B, Activation U f H α B → finiteIntervals B →
      a * duration B - b * duration (partialTimes U f H B) ≤ c) :
    a * duration A - b * duration (partialTimes U f H A) ≤ c := by
  have hz : 0 ≤ c := by
    have hh := h (fun _ => ∅) (by simp [Activation]) ⟨∅,by simp⟩
    simpa [duration,partialTimes] using hh
  have hp := mul_nonneg hb' (duration_nonneg (partialTimes U f H A))
  by_cases hpos : 0 < a
  · by_contra! hn
    let t := (c+b*duration (partialTimes U f H A))/a
    have ht : 0 ≤ t := div_nonneg (add_nonneg hz hp) hpos.le
    have hlt : t < duration A := (div_lt_iff₀' hpos).mpr (by linarith)
    obtain ⟨B,hB,hs,hw,hg⟩ := lower_finite hb he hH ha hA ht hlt
    have hm (B) (hB : Activation U f H α B) (j) :
        MeasurableSet (partialTimes U f H B j) :=
      (hB j).1.measurableSet.diff (active_open ho f hH (by norm_num : (0:ℝ)<1/2) j).measurableSet
    have hsub (j) : partialTimes U f H B j ⊆ partialTimes U f H A j :=
      fun _ hx => ⟨hw j hx.1,hx.2⟩
    have hle := duration_mono hb he hH ha (hm B hB) (hm A hA)
      (fun j => sdiff_subset.trans (hA.subset j)) hsub
    linarith only [(div_lt_iff₀' hpos).mp hg,mul_le_mul_of_nonneg_left hle hb',h B hB hs]
  linarith only [hz,hp,mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) (duration_nonneg A)]

/-- The remaining small-component input restricted to finitely many activations. -/
def FiniteMaskedSpeed (d : ℕ) : Prop :=
  ∃ ε q₀ : ℝ, 0 < ε ∧ 0 < q₀ ∧
    ∀ q r γ : ℝ, 0 < q → q ≤ q₀ → 12*ε^2*q ≤ penalty ε/2 →
    0 < r → r < q/4 → 0 < γ → γ < 1/8 →
    ∃ H₀ : ℝ, 10 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∃ α₀ A : ℝ, 0 < α₀ ∧ 0 < A ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → α < 1/10 →
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧
      ∀ F : Set (E d), IsOpen F → Bornology.IsBounded F → ∀ e : E d, ‖e‖ = 1 →
        ∀ f : Frame e, ∀ I, Activation F f H α I → finiteIntervals I →
        ∀ Z : Set (E d), BoxUnion Z → ∀ V, Negative F Z M V →
          (netGain ε q r γ - A * (2*α*H^(d-1))) * duration I -
            B * duration (partialTimes F f H I) - B * transverse F e 1 - D * vol Z ≤
              Real.pi * Gap F V

theorem masked_of_finite (h : FiniteMaskedSpeed d) : MaskedSpeed d := by
  obtain ⟨ε,q₀,hε,hq₀,h⟩ := h
  refine ⟨ε,q₀,hε,hq₀,?_⟩
  intro q r γ hq hle hb hr hr' hg hg'
  obtain ⟨H₀,hH₀,hH⟩ := h q r γ hq hle hb hr hr' hg hg'
  refine ⟨H₀,hH₀,?_⟩
  intro H hh
  obtain ⟨α₀,A,ha₀,hA,ha⟩ := hH H hh
  refine ⟨α₀,A,ha₀,hA,?_⟩
  intro α hα hα₀ hα'
  obtain ⟨B,hB,hM⟩ := ha α hα hα₀ hα'
  refine ⟨B,hB,?_⟩
  intro M hm
  obtain ⟨D,hD,hF⟩ := hM M hm
  refine ⟨D,hD,?_⟩
  intro F ho hf e he f I hi Z hz V hv
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  apply exhaust_activation ho hf he (by linarith) hα hi hB.le
  intro J hj hs
  have ht := hF F ho hf e he f J hj hs Z hz V hv
  rwa [sub_le_iff_le_add,sub_le_iff_le_add] at ht

theorem directional_of_finite (hd : 2 ≤ d) (hl : CoarseComparison d)
    (hs : FiniteMaskedSpeed d) : Potential d ∧ Directional d :=
  directional_of_speeds hd hl (masked_of_finite hs)

end DrumProof.Grid
