-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.L2Shift
public import DrumProof.SliceVolume
public import DrumProof.FiniteActivation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

variable {m : ℕ}
abbrev Wave (m : ℕ) := Lp ℝ 2 (volume : Measure (E m))

def Supported (u : Wave m) (S : Set (E m)) := ∀ᵐ x, x ∉ S → u x = 0

theorem disjoint_inner {u v : Wave m} {S T : Set (E m)}
    (hu : Supported u S) (hv : Supported v T) (h : Disjoint S T) : ⟪u,v⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu,hv] with x hx hy
  by_cases hs : x ∈ S
  · simp [hy (fun ht => disjoint_left.mp h hs ht)]
  simp [hx hs]

variable {D : Set (E m)}

def deleted (h : MeasurableSet D) (u : Wave m) : Wave m :=
  ((Lp.memLp u).indicator h.nullMeasurableSet).toLp (D.indicator u)

theorem deleted_ae (h : MeasurableSet D) (u : Wave m) :
    ⇑(deleted h u) =ᵐ[volume] D.indicator u :=
  MemLp.coeFn_toLp _

theorem deleted_loss (h : MeasurableSet D) (hf : volume D ≠ ⊤)
    (u : Wave m) {C : ℝ} (hc : ∀ᵐ x, |u x| ≤ C) :
    ‖deleted h u‖^2 ≤ volume.real D * C^2 := by
  rw [← Translation.integral_norm_sq]
  have ht : (fun x => (deleted h u x)^2) =ᵐ[volume] D.indicator (fun x => (u x)^2) := by
    filter_upwards [deleted_ae h u] with x hx
    rw [hx]
    by_cases hh : x ∈ D <;> simp [hh]
  rw [integral_congr_ae ht,integral_indicator h]
  have he : ∀ᵐ x, (u x)^2 ≤ C^2 := hc.mono fun x hx => by
    simpa using pow_le_pow_left₀ (abs_nonneg (u x)) hx 2
  exact (setIntegral_mono_ae (Lp.memLp u).integrable_sq.integrableOn
    (integrableOn_const hf) he).trans_eq (by rw [setIntegral_const,smul_eq_mul])

def kept (h : MeasurableSet D) (u : Wave m) := u - deleted h u

def masked (h : MeasurableSet D) (u : Wave m) := ‖kept h u‖⁻¹ • kept h u

theorem masked_support {S : Set (E m)} (h : MeasurableSet D) {u : Wave m}
    (hu : Supported u S) : Supported (masked h u) (S \ D) := by
  unfold Supported masked kept
  filter_upwards [hu,deleted_ae h u,Lp.coeFn_sub u (deleted h u),
    Lp.coeFn_smul ‖u - deleted h u‖⁻¹ (u - deleted h u)] with x hx hd hs hr
  intro hn
  rw [hr,Pi.smul_apply,hs,Pi.sub_apply,hd]
  by_cases hD : x ∈ D
  · simp [hD]
  simp [hD,hx (fun hS => hn ⟨hS,hD⟩)]

/-- Normalization is harmless for small deletions. -/
theorem masked_control (h : MeasurableSet D) (u : Wave m) (hu : ‖u‖ = 1)
    (hd : ‖deleted h u‖ ≤ 1/2) :
    ‖masked h u‖ = 1 ∧ ‖kept h u‖⁻¹ ≤ 2 ∧ ‖masked h u - u‖ ≤ 2*‖deleted h u‖ := by
  have he : kept h u - u = -deleted h u := by unfold kept; abel
  have h₀ := abs_norm_sub_norm_le (kept h u) u
  rw [he,norm_neg,hu] at h₀
  have hk : 1/2 ≤ ‖kept h u‖ := by linarith [(abs_le.mp h₀).1]
  have hp : 0 < ‖kept h u‖ := by linarith
  have hnorm : ‖masked h u‖ = 1 := by
    rw [masked,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  refine ⟨hnorm,(inv_le_iff_one_le_mul₀ hp).mpr (by linarith),?_⟩
  have h₁ : ‖masked h u - kept h u‖ = |‖kept h u‖-1| := by
    rw [masked,show ‖kept h u‖⁻¹ • kept h u - kept h u =
      (‖kept h u‖⁻¹-1) • kept h u by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    calc
      _ = |(‖kept h u‖⁻¹-1)*‖kept h u‖| := by rw [abs_mul,abs_of_pos hp]
      _ = _ := by rw [sub_mul,inv_mul_cancel₀ hp.ne',one_mul,abs_sub_comm]
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (masked h u) (kept h u) u
  rw [h₁,he,norm_neg] at h₂
  linarith

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {H α a b : ℝ} {j : Index d}

def ends (F : Set (E d)) {e : E d} (f : Frame e) (H : ℝ) (j : Index d) (a b : ℝ) :=
  (cube H j ∩ sectionAt F f a) ∪ (cube H j ∩ sectionAt F f b)

theorem ends_measurable (ho : IsOpen F) (f : Frame e) (H : ℝ) (j : Index d) (a b : ℝ) :
    MeasurableSet (ends F f H j a b) :=
  ((occupied_open ho f H j a).union (occupied_open ho f H j b)).measurableSet

theorem ends_volume (ha : occupied F f H j a ≤ α*H^(d-1))
    (hb : occupied F f H j b ≤ α*H^(d-1)) :
    volume.real (ends F f H j a b) ≤ 2*α*H^(d-1) := by
  apply (measureReal_union_le _ _).trans
  change occupied F f H j a + occupied F f H j b ≤ _
  linarith

theorem ends_loss (ho : IsOpen F) (ha : occupied F f H j a ≤ α*H^(d-1))
    (hb : occupied F f H j b ≤ α*H^(d-1)) (u : Wave (d-1))
    {C : ℝ} (hc : ∀ᵐ x, |u x| ≤ C) :
    ‖deleted (ends_measurable ho f H j a b) u‖^2 ≤ 2*α*H^(d-1)*C^2 := by
  have hsub : ends F f H j a b ⊆ cube H j := union_subset inter_subset_left inter_subset_left
  exact (deleted_loss _ (measure_ne_top_of_subset hsub (cube_finite H j)) u hc).trans
    (mul_le_mul_of_nonneg_right (ends_volume ha hb) (sq_nonneg _))

/-- Even a dense occupied part at the two endpoints is removed. It suffices that
the trial trace vanishes almost everywhere outside its actual section. -/
theorem endpoints_zero (ho : IsOpen F) {u v : Wave (d-1)} (hu : Supported u (cube H j))
    {t : ℝ} (ht : t = a ∨ t = b) (hv : Supported v (sectionAt F f t)) :
    ⟪masked (ends_measurable ho f H j a b) u,v⟫_ℝ = 0 := by
  apply disjoint_inner (masked_support _ hu) hv
  refine disjoint_left.mpr fun x hx hy => hx.2 ?_
  rcases ht with rfl | rfl
  · exact Or.inl ⟨hx.1,hy⟩
  exact Or.inr ⟨hx.1,hy⟩

theorem list_orthonormal {ι : Type} (ho : IsOpen F) (hh : 0 < H)
    (c : ι → Index d) (hi : Function.Injective c) (l r : ι → ℝ)
    (u : ι → Wave (d-1)) (hu : ∀ i, Supported (u i) (cube H (c i)))
    (hn : ∀ i, ‖u i‖ = 1) {C : ℝ} (hc : ∀ i, ∀ᵐ x, |u i x| ≤ C)
    (hl : ∀ i, occupied F f H (c i) (l i) ≤ α*H^(d-1))
    (hr : ∀ i, occupied F f H (c i) (r i) ≤ α*H^(d-1))
    (hsmall : 2*α*H^(d-1)*C^2 ≤ 1/4) :
    Orthonormal ℝ (fun i => masked (ends_measurable ho f H (c i) (l i) (r i)) (u i)) := by
  constructor
  · intro i
    have h := (ends_loss ho (hl i) (hr i) (u i) (hc i)).trans hsmall
    exact (masked_control _ (u i) (hn i) (by nlinarith)).1
  intro i k hik
  apply disjoint_inner (masked_support _ (hu i)) (masked_support _ (hu k))
  exact (cube_disjoint hh (hi.ne hik)).mono sdiff_subset sdiff_subset

end DrumProof.Grid.Mask
