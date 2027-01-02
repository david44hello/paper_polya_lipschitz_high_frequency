-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GridFinite
public import DrumProof.Approximation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid
variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ}

/-- Open long-interval comparison at the end of Section B5, with H chosen before α. -/
def LongBound (d : ℕ) : Prop :=
  ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ a A B : ℝ, 0 < a ∧ 0 < A ∧ 0 < B ∧
      ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧ ∀ F : Set (E d), IsOpen F →
        Bornology.IsBounded F → ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e,
        ∀ Z : Set (E d), BoxUnion Z → ∀ V, Negative F Z M V →
          a * massLong F f H α - A * massShort F f H α - B * transverse F e 1 -
            D * vol Z ≤ Gap F V

/-- Short components counted by active duration, the specialization of Proposition B6.1
needed for Theorem B1.2. Its coefficient b absorbs division by the cube volume. -/
def ShortBound (d : ℕ) : Prop :=
  ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
      ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧ ∀ F : Set (E d), IsOpen F →
        Bornology.IsBounded F → ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e,
        ∀ Z : Set (E d), BoxUnion Z → ∀ V, Negative F Z M V →
          b * massShort F f H α - B * transverse F e 1 - D * vol Z ≤ Gap F V

theorem geometry_all (ho : IsOpen U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (f : Frame e) (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2)
    {B : ℝ} (hB : 0 < B) (hc : 4 * errorConst d H α ≤ B) :
    axial U e 1 ≤ 2 * massLong U f H α + 2 * massShort U f H α + B * transverse U e 1 := by
  have ht := transverse_nn hb.measure_lt_top.ne e
  by_cases hn : U.Nonempty
  · have h := grid_geometry ⟨ho,hn,hb.measure_lt_top.ne⟩ hb he hH ha ha'
      (regular_of_bounded ho hb he hH ha f)
    exact h.trans (by gcongr)
  have hzero : axial U e 1 ≤ 0 := by
    refine csSup_le ⟨_,0,by simp,rfl⟩ ?_
    rintro _ ⟨t,_,rfl⟩
    simp [not_nonempty_iff_eq_empty.mp hn,change,vol,shift]
  have h₁ : 0 ≤ massLong U f H α := by unfold massLong; positivity
  have h₂ : 0 ≤ massShort U f H α :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ => measureReal_nonneg)
  exact hzero.trans (by positivity)

theorem comparisons_of_rows (hd : 2 ≤ d) (hl : LongBound d) (hs : ShortBound d) :
    Comparisons d := by
  obtain ⟨P,hP⟩ := hl
  obtain ⟨Q,hQ⟩ := hs
  let H := max 10 (max P Q)
  have hH : 10 ≤ H := le_max_left _ _
  obtain ⟨x,hx,hx'⟩ := hP H ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨y,hy,hy'⟩ := hQ H ((le_max_right _ _).trans (le_max_right _ _))
  let α := min (1/20) (min x y)
  have ha : 0 < α := by unfold α; positivity
  have ha' : α < 1/10 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨a,A,R,ha₁,hA,hR,hlong⟩ := hx' α ha ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨b,S,hb,hS,hshort⟩ := hy' α ha ((min_le_right _ _).trans (min_le_right _ _))
  let B := max (4 * errorConst d H α) (max R S)
  have h₁ : R ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : S ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB := hR.trans_le h₁
  refine ⟨H,α,a,b,A,B,hH,ha,ha',ha₁,hb,hA,hB,?_⟩
  intro M hM
  obtain ⟨D,hD,h₃⟩ := hlong M hM
  obtain ⟨D',hD',h₄⟩ := hshort M hM
  refine ⟨max D D',hD.trans (le_max_left _ _),?_⟩
  intro F ho hf e he
  obtain ⟨f⟩ := Frame.exists_frame (by omega : 1 ≤ d) he
  have hH' : 0 < H := by linarith
  refine ⟨f,regular_of_bounded ho hf he hH' ha f,geometry_all ho hf he f hH' ha
    (by linarith) hB (le_max_left _ _),?_⟩
  intro Z hz V hv
  have ht := transverse_nn hf.measure_lt_top.ne e
  have hZ := vol_nonneg Z
  constructor
  · apply le_trans _ (h₃ F ho hf e he f Z hz V hv)
    gcongr
    exact le_max_left _ _
  · apply le_trans _ (h₄ F ho hf e he f Z hz V hv)
    gcongr
    exact le_max_right _ _

/-- The two grid estimates suffice for the smooth local potential estimate and the
directional inequality on arbitrary finite-volume open sets, including the empty set. -/
theorem directional_from_rows (hd : 2 ≤ d) (hl : LongBound d) (hs : ShortBound d) :
    Potential d ∧ Directional d := by
  have h := potential_of_comparisons (comparisons_of_rows hd hl hs)
  exact ⟨h,theorem_B1_1 hd h⟩

end Grid
end DrumProof
