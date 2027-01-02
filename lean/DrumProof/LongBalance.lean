-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LongGeometry
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

namespace Grid
variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}

def discrepancy (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) :=
  volume.real ((f.point ⁻¹' U) ∆ longPart U f H α)

def jumps (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) : ℝ :=
  let K := longPart U f H α
  ∑ i : Fin (d-1), volume.real (K ∆ across (H • EuclideanSpace.single i 1) K)

def ends (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ)
    (hr : (longRows U f H α).Finite) : ℝ :=
  ∑ p ∈ hr.toFinset, occupied U f H p.1 (sInf p.2)

def jumpConstant (d : ℕ) (H α : ℝ) :=
  errorConst d H α + ((d-1:ℕ):ℝ) * (2*errorConst d H α + steps d (H+1))

theorem discrepancy_jumps (hU : Drum U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (f : Frame e) (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2) :
    discrepancy U f H α + jumps U f H α ≤
      (1 + 2*((d-1:ℕ):ℝ))*massShort U f H α + jumpConstant d H α * transverse U e 1 := by
  have h (i : Fin (d-1)) := long_jump hU hb he f hH ha ha' (H • EuclideanSpace.single i 1)
    (by simp [norm_smul,abs_of_pos hH])
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have ht := long_error hU hb he f hH ha ha'
  unfold discrepancy jumps jumpConstant
  linarith only [hs,ht]

theorem jumpConstant_nonneg (d : ℕ) (hH : 0 < H) (ha : 0 < α) :
    0 ≤ jumpConstant d H α := by
  have h := vol_nonneg (shifts (d-1) H)
  unfold jumpConstant errorConst
  positivity

/-- Section B5 before absorbing the four small losses into the trace saving.
A is independent of the grid size. B is independent of the expansion margin.
Only D may depend on the strength of the potential. This is an open spectral input. -/
def CoarseComparison (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → η < 1 →
  ∃ A H₀ : ℝ, 0 < A ∧ 10 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
  ∀ α : ℝ, 0 < α → α < 1/10 → ∀ M : ℝ, 0 < M →
  ∃ D : ℝ, 0 ≤ D ∧ ∀ F : Set (E d), Drum F → Bornology.IsBounded F →
    ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e, ∀ hr : (longRows F f H α).Finite,
    ∀ Z : Set (E d), BoxUnion Z → ∀ V, Negative F Z M V →
    (c-C*ε-B*η-B/H)*massLong F f H α -
      A * (discrepancy F f H α + jumps F f H α + ends F f H α hr) -
      D * vol Z ≤ Gap F V

theorem negative_empty {M : ℝ} {Z : Set (E d)} {V : Submodule ℝ (E d → ℝ)}
    (hv : Negative ∅ Z M V) : V = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  have h := (hv.2.1 hu).2.2
  have he : u = 0 := by
    funext x
    by_contra hn
    exact h (subset_tsupport u hn)
  simp [he]

theorem massLong_empty (f : Frame e) (hH : 0 < H) (ha : 0 < α) :
    massLong ∅ f H α = 0 := by
  have hempty : longRows ∅ f H α = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨j,I⟩ ⟨x,hx,_⟩
    obtain ⟨_,_,hh⟩ := active_witness hH ha hx
    exact hh
  simp [massLong,hempty]

theorem choose_small {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ b*r ≤ a/8 := by
  refine ⟨min (1/2) (a/8/b),by positivity,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  exact (le_div_iff₀' hb).mp (min_le_right _ _)

theorem long_of_coarse (h : CoarseComparison d) : LongBound d := by
  obtain ⟨c,C,hc,hC,hε⟩ := h
  obtain ⟨ε,he,he',hec⟩ := choose_small hc hC
  obtain ⟨B,hB,hη⟩ := hε ε he he'
  obtain ⟨η,hη₁,hη₂,hη₃⟩ := choose_small hc hB
  obtain ⟨A,H₀,hA,hH₀,hα⟩ := hη η hη₁ hη₂
  refine ⟨max H₀ (8*B/c),?_⟩
  intro H hh
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  have hH : 0 < H := by linarith
  have h₃ : B/H ≤ c/8 := by
    rw [div_le_iff₀ hH]
    linarith [(div_le_iff₀ hc).mp h₂]
  refine ⟨min (1/20) (c/8/A),by positivity,?_⟩
  intro α ha hsmall
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp hsmall
  have hα' : A*α ≤ c/8 := (le_div_iff₀' hA).mp h₅
  have hj := jumpConstant_nonneg d hH ha
  refine ⟨c/2,A*(1+2*((d-1:ℕ):ℝ)),A*jumpConstant d H α+1,
    by positivity,by positivity,by positivity,?_⟩
  intro M hM
  obtain ⟨D,hD,hcomp⟩ := hα H h₁ α ha (by linarith) M hM
  refine ⟨D,hD,?_⟩
  intro F ho hf e he f Z hz V hv
  have ht := transverse_nn hf.measure_lt_top.ne e
  have hY : 0 ≤ massShort F f H α := mul_nonneg (by positivity)
    (tsum_nonneg fun _ => measureReal_nonneg)
  by_cases hn : F.Nonempty
  · have hF : Drum F := ⟨ho,hn,hf.measure_lt_top.ne⟩
    have hx : 0 ≤ massLong F f H α := by unfold massLong; positivity
    have hd := discrepancy_jumps hF hf he f hH ha (show α ≤ 1/2 by linarith)
    have hr := (regular_of_bounded ho hf he hH ha f).1
    have hb : ends F f H α hr ≤ α * massLong F f H α := left_end_cost hF hf he f hH ha
    have hsum := hcomp F hF hf e he f hr Z hz V hv
    have hkeep : c/2 ≤ c-C*ε-B*η-B/H-A*α := by linarith
    linarith only [hsum,mul_le_mul_of_nonneg_right hkeep hx,
      mul_le_mul_of_nonneg_left (add_le_add hd hb) hA.le,ht]
  · rw [not_nonempty_iff_eq_empty.mp hn] at hv hY ht ⊢
    rw [negative_empty hv,massLong_empty f hH ha,Gap]
    have hZ := vol_nonneg Z
    rw [show vol (∅ : Set (E d)) = 0 by simp [vol]]
    simp only [mul_zero,finrank_bot,Nat.cast_zero,sub_zero]
    apply sub_nonpos.mpr
    exact (sub_nonpos.mpr (le_trans (sub_nonpos.mpr (by positivity)) (by positivity))).trans
      (by positivity)

end Grid
end DrumProof
