-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCore
public import DrumProof.RoughSpeed
public import DrumProof.RoughMix
public import DrumProof.RoughMajority
public import DrumProof.RoughHalf
public import DrumProof.RoughCover
public import DrumProof.RoughClean
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Metric
open scoped ENNReal symmDiff

set_option autoImplicit false

/-- A nearby regular point gives both a plane and a mass bound independent
of the averaging radius. -/
private theorem near_regular {m : ℕ} {F : Set (E m)} {μ : Measure (E m)} [IsFiniteMeasure μ]
    {s H C : ℝ} (hs : 0 < s) (hs' : s ≤ 1/4) (hH : 0 < H) (hc : 0 < C)
    (hμ : SliceBounds F μ C) {x z : E m} (hz : z ∈ ball x s)
    (hr : regular F (4*H+4) (vol (ball (0 : E m) s)/2) z) :
    vol (ball (0 : E m) (1/4))/2/C ≤ μ.real (ball x 2) ∧
      Flat.Plane (majority F s) (2*H) (2*s) x := by
  have hd : dist z x < 1/4 := (mem_ball.mp hz).trans_le hs'
  have ha : vol (ball (0 : E m) s)/2 ≤ vol (ball (0 : E m) (1/4))/2 :=
    div_le_div_of_nonneg_right (measureReal_mono (ball_subset_ball hs') measure_ball_lt_top.ne)
      two_pos.le
  refine ⟨?_,plane_of_regular hs (by linarith only [hs']) hr (by linarith only [hd,hH])⟩
  have hb : ball z 1 ⊆ ball x 2 := ball_subset_ball' (by linarith only [hd])
  refine le_trans ?_ (measureReal_mono hb)
  rw [div_le_iff₀' hc]
  simpa only [mul_one] using
    (mix_of_regular (by linarith only [hH]) ha hr).trans (hμ.mixed z 1 zero_lt_one)

private theorem sample_frontier {m : ℕ} (hm : 1 ≤ m) {K U D : Set (E m)} (hk : IsOpen K)
    {H ρ : ℝ} (hH : 1 ≤ H) (hρ : 0 < ρ)
    (h : ∀ x ∈ frontier K, ball x H ⊆ D ∨ ball x 1 ⊆ U ∧ Flat.Plane K (2*H) ρ x) :
    Good K D H ρ ∧ tube K 1 ⊆ U ∪ D := by
  refine ⟨clean hm hk (zero_lt_one.trans_le hH) hρ (fun x hx => (h x hx).imp_right And.right),?_⟩
  intro y hy
  unfold tube at hy
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp hy
  rcases h x hx with hd | ⟨hu,_⟩
  · exact Or.inr (hd (ball_subset_ball hH hyx))
  exact Or.inl (hu hyx)

/-- Sample a slice by ball majority. The unit tube near regular points costs
a fixed multiple of the total mass. The remaining frontier is covered at
the full window scale using only the mass of the exceptional set. -/
theorem sample (m : ℕ) [NeZero m] {C : ℝ} (hc : 0 < C) :
    ∃ P : ℝ, 0 < P ∧ ∀ {w H ρ δ : ℝ}, 32 ≤ w → 0 < H → 0 < ρ → 0 < δ →
      ∃ R a B : ℝ, 0 < R ∧ 0 < a ∧ 0 < B ∧
      ∀ {F : Set (E m)}, IsOpen F → volume F ≠ ⊤ →
      ∀ (μ : Measure (E m)) [IsFiniteMeasure μ], SliceBounds F μ C →
      ∀ X : Set (E m), (∀ x, x ∉ X → regular F R a x) →
        Sample F w H ρ (P*μ.real univ+B*μ.real X) (δ*μ.real univ+B*μ.real X) := by
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hp := pack_pos m
  have half_ball {r : ℝ} (hr : 0 < r) : 0 < vol (ball (0 : E m) r)/2 :=
    half_pos (Drum.vol_pos ⟨isOpen_ball,nonempty_ball.mpr hr,measure_ball_lt_top.ne⟩)
  let b := vol (ball (0 : E m) (1/4))/2/C
  have hb : 0 < b := div_pos (half_ball (by norm_num)) hc
  refine ⟨packVolume m * (2*(2*2+1))^m / b,by positivity,?_⟩
  intro w H ρ δ hw hH hρ hδ
  let h := max H (8*w)
  have hh : 0 < h := hH.trans_le (le_max_left _ _)
  have hh' : 1 ≤ h := le_trans (by linarith only [hw] : 1 ≤ 8*w) (le_max_right _ _)
  let s := min (1/4) (min δ ρ/2)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/4 := min_le_left _ _
  have hsmall : 2*s ≤ min δ ρ := (le_div_iff₀' two_pos).mp (min_le_right _ _)
  let a := vol (ball (0 : E m) s)/2
  have ha : 0 < a := half_ball hs
  let c := a/(C*s)
  have hpos : 0 < c := div_pos ha (mul_pos hc hs)
  refine ⟨4*h+4,a,packVolume m * (2*(2*s+h))^m / c,by positivity,ha,by positivity,?_⟩
  intro F ho hf μ _ hμ X hreg
  let K := majority F s
  have hk : IsOpen K := majority_open ho hf hs
  obtain ⟨hfk,hcost⟩ := majority_cost ho hf hs hk.measurableSet measureReal_nonneg hμ.shift
  let A := {x ∈ frontier K | ¬ ball x s ⊆ X}
  have hnear : ∀ x ∈ A, b ≤ μ.real (ball x 2) ∧ Flat.Plane K (2*h) (2*s) x := by
    intro x hx
    obtain ⟨z,hz,hzX⟩ := Set.not_subset.mp hx.2
    exact near_regular hs hs' hh hc hμ hz (hreg z hzX)
  obtain ⟨U,_,hfu,hu,hU⟩ := cover (A := A) (μ := μ) hm hb two_pos zero_lt_one
    (fun x hx => (hnear x hx).1)
  let T := {x ∈ frontier K | ball x s ⊆ X}
  have hmass : ∀ x ∈ T, c ≤ (μ.restrict X).real (ball x s) := by
    intro x hx
    rw [measureReal_restrict_apply measurableSet_ball,inter_eq_self_of_subset_left hx.2]
    exact (div_le_iff₀' (mul_pos hc hs)).mpr ((mixed ho hf hs hx.1).trans (hμ.mixed x s hs))
  obtain ⟨D,hd,hfd,hv,hD⟩ := cover hm hpos hs hh hmass
  rw [measureReal_restrict_apply_univ] at hv
  have hfront : ∀ x ∈ frontier K, ball x h ⊆ D ∨ ball x 1 ⊆ U ∧ Flat.Plane K (2*h) (2*s) x := by
    intro x hx
    by_cases hxX : ball x s ⊆ X
    · exact Or.inl (hD x ⟨hx,hxX⟩)
    exact Or.inr ⟨hU x ⟨hx,hxX⟩,(hnear x ⟨hx,hxX⟩).2⟩
  obtain ⟨hgood,ht⟩ := sample_frontier hm hk hh' (mul_pos two_pos hs) hfront
  have hfin := measure_union_ne_top hfu hfd
  refine ⟨hf,K,D,hk,hfk,measure_ne_top_of_subset ht hfin,hd,hfd,?_,?_,?_⟩
  · exact hgood.mono le_rfl (le_min (hsmall.trans (min_le_right _ _)) (by linarith only [hs']))
  · exact (measureReal_mono ht hfin).trans ((measureReal_union_le _ _).trans (add_le_add hu hv))
  exact add_le_add (hcost.trans (mul_le_mul_of_nonneg_right
    (hsmall.trans (min_le_left _ _)) measureReal_nonneg)) hv

end DrumProof.Grid.Frequency.Rough
