-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeightedComparison
public import DrumProof.CopyMotion
public import DrumProof.CompletedLoss
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Barrier
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

/-- The two remaining estimates concern only the penalized modes.
The singular count is for the difference from the compressed free
Fourier multiplier. Constants are uniform over the copying margin. -/
def WallEstimates (n : ℕ) : Prop :=
  ∃ C t₀ H₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ 10 ≤ H₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → t ≤ 1/250 →
    ∀ η : ℝ, 0 < η → η < 1 → ∀ H : ℝ, H₀ ≤ H →
    ∀ (k : ℤ) (s : Finset (Row n)), (∀ p ∈ s, p.1 0 = k) → separatedRows s →
    ∀ w : Penalized H η s, (∀ᵐ x, ∑ i, ((w.e i).val x)^2 ≤ C) ∧
      SpectralTail (copied H η s) (copied_open H η s).measurableSet
        (eigRoot w.e w.modes.v) (n+1+3) (C*rowsSize H s) t

/-- A lower-dimensional count bound with a transverse error suffices
to transfer the first-mean saving at the original ends. -/
theorem weighted_saving (ha : AxisCountError (n+1)) {C : ℝ} (hC : 0 < C) :
    ∃ a L : ℝ, 0 < a ∧ 0 < L ∧ ∀ {s : Finset (Row n)} {H η : ℝ} {k : ℤ},
      10 ≤ H → 0 < η → η < 1 → separatedRows s → (∀ p ∈ s, p.1 0 = k) →
      ∀ (w : Penalized H η s), (∀ᵐ x, ∑ i, ((w.e i).val x)^2 ≤ C) →
      half w.modes.v ≤ rowsTrace H η a L s := by
  obtain ⟨A,hA,hw⟩ := weighted_wall (by omega : 1 ≤ n+1) ha
  obtain ⟨B,hB,hf⟩ := completed_loss n
  refine ⟨stripGain n (B*C)/2,A*lateralCost n,half_pos (stripGain_pos _ (mul_pos hB hC)),
    mul_pos hA (lateralCost_pos n),?_⟩
  intro s H η k hH hη hη' hs hk w hd
  let _ := leftWalls_finite H s
  have h := hw (copied_open H η s) (copy_volumes hH hη hη' hs).1
    (firstAxis n) (firstAxis_norm n) w
  have h₁ := hf hH hη hη' hs hk hC w hd
  have h₂ := mul_le_mul_of_nonneg_left (copy_motion hH hη hη' hs) hA.le
  unfold rowsTrace
  linarith only [h,h₁,h₂]

theorem rows_of_weighted (ha : AxisCountError (n+1)) (h : WallEstimates n) :
    RowSpectrum n := by
  obtain ⟨C,t₀,H₀,hC,ht₀,hH₀,hw⟩ := h
  obtain ⟨a,L,ha',hL,hb⟩ := weighted_saving ha hC
  let R := L + 2*C
  have hr : 0 < R := add_pos hL (by positivity)
  refine ⟨a,R,t₀,H₀,ha',hr,ht₀,hH₀,?_⟩
  intro t ht ht' ht'' η hη hη' H hH k s hk hs
  have hh := hH₀.trans hH
  have hf := (copy_volumes hh hη hη' hs).1
  have h₀ : 0 < H := by linarith
  have hx : 0 ≤ boxCost H s := by unfold boxCost; positivity
  have hy : 0 ≤ faceCost H s := Finset.sum_nonneg fun _ _ => vol_nonneg _
  have hz : 0 ≤ rowsExtra H η s := vol_nonneg _
  have hp : 0 ≤ rowsSize H s := add_nonneg hx hy
  let _ := leftWalls_finite H s
  obtain ⟨w⟩ := wall_spectrum (copied_open H η s).measurableSet hf (leftWalls H s)
  obtain ⟨hd,hq⟩ := hw t ht ht' ht'' η hη hη' H hH k s hk hs w
  let p : RowModes H η s C t :=
    ⟨w.modes.N,w.modes.v,w.e,w.modes.pos,fun i => (w.modes.lt i).le,
      w.modes.ortho,wall_spectrum_bound w,ae_restrict_of_ae hd,hq⟩
  obtain ⟨v⟩ := low_wall _ _ hf (mul_nonneg hC.le hp) p (hb hh hη hη' hs hk w hd)
  apply v.weaken
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show L ≤ R from le_add_of_nonneg_right (by positivity)) (add_nonneg hy hz))
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) hp
  change C * rowsExtra H η s ≤ R * rowsExtra H η s
  exact mul_le_mul_of_nonneg_right (by unfold R; linarith) hz

/-- The common base is the ordinary one-dimensional counting bound.
At each step we only use a count estimate in the preceding dimension. -/
theorem directional_induction (hi : Slice.LineBound)
    (h : ∀ j, j ≤ n → WallEstimates j) : Potential (n+2) ∧ Directional (n+2) := by
  induction n with
  | zero =>
    exact directional_of_spectrum (rows_of_weighted (count_error_one hi) (h 0 le_rfl))
  | succ n ih =>
    have hp := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    exact directional_of_spectrum (rows_of_weighted
      (count_error_of_directional (by omega) hp.2) (h (n+1) le_rfl))

end DrumProof.Grid.Frequency
