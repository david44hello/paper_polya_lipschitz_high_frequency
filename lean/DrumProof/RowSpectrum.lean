-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CopyRegion
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module
variable {n : ℕ} {H η t : ℝ} {k : ℤ} {s : Finset (Row n)}

def rowsSize (H : ℝ) (s : Finset (Row n)) := boxCost H s + faceCost H s

def rowsExtra (H η : ℝ) (s : Finset (Row n)) := vol (copied H η s \ joined H s)

def rowsTrace (H η a C : ℝ) (s : Finset (Row n)) :=
  π*weyl (n+2)*vol (copied H η s) - a*boxCost H s + C*(faceCost H s + rowsExtra H η s)

/-- Spectral part of B3. The section, the surface measure and the
two comparison regions are fixed, independently of the spectrum. -/
def RowSpectrum (n : ℕ) : Prop :=
  ∃ a C t₀ H₀ : ℝ, 0 < a ∧ 0 < C ∧ 0 < t₀ ∧ 10 ≤ H₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → t ≤ 1/250 →
    ∀ η : ℝ, 0 < η → η < 1 → ∀ H : ℝ, H₀ ≤ H →
    ∀ (k : ℤ) (s : Finset (Row n)), (∀ p ∈ s, p.1 0 = k) → separatedRows s →
    Nonempty (WallData (copied_open H η s).measurableSet
      (joined_open (H := H) (s := s)).measurableSet (leftWalls H s)
      (rowsTrace H η a C s) (C*rowsSize H s) (C*rowsExtra H η s) t)

theorem WallData.increase {m : ℕ} {D K : Set (E m)} {hD : MeasurableSet D}
    {hK : MeasurableSet K} {σ : Measure (E m)} {u p p' c : ℝ}
    (w : WallData hD hK σ u p c t) (hp : p ≤ p') :
    Nonempty (WallData hD hK σ u p' c t) := by
  refine ⟨{ w with approx := ?_ }⟩
  intro s hs hst
  obtain ⟨B,hB,hf,hr,he⟩ := w.approx s hs hst
  exact ⟨B,hB,hf,hr.trans (mul_le_mul_of_nonneg_right hp
    (zero_le_one.trans (logCost_ge_one _ _))),he⟩

theorem spectrum_to_rows (h : RowSpectrum n) : RowComparison n := by
  obtain ⟨a,C,t₀,H₀,ha,hC,ht₀,hH₀,h⟩ := h
  let W := π * weyl (n+2)
  have hw : 0 < W := mul_pos pi_pos (weyl_pos _)
  let L := C + copyTubeCost n + (W+C)*copyExcessCost n
  have hb := copyTubeCost_pos n
  have hx := copyExcessCost_nonneg n
  have hl : 0 < L := by unfold L; positivity
  have hc : C ≤ L := by unfold L; linarith only [hb,mul_nonneg (add_pos hw hC).le hx]
  have hh : copyTubeCost n ≤ L := by unfold L; linarith only [hC,mul_nonneg (add_pos hw hC).le hx]
  refine ⟨a,L,t₀,H₀,ha,hl,ht₀,hH₀,?_⟩
  intro t ht ht' ht'' η hη hη' H hH k s hk hs
  have h₀ := hH₀.trans hH
  have h₁ : 0 < H := by linarith
  have hp : 0 ≤ boxCost H s := by unfold boxCost; positivity
  have hy : 0 ≤ faceCost H s := Finset.sum_nonneg fun _ _ => vol_nonneg _
  have hsize : 0 ≤ rowsSize H s := add_nonneg hp hy
  obtain ⟨hd,he,hv⟩ := copy_volumes h₀ hη hη' hs
  obtain ⟨hK,hD,hpK,hpD⟩ := copy_tubes h₀ hη hη' hs
  have hb := mul_le_mul_of_nonneg_right hh hsize
  obtain ⟨r⟩ := h t ht ht' ht'' η hη hη' H hH k s hk hs
  obtain ⟨r'⟩ := r.increase (mul_le_mul_of_nonneg_right hc hsize)
  let _ := leftWalls_finite H s
  let w : WallSection (n+1) t η :=
    ⟨joined H s,copied H η s,leftWalls H s,
      firstAxis n,firstAxis_norm n,left_outer h₁ hs hk,joined_open,joined_bounded hs h₁,
      (copied_open H η s).measurableSet,hd,copied_margin hη hη' h₀ hs,hK,hD,
      _,_,_,hpK.trans hb,hpD.trans hb,r'⟩
  refine ⟨w,joined_ae_baseRegion hs h₁,leftWalls_real_joined h₁ hs hk,le_rfl,le_rfl,?_,?_⟩
  · change C * rowsExtra H η s ≤ _
    have ht' : C*copyExcessCost n ≤ L := by
      unfold L
      linarith only [hC,copyTubeCost_pos n,mul_nonneg hw.le hx]
    exact (mul_le_mul_of_nonneg_left he hC.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht' (by positivity))
  change rowsTrace H η a C s ≤ _
  unfold rowsTrace rowsExtra
  rw [hv]
  change W * _ - _ + _ ≤ W * _ - _ + L * _
  unfold L
  linarith only [mul_le_mul_of_nonneg_left he (add_pos hw hC).le,
    mul_nonneg (copyTubeCost_pos n).le (add_nonneg (mul_nonneg hη.le hp) hy),
    mul_nonneg hC.le (mul_nonneg hη.le hp)]

theorem directional_of_spectrum (h : RowSpectrum n) :
    Potential (n+2) ∧ Directional (n+2) :=
  directional_of_rows (spectrum_to_rows h)

end DrumProof.Grid.Frequency
