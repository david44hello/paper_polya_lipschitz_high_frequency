-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallStrip
public import DrumProof.StripNeighborhood
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Barrier
open scoped ENNReal InnerProductSpace Topology

variable {n : ℕ} {s : Finset (Row n)} {H η C l : ℝ} {k : ℤ}

private theorem sum_mask {m N : ℕ} {D G : Set (E m)} {hD : MeasurableSet D}
    (hG : MeasurableSet G) (hf : volume G ≠ ⊤) (e : Fin N → sectionSpace hD)
    (hd : ∀ᵐ x, ∑ i, ((e i).val x)^2 ≤ C) :
    (∑ i, ‖mask hG (e i).val‖^2) ≤ vol G*C := by
  simp_rw [mask_sq,Real.norm_eq_abs,sq_abs]
  have h (i) : IntegrableOn (fun x => (e i).val x ^ 2) G := (Lp.memLp _).integrable_sq.integrableOn
  rw [← integral_finsetSum _ (fun i _ => h i)]
  refine (integral_mono_ae (integrable_finsetSum _ fun i _ => h i)
    (integrableOn_const hf) (ae_restrict_of_ae hd)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]
  rfl

abbrev Penalized (H η : ℝ) (s : Finset (Row n)) :=
  WallSpectrum (copied_open H η s).measurableSet (leftWalls H s)

abbrev Ordinary (H η : ℝ) (s : Finset (Row n)) :=
  WallSpectrum (copied_open H η s).measurableSet 0

/-- Loss in the first Riesz mean at the original ends. The only
spectral estimate supplied is the uniform bound on the modal density. -/
theorem completed_loss (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {s : Finset (Row n)} {H η C : ℝ} {k : ℤ},
      10 ≤ H → 0 < η → η < 1 → separatedRows s → (∀ p ∈ s, p.1 0 = k) → 0 < C →
      ∀ (w : Penalized H η s), (∀ᵐ x, ∑ i, ((w.e i).val x)^2 ≤ C) →
      first w.modes.v ≤ firstBulk (n+1) * vol (copied H η s) -
        stripGain n (B*C) * boxCost H s := by
  obtain ⟨R,hR,hstrip⟩ := strip_mode_estimate n
  obtain ⟨L,hL,hreg⟩ := rowStrip_neighborhood n
  let B := R*L
  have hB : 0 < B := mul_pos hR hL
  refine ⟨B,hB,?_⟩
  intro s H η C k hH hη hη' hs hk hC w hd
  let _ := leftWalls_finite H s
  have hf := (copy_volumes hH hη hη' hs).1
  obtain ⟨T⟩ := wall_trace w hf
  let l := stripSize n (B*C)
  have hl : 0 < l := stripSize_pos n (mul_pos hB hC)
  have hl' : l ≤ 1/4 := (min_le_left _ _).trans (by norm_num)
  have hl₁ : l ≤ 1 := by linarith
  have hh : 0 < H := by linarith
  have hc : 2*(B*C)*l ≤ vol (unitCore (n+1))/4 := by
    have h : l ≤ vol (unitCore (n+1))/(8*(B*C)) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp h]
  refine first_deficit (copied_open H η s).measurableSet hf
    (rowStrip_measurable H l s) (rowStrip_subset_copied hη hη' hH hs hl₁)
    w.e w.modes.ortho w.modes.v (fun i => ‖T.map (w.modes.z i)‖^2)
    (fun i => (w.modes.lt i).le) (fun _ => sq_nonneg _)
    (fun i => (wall_mode_energy w hf T i).1) (fun i => (wall_mode_energy w hf T i).2)
    (by unfold boxCost; positivity) hl hl' (rowStrip_vol hh hs hk hl hl₁) hc ?_
  obtain ⟨hu,hg⟩ := hreg hH hl hl₁ s
  let G := thickening (1:ℝ) (rowStrip H l s)
  have hm : MeasurableSet G := isOpen_thickening.measurableSet
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    hstrip hf hh hs hk hl hl₁ hu w T i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  have h := (sum_mask hm hu.thickening.measure_lt_top.ne w.e hd).trans
    (mul_le_mul_of_nonneg_right hg hC.le)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hR.le)
    (show 0 ≤ 2*l^2 by positivity)).trans_eq ?_
  unfold B
  ring

end DrumProof.Grid.Frequency
