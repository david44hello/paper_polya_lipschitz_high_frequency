-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PhysicalMesh
public import DrumProof.SampleRate
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Module MeasureTheory Set Real

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {H α ε q r γ A B cost : ℝ} {p : ℝ → ℝ} {V : Submodule ℝ (E d → ℝ)}

/-- Choose admissible samples on the fixed partition and integrate the resulting
dimension bound. Outside the partition the activation term vanishes. -/
theorem count (w : Partition F f I H α p V)
    (hF : Drum F) (hb : Bornology.IsBounded F) (he : ‖e‖ = 1) (hH : 0 < H)
    (hα : 0 < α) (hI : Activation F f H α I) (ha : 0 ≤ A)
    (hp : ∀ t, 0 ≤ p t) (hint : Integrable p)
    (hbound : (∫ t, p t) ≤ B * transverse F e 1)
    (hok : ∀ᵐ t, HeightControl F f H t (p t))
    (h : ∀ x : ℕ → ℝ, w.Admissible x →
      π * finrank ℝ V ≤ cost + ∑ i : Fin w.n, w.width i *
        (π*weyl d*vol (sectionAt F f (x i)) - gain ε q r γ A (2*α*H^(d-1)) * activeCount I (x i) +
          activeCount (partialTimes F f H I) (x i) + 13*A*p (x i))) :
    π * finrank ℝ V ≤ cost + π*weyl d*vol F -
      (netGain ε q r γ - 11*A*(2*α*H^(d-1))) * duration I +
      duration (partialTimes F f H I) + 13*A*B*transverse F e 1 := by
  obtain ⟨hi,heq⟩ := majorant_integral hF hb he hH hα hI (gain ε q r γ A (2*α*H^(d-1)))
    1 (hint.const_mul (13*A))
  have hout (t : ℝ) (ht : t ∉ Ioc (w.a 0) (w.a w.n)) :
      0 ≤ majorant F f H I (gain ε q r γ A (2*α*H^(d-1))) 1 (fun s => 13*A*p s) t := by
    have hz : activeCount I t = 0 := by
      have hv (j) : (I j).indicator (1 : ℝ → ℝ) t = 0 :=
        indicator_of_notMem (fun hj => ht (w.cover j hj)) _
      simp [activeCount,hv]
    have hu : 0 ≤ activeCount (partialTimes F f H I) t :=
      tsum_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
    rw [majorant,hz,mul_zero,sub_zero,one_mul]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg pi_pos.le (weyl_pos d).le)
      (vol_nonneg _)) hu) (mul_nonneg (by positivity) (hp t))
  obtain ⟨x,hx,hs⟩ := sample_mesh hi w.a w.step hout hok
  rw [← Fin.sum_univ_eq_sum_range,heq,integral_const_mul] at hs
  simp only [majorant,one_mul] at hs
  have ht := (h x hx).trans (add_le_add le_rfl hs)
  unfold gain at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hbound (show 0 ≤ 13*A by positivity)]

end DrumProof.Grid.Mask.Partition
