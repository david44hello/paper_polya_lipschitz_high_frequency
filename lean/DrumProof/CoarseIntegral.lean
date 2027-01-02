-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoarseIndex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Projection Grid MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

/-- Integrate the three ranges, keeping the cost on the excess section independent
of the aperture parameter. No relation between the two thresholds is needed. -/
theorem integrate_shifts {d u : ℝ → ℕ} {t b : ℝ} {r n : ℕ} (ht : 0 < t) (hb : 0 < b)
    (hd : IntegrableOn (fun s => (d s : ℝ)) (Ioo 0 t))
    (hu : AntitoneOn u (Ioi 0)) (h₁ : ∀ s : ℝ, 0 < s → u s ≤ d s + r)
    (h₂ : ∀ s : ℝ, t ≤ s → u s ≤ n) (h₃ : ∀ s : ℝ, b ≤ s → u s = 0) :
    IntegrableOn (fun s => (u s : ℝ)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), (u s : ℝ)) ≤ (∫ s in Ioo (0:ℝ) t, (d s : ℝ)) + t*r + b*n := by
  let f := (Ioo (0:ℝ) t).indicator (fun s => (d s : ℝ) + r)
  let g := (Ioo (0:ℝ) b).indicator (fun _ => (n:ℝ))
  have hf : Integrable f := (hd.add (integrableOn_const (by simp : volume (Ioo (0:ℝ) t) ≠ ⊤)
    (C := (r:ℝ)))).integrable_indicator measurableSet_Ioo
  have hg : Integrable g := (integrableOn_const (by simp : volume (Ioo (0:ℝ) b) ≠ ⊤)
    (C := (n:ℝ))).integrable_indicator measurableSet_Ioo
  have h (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : (u s : ℝ) ≤ f s + g s := by
    have hfn : 0 ≤ f s := indicator_nonneg (fun _ _ => by positivity) _
    have hgn : 0 ≤ g s := indicator_nonneg (fun _ _ => by positivity) _
    rcases lt_or_ge s t with hlt|hle
    · apply le_add_of_le_of_nonneg _ hgn
      rw [show f s = (d s:ℝ) + r from indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs,hlt⟩) _]
      exact_mod_cast h₁ s hs
    rcases lt_or_ge s b with hl|hh
    · apply le_add_of_nonneg_of_le hfn
      rw [show g s = (n:ℝ) from indicator_of_mem (show s ∈ Ioo 0 b from ⟨hs,hl⟩) _]
      exact Nat.cast_le.mpr (h₂ s hle)
    rw [h₃ s hh,Nat.cast_zero]
    exact add_nonneg hfn hgn
  have hm : AEMeasurable (fun s => (u s : ℝ)) (volume.restrict (Ioi 0)) := by
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
    exact (show Antitone (fun x : Ioi (0:ℝ) => (u x : ℝ)) from
      fun x y h => Nat.cast_le.mpr (hu x.property y.property h)).measurable
  have hi : IntegrableOn (fun s => (u s : ℝ)) (Ioi 0) := by
    refine Integrable.mono_nonneg (hf.add hg).integrableOn hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi h
  refine ⟨hi,?_⟩
  have hsum := setIntegral_mono_on hi
    (show IntegrableOn (fun s => f s + g s) (Ioi 0) from (hf.add hg).integrableOn)
    measurableSet_Ioi h
  have hfin : volume (Ioo (0:ℝ) t) ≠ ⊤ := by simp
  have hd' : Integrable (fun s => (d s : ℝ)) (volume.restrict (Ioo 0 t)) := hd
  rw [integral_add hf.integrableOn hg.integrableOn] at hsum
  unfold f g at hsum
  rw [setIntegral_indicator measurableSet_Ioo,setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self,inter_eq_right.mpr Ioo_subset_Ioi_self,
    integral_add hd' (integrableOn_const hfin (C := (r:ℝ))),setIntegral_const,
    setIntegral_const,Real.volume_real_Ioo_of_le ht.le,Real.volume_real_Ioo_of_le hb.le,
    sub_zero,sub_zero,smul_eq_mul,smul_eq_mul] at hsum
  exact hsum

variable {H D S K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {p : Compression D H} {q : Compression S H} {T : H →ₗ[ℝ] H}
    {t ζ γ c a : ℝ} {domain : Submodule ℝ S} {L G : S → ℝ} {m n : ℕ}
    {k : Core p q K}

theorem Localization.integrated (z : Localization k T domain L G a t ζ γ c m n)
    (ht : 0 < t) (ha : 0 < a) (hc : 0 ≤ c) (hg : 0 ≤ γ)
    (hsmall : 3*excess t γ c ζ ≤ a*t/8)
    [FiniteDimensional ℝ (LinearMap.range (T-q.free))]
    (hfinite : ∀ s : ℝ, 0 < s → ∃ d, IndexLE domain L (q.cut q.free) s d)
    (hd : IntegrableOn (fun s => (shifted domain L (q.cut q.free) s : ℝ)) (Ioo 0 t)) :
    IntegrableOn (fun s => (shifted domain L (q.cut T) s : ℝ)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), (shifted domain L (q.cut T) s : ℝ)) ≤
      (∫ s in Ioo (0:ℝ) t, (shifted domain L (q.cut q.free) s : ℝ)) +
      t*finrank ℝ (LinearMap.range (T-q.free)) + (1/a)*((m:ℝ)+n) := by
  obtain ⟨hfin,hr⟩ := cut_rank q (T := T) (B := q.free)
  have h₁ (s : ℝ) (hs : 0 < s) : IndexLE domain L (q.cut T) s
      (shifted domain L (q.cut q.free) s + finrank ℝ (LinearMap.range (T-q.free))) := by
    have h₀ := (exact_shifted hfinite s hs _).mpr le_rfl
    have h := perturb_index (B := q.cut T) h₀
    exact fun V hf hv hp => (h V hf hv hp).trans (Nat.add_le_add_left hr _)
  have hu := exact_shifted (fun s hs => ⟨_,h₁ s hs⟩)
  have hp (v : S) : 0 ≤ ⟪q.cut T v,v⟫_ℝ := by rw [q.cut_pair]; exact z.cap.positive _
  rw [← Nat.cast_add]
  apply integrate_shifts (r := finrank ℝ (LinearMap.range (T-q.free))) ht (by positivity)
    hd (hu.mono hp)
  · exact fun s hs => (hu s hs _).mp (h₁ s hs)
  · exact fun s hs => (hu s (ht.trans_le hs) _).mp (z.large ht ha hc hg hsmall hs)
  exact fun s hs => Nat.eq_zero_of_le_zero ((hu s (lt_of_lt_of_le (by positivity) hs) _).mp
    (z.vanish ha hs))

end DrumProof.Barrier
