-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketIndex
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Projection MeasureTheory Set
open scoped InnerProductSpace ENNReal

private def strip (a b : ℝ) := (Ioo 0 a).indicator (fun _ => b)

private theorem strip_int (a b : ℝ) : IntegrableOn (strip a b) (Ioi 0) :=
  ((integrableOn_const (by simp : volume (Ioo (0:ℝ) a) ≠ ⊤) (C := b)).integrable_indicator
    measurableSet_Ioo).integrableOn

private theorem strip_area {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (∫ s in Ioi (0:ℝ), strip a b s) = a*b := by
  rw [strip,setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_const,Real.volume_real_Ioo_of_le ha,sub_zero,smul_eq_mul]

private theorem strip_nonneg {a b s : ℝ} (hb : 0 ≤ b) : 0 ≤ strip a b s :=
  Set.indicator_nonneg (fun _ _ => hb) _

/-- Integrating the three shift ranges. The small-shift estimate here uses the kernel
of the two coefficient maps, saving a factor relative to the rank estimate in Part B. -/
theorem integrate_ranges {d u : ℝ → ℕ} {Λ : ℝ} {N k : ℕ} (hΛ : 0 ≤ Λ)
    (hd : IntegrableOn (fun s => (d s : ℝ)) (Ioi 0))
    (hu : IntegrableOn (fun s => (u s : ℝ)) (Ioi 0))
    (small : ∀ s : ℝ, 0 < s → u s ≤ d s + 2*N)
    (middle : ∀ s : ℝ, 12*Λ ≤ s → s ≤ 2 → u s ≤ d (s/2) + k)
    (large : ∀ s : ℝ, 2 ≤ s → u s = 0) :
    2 * (∫ s in Ioi (0:ℝ), (u s : ℝ)) ≤
      6 * (∫ s in Ioi (0:ℝ), (d s : ℝ)) + 48*Λ*N + 4*k := by
  let f : ℝ → ℝ := fun s => d s
  let g := fun s : ℝ => f (s/2)
  have hg : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_Ioi_comp_mul_right_iff f 0 (by norm_num : (0:ℝ) < 2⁻¹)
    simpa [g,div_eq_mul_inv] using h.mpr (by simpa using hd)
  have hge : (∫ s in Ioi (0:ℝ), g s) = 2 * ∫ s in Ioi (0:ℝ), f s := by
    simpa [g,div_eq_mul_inv,smul_eq_mul] using
      integral_comp_mul_right_Ioi f 0 (by norm_num : (0:ℝ) < 2⁻¹)
  let p := strip (12*Λ) (2*N)
  let q := strip 2 k
  have hp : IntegrableOn p (Ioi 0) := strip_int _ _
  have hq : IntegrableOn q (Ioi 0) := strip_int _ _
  have h (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : (u s : ℝ) ≤ f s + g s + p s + q s := by
    have h₁ : 0 ≤ f s := Nat.cast_nonneg _
    have h₂ : 0 ≤ g s := Nat.cast_nonneg _
    have h₃ : 0 ≤ p s := strip_nonneg (by positivity)
    have h₄ : 0 ≤ q s := strip_nonneg (by positivity)
    rcases lt_or_ge s 2 with hlt | hge
    · rcases lt_or_ge s (12*Λ) with hl | hg
      · have h₅ : (u s : ℝ) ≤ f s + 2*N := by unfold f; exact_mod_cast small s hs
        have he : p s = 2*N := indicator_of_mem (show s ∈ Ioo 0 (12*Λ) from ⟨hs,hl⟩) _
        linarith
      have h₅ : (u s : ℝ) ≤ g s + k := by unfold g f; exact_mod_cast middle s hg hlt.le
      have he : q s = k := indicator_of_mem (show s ∈ Ioo 0 2 from ⟨hs,hlt⟩) _
      linarith
    rw [large s hge,Nat.cast_zero]
    linarith
  have hb := setIntegral_mono_on hu
    (show IntegrableOn (fun s => f s + g s + p s + q s) (Ioi 0) from
      ((hd.add hg).add hp).add hq) measurableSet_Ioi h
  have hf : IntegrableOn f (Ioi 0) := hd
  have hp' : (∫ s in Ioi (0:ℝ), p s) = 12*Λ*(2*N) := strip_area (by positivity) _
  have hq' : (∫ s in Ioi (0:ℝ), q s) = 2*k := strip_area (by norm_num) _
  have hfg : Integrable (fun s => f s + g s) (volume.restrict (Ioi 0)) := hf.add hg
  have hfgp : Integrable (fun s => f s + g s + p s) (volume.restrict (Ioi 0)) :=
    hfg.add hp
  unfold IntegrableOn at hf hg hp hq
  rw [integral_add hfgp hq,integral_add hfg hp,integral_add hf hg,hge,hp',hq'] at hb
  unfold f at hb
  linarith only [hb]

/-- The index bounds on a form domain give an integrated estimate for any count
realizing its positive index. -/
def ExactIndex {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (domain : Submodule ℝ Y) (L : Y → ℝ) (B : Y →ₗ[ℝ] Y) (d : ℝ → ℕ) :=
  ∀ s : ℝ, 0 < s → ∀ n, IndexLE domain L B s n ↔ d s ≤ n

namespace Packets
variable {H Y X Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (p : Packets H Y X) {ε q r : ℝ} {D : Y →ₗ[ℝ] Z}
    {domain : Submodule ℝ Y} {L G : Y → ℝ}

theorem index_integral (h : p.Estimates domain L G D ε q r) (d u : ℝ → ℕ)
    (hr : ExactIndex domain L p.raw d)
    (hm : ExactIndex domain (p.adjusted ε L) (p.metric ε) u)
    (hd : IntegrableOn (fun s => (d s : ℝ)) (Ioi 0))
    (hu : IntegrableOn (fun s => (u s : ℝ)) (Ioi 0)) :
    2 * (∫ s in Ioi (0:ℝ), (u s : ℝ)) ≤
      6 * (∫ s in Ioi (0:ℝ), (d s : ℝ)) +
      48*leakage ε q r*finrank ℝ X + 4*finrank ℝ Z := by
  have hΛ : 0 < leakage ε q r := by
    have := h.eps; have := h.freq; have := h.error
    unfold leakage penalty
    positivity
  apply integrate_ranges hΛ.le hd hu
  · intro s hs
    exact (hm s hs _).mp (p.small_index h.eps ((hr s hs _).mpr le_rfl))
  · intro s hlo hhi
    have hs : 0 < s := lt_of_lt_of_le (by positivity) hlo
    exact (hm s hs _).mp
      (p.middle_index h hlo hhi ((hr (s/2) (half_pos hs) _).mpr le_rfl))
  intro s hs
  exact Nat.eq_zero_of_le_zero ((hm s (by linarith) 0).mp (p.large_index h.eps h.form hs))

end Packets
end DrumProof.Grid
