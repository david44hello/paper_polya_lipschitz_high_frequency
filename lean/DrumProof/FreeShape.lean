-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialOverlap
public import DrumProof.Width
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.FreeShape
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Grid.Frequency.BV
variable {d : ℕ} {U : Set (E d)} {k : ℝ}

theorem thin_zero (hd : 3 ≤ d) (ho : LongSlab.JohnOuter d)
    {x : E d} {T : E d ≃ₗ[ℝ] E d} (hT : MaxEllipsoid U x T)
    (hU : Body U) (hk : 0 < k) (hs : k * inradius U ≤ 1/(2*d)) :
    count U (k^2) = 0 := by
  obtain ⟨S,hi,hout⟩ := john_maps (by omega) ho hU x T hT
  obtain ⟨e,he,h⟩ := width_from_maps (by omega) hU x S hi hout
  have hr := hU.inradius_pos (by omega)
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let T := 2*(d:ℝ)*inradius U
  have ht : 0 < T := by unfold T; positivity
  have hempty : U ∩ shift U (T • e) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨hx,y,hy,rfl⟩
    have hlt := h _ hx _ hy
    rw [add_sub_cancel_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,
      mul_one] at hlt
    exact lt_irrefl _ hlt
  have hkt : k*T ≤ 1 := by
    unfold T
    rw [le_div_iff₀ (by positivity)] at hs
    linarith
  have hle := overlap_bound (by omega : 1 ≤ d) hU.drum he hk ht hkt
  simp [overlap,hempty,vol] at hle
  exact hle

theorem theorem_1_1 (hd : 3 ≤ d) (ho : LongSlab.JohnOuter d)
    (hl : LayerBound d) (hs : UniformSurface d) (ha : AspectErrors d) : Eccentric d := by
  obtain ⟨K,c,hK,hc,h⟩ := hs
  obtain ⟨R,a,hR,hap,hgain⟩ := aspect_gain ha hK
  let b := min (weyl d) (min a c)
  have hwpos := weyl_pos d
  have hbp : 0 < b := by unfold b; positivity
  refine ⟨max R K,b,by positivity,hbp,?_⟩
  intro U hU x T hT k hk hshape
  have hd' : 1 ≤ d := by omega
  have hb₁ : b ≤ weyl d := min_le_left _ _
  have hb₂ : b ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃ : b ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hr := hU.inradius_pos hd'
  have hv := hU.drum.vol_pos
  by_cases hh : K ≤ k * inradius U
  · exact (convexGain_mono hd' hU hk hb₃).trans
      ((gain_le_surface hd' hU (hl U hU) hc hk).trans (h U hU k hh))
  apply le_trans (show convexGain b U k ≤ b * vol U * k^d from
    div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
  by_cases hlo : k * inradius U ≤ 1/(2*d)
  · rw [deficit,thin_zero hd ho hT hU hk hlo,Nat.cast_zero,sub_zero]
    gcongr
  have hmid := hgain U hU x T hT k hk (le_of_not_ge hlo) (le_of_not_ge hh)
  apply le_trans (show b * vol U * k^d ≤ a * vol U * k^d by gcongr)
  apply hmid
  rcases hshape with ⟨he,h₁⟩|h₂|⟨_,h₃⟩
  · exact .inl ⟨he,(le_max_left _ _).trans h₁⟩
  · exact .inr ((le_max_left _ _).trans h₂)
  · exact (hh ((le_max_right _ _).trans h₃)).elim


end DrumProof.FreeShape
