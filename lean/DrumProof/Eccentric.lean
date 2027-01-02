-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConvexUniform
public import DrumProof.Overlap
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {k : ℝ}

/-- Width estimate from John's inclusions, with the shortest axis at most the inradius. -/
def WidthBound (d : ℕ) : Prop :=
  ∀ U : Set (E d), Body U → ∃ e : E d, ‖e‖ = 1 ∧
    ∀ x ∈ U, ∀ y ∈ U, ⟪x-y,e⟫_ℝ < 2*d*inradius U

theorem thin_zero (hd : 3 ≤ d) (hb : BandInput d) (hw : WidthBound d)
    (hU : Body U) (hk : 0 < k) (hs : k * inradius U ≤ 1/(2*d)) :
    count U (k^2) = 0 := by
  obtain ⟨e,he,h⟩ := hw U hU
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
  have hle := low_overlap (by omega : 2 ≤ d) hb hU.drum hk ht hkt he
  simp [overlap,hempty,vol] at hle
  have hnon : (count U (k^2) : ℝ) ≤ 0 := by linarith
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hnon)

/-- The two remaining bracketing estimates of Section 8 on a compact normalized frequency
interval. The first uses the diameter ratio in dimension three. The other uses the ratio
of the second longest to the shortest semiaxis. H is a real parameter in the error bound. -/
def AspectErrors (d : ℕ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ a b H₀ : ℝ, 0 < a ∧ 0 < b ∧ 1 ≤ H₀ ∧
    ∀ U : Set (E d), Body U → ∀ x T, MaxEllipsoid U x T →
    ∀ k : ℝ, 0 < k → 1/(2*d) ≤ k * inradius U → k * inradius U ≤ K →
    ∀ Y : ℝ, (d = 3 ∧ Y = Metric.diam U / inradius U) ∨
      Y = T.toLinearMap.singularValues 1 / T.toLinearMap.singularValues (d-1) →
    ∀ H : ℝ, H₀ ≤ H → H ≤ Y →
    a * (vol U * k^d) ≤ deficit U k + b * (H/Y + 1/H) * (vol U * k^d)

theorem aspect_gain (ha : AspectErrors d) {K : ℝ} (hK : 0 < K) :
    ∃ R a : ℝ, 0 < R ∧ 0 < a ∧ ∀ U : Set (E d), Body U →
    ∀ x T, MaxEllipsoid U x T → ∀ k : ℝ, 0 < k → 1/(2*d) ≤ k * inradius U →
    k * inradius U ≤ K → ((d = 3 ∧ R ≤ Metric.diam U / inradius U) ∨
    R ≤ T.toLinearMap.singularValues 1 / T.toLinearMap.singularValues (d-1)) →
    a * vol U * k^d ≤ deficit U k := by
  obtain ⟨a,b,H₀,hap,hbp,hbase,h⟩ := ha K hK
  let H := max H₀ (4*b/a)
  have hp : 0 < H := zero_lt_one.trans_le (hbase.trans (le_max_left _ _))
  let R := max H (4*b*H/a)
  have hr : 0 < R := hp.trans_le (le_max_left _ _)
  refine ⟨R,a/2,hr,by positivity,?_⟩
  intro U hU x T hT k hk hlo hhi hshape
  obtain ⟨Y,hy,hY⟩ : ∃ Y : ℝ, R ≤ Y ∧ ((d = 3 ∧ Y = Metric.diam U / inradius U) ∨
      Y = T.toLinearMap.singularValues 1 / T.toLinearMap.singularValues (d-1)) := by
    rcases hshape with ⟨hd,h₁⟩|h₂
    · exact ⟨_,h₁,.inl ⟨hd,rfl⟩⟩
    · exact ⟨_,h₂,.inr rfl⟩
  have hyp := hr.trans_le hy
  have h₁ : b*(1/H) ≤ a/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith [(div_le_iff₀ hap).mp (show 4*b/a ≤ H from le_max_right _ _)]
  have h₂ : b*(H/Y) ≤ a/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hyp]
    linarith [(div_le_iff₀ hap).mp ((le_max_right _ _).trans hy)]
  have hs := h U hU x T hT k hk hlo hhi Y hY H (le_max_left _ _) ((le_max_left _ _).trans hy)
  have hv := mul_nonneg (vol_nonneg U) (pow_nonneg hk.le d)
  linarith only [hs,mul_le_mul_of_nonneg_right h₁ hv,mul_le_mul_of_nonneg_right h₂ hv]

theorem theorem_1_1 (hd : 3 ≤ d) (hb : BandInput d) (hw : WidthBound d)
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
  · rw [deficit,thin_zero hd hb hw hU hk hlo,Nat.cast_zero,sub_zero]
    gcongr
  have hmid := hgain U hU x T hT k hk (le_of_not_ge hlo) (le_of_not_ge hh)
  apply le_trans (show b * vol U * k^d ≤ a * vol U * k^d by gcongr)
  apply hmid
  rcases hshape with ⟨he,h₁⟩|h₂|⟨_,h₃⟩
  · exact .inl ⟨he,(le_max_left _ _).trans h₁⟩
  · exact .inr ((le_max_left _ _).trans h₂)
  · exact (hh ((le_max_right _ _).trans h₃)).elim

end DrumProof
