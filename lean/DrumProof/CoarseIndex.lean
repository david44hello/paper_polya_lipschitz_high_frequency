-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoarseEnergy
public import DrumProof.PacketCount
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Projection Grid MeasureTheory Set
open scoped InnerProductSpace

variable {H D S K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {p : Compression D H} {q : Compression S H} {T : H →ₗ[ℝ] H}
    {t ζ γ c a : ℝ}

theorem choose_restriction (ht : 0 < t) (ht' : t ≤ 1/250) (hc : 0 ≤ c) :
    ∃ ζ : ℝ, 0 < ζ ∧ 3*excess t (t^5) c ζ ≤ (t^2/1000)*t/8 := by
  let A := c + 9 + 432/t + 9*t/4
  have hA : 0 < A := by unfold A; positivity
  have hsmall : 3*t^5 ≤ t^3/16000 := by
    linarith only [mul_le_mul_of_nonneg_right (show 3*t^2 ≤ 1/16000 by nlinarith)
      (show 0 ≤ t^3 by positivity)]
  let ζ := Real.sqrt (t^3/(48000*A))
  have he : 48000*A*ζ^2 = t^3 := by
    unfold ζ
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  refine ⟨ζ,by unfold ζ; positivity,?_⟩
  change 3*(t^5 + A*ζ^2) ≤ _
  linarith

theorem cut_rank (q : Compression S H) {B : H →ₗ[ℝ] H}
    [FiniteDimensional ℝ (LinearMap.range (T-B))] :
    FiniteDimensional ℝ (LinearMap.range (q.cut T - q.cut B)) ∧
    finrank ℝ (LinearMap.range (q.cut T - q.cut B)) ≤ finrank ℝ (LinearMap.range (T-B)) := by
  have h : LinearMap.range (q.cut T - q.cut B) ≤ (LinearMap.range (T-B)).map q.Q := by
    rintro _ ⟨v,rfl⟩
    refine ⟨_,⟨q.J v,rfl⟩,?_⟩
    rw [LinearMap.sub_apply,map_sub]
    rfl
  exact ⟨Submodule.finiteDimensional_of_le h,
    (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)⟩

variable {domain : Submodule ℝ S} {L G : S → ℝ} {m n : ℕ}

/-- Inputs from the volume restriction, the cutoff and the discarded-output
estimate, before computing the shifted index. -/
structure Localization (k : Core p q K) (T : H →ₗ[ℝ] H) (domain : Submodule ℝ S)
    (L G : S → ℝ) (a t ζ γ c : ℝ) (m n : ℕ) where
  cap : Cap T
  lower (x) : a * ⟪q.free x,x⟫_ℝ ≤ ⟪T x,x⟫_ℝ
  base (v) : v ∈ domain → L v ≤ ⟪q.cut q.free v,v⟫_ℝ
  control (v) : v ∈ domain → 0 < L v → G v ^ 2 ≤ 3*⟪q.cut q.free v,v⟫_ℝ
  restriction : S →ₗ[ℝ] (Fin m → ℝ)
  cutoff : S →ₗ[ℝ] D
  loss (v) : v ∈ domain → restriction v = 0 → ‖p.J (cutoff v) - q.J v‖ ≤ ζ * G v
  compare (v) : v ∈ domain → restriction v = 0 →
    L v ≤ ‖p.cut T (cutoff v)‖^2 + t/4 * ⟪p.cut T (cutoff v),cutoff v⟫_ℝ + (γ+c*ζ^2)*G v^2
  outside : D →ₗ[ℝ] (Fin n → ℝ)
  discard (w) : outside w = 0 → ‖p.cut T w‖^2 ≤
    ‖k.left (p.cut T w)‖^2 + t/8*⟪p.cut T w,w⟫_ℝ

namespace Localization
variable {k : Core p q K} (z : Localization k T domain L G a t ζ γ c m n)
include z

theorem vanish (ha : 0 < a) {s : ℝ} (hs : 1/a ≤ s) :
    IndexLE domain L (q.cut T) s 0 := by
  apply index_vanishes
  intro v hv
  have hh : a * ⟪q.cut q.free v,v⟫_ℝ ≤ ⟪q.cut T v,v⟫_ℝ := by
    rw [q.cut_pair,q.cut_pair]
    exact z.lower _
  have hp : 0 ≤ ⟪q.cut T v,v⟫_ℝ := by rw [q.cut_pair]; exact z.cap.positive _
  have ht : ⟪q.cut q.free v,v⟫_ℝ ≤ 1/a * ⟪q.cut T v,v⟫_ℝ := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀']
    · exact hh
    exact ha
  exact (z.base v hv).trans (ht.trans ((mul_le_mul_of_nonneg_right hs hp).trans
    (le_add_of_nonneg_left (sq_nonneg _))))

theorem large (ht : 0 < t) (ha : 0 < a) (hc : 0 ≤ c) (hg : 0 ≤ γ)
    (hsmall : 3*excess t γ c ζ ≤ a*t/8) {s : ℝ} (hs : t ≤ s) :
    IndexLE domain L (q.cut T) s (m+n) := by
  intro W hf hw hpos
  let R := (z.restriction.prod (z.outside.comp z.cutoff)).comp W.subtype
  have hi : Function.Injective R := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    have hx := hw v.property
    have h₀ := hpos _ v.property (show v.val ≠ 0 by simpa using hn)
    have h₁ : z.restriction v.val = 0 := congrArg Prod.fst hv
    have h₂ : z.outside (z.cutoff v.val) = 0 := congrArg Prod.snd hv
    have hp : 0 ≤ ⟪q.cut T v.val,v.val⟫_ℝ := by rw [q.cut_pair]; exact z.cap.positive _
    have hl : 0 < L v.val := lt_of_le_of_lt
      (add_nonneg (sq_nonneg _) (mul_nonneg (ht.le.trans hs) hp)) h₀
    have hG : a * G v.val ^ 2 ≤ 3*⟪q.cut T v.val,v.val⟫_ℝ := by
      have h := z.control _ hx hl
      rw [q.cut_pair] at h ⊢
      linarith only [mul_le_mul_of_nonneg_left h ha.le,z.lower (q.J v.val)]
    have hh := k.compare z.cap ht ha hc hg hsmall _ _ hG (z.loss _ hx h₁) (z.compare _ hx h₁)
      (z.discard _ h₂)
    exact h₀.not_ge (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hp)))
  simpa [Module.finrank_prod,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

end Localization
end DrumProof.Barrier
