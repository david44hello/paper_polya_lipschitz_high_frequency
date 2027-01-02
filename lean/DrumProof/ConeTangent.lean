-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeData

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric
open scoped InnerProductSpace

set_option autoImplicit false

namespace Cone

variable {m : ℕ} {v : E m}

/- On a compact set S, keep track of representatives after pullback by u.
Requiring both a representative and its conjugate to be in Past makes this
a star algebra, even though Past itself need not be closed under conjugation. -/
private def pullbackAlgebra {X : Type} [TopologicalSpace X] (v : E m)
    (u : E m → X) (S : Set X) : StarSubalgebra ℂ C(S, ℂ) where
  carrier := {f | ∃ q : E m → ℂ, Past v q ∧ Past v (star q) ∧
    ∀ ξ (h : u ξ ∈ S), f ⟨u ξ,h⟩ = q ξ}
  zero_mem' := ⟨fun _ => 0, .const 0, .const (star 0), fun _ _ => rfl⟩
  one_mem' := ⟨fun _ => 1, .const 1, .const (star 1), fun _ _ => rfl⟩
  algebraMap_mem' c :=
    ⟨fun _ => c, .const c, .const (star c), fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨q,hq,hq',eq⟩ ⟨r,hr,hr',er⟩
    refine ⟨q + r, hq.add hr, ?_, fun ξ h => ?_⟩
    · rw [star_add]
      exact hq'.add hr'
    rw [add_apply,eq ξ h,er ξ h]
    rfl
  mul_mem' := by
    rintro f g ⟨q,hq,hq',eq⟩ ⟨r,hr,hr',er⟩
    refine ⟨q * r, hq.mul hr, ?_, fun ξ h => ?_⟩
    · rw [star_mul]
      exact hr'.mul hq'
    rw [mul_apply,eq ξ h,er ξ h]
    rfl
  star_mem' := by
    rintro f ⟨q,hq,hq',eq⟩
    refine ⟨star q, hq', ?_, fun ξ h => ?_⟩
    · rwa [star_star]
    rw [ContinuousMap.star_apply,eq ξ h]
    rfl

private theorem pullback_approx {X : Type} [TopologicalSpace X] {u : E m → X}
    {S : Set X} (hS : IsCompact S) (hs : (pullbackAlgebra v u S).SeparatesPoints)
    (p : X → ℂ) (hp : Continuous p) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : E m → ℂ, Past v q ∧ Past v (star q) ∧
      ∀ ξ, u ξ ∈ S → ‖p (u ξ) - q ξ‖ ≤ ε := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let f : C(S, ℂ) := ⟨fun x => p x, hp.comp continuous_subtypeVal⟩
  have hf : f ∈ closure (pullbackAlgebra v u S : Set C(S, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
    exact StarSubalgebra.mem_top
  obtain ⟨g,⟨q,hq,hq',eq⟩,hg⟩ := Metric.mem_closure_iff.mp hf ε hε
  refine ⟨q,hq,hq',fun ξ h => ?_⟩
  have hd := (ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨u ξ,h⟩).trans hg.le
  rw [eq ξ h, dist_eq_norm] at hd
  exact hd

private theorem past_bound {q : E m → ℂ} (hq : Past v q) :
    ∃ B : ℝ, ∀ ξ, ‖q ξ‖ ≤ B := by
  induction hq with
  | const c => exact ⟨‖c‖,fun _ => le_rfl⟩
  | single y _ => exact ⟨1,fun ξ => (Circle.norm_coe _).le⟩
  | add _ _ ih ig =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := ig
    exact ⟨A+B,fun ξ => (norm_add_le _ _).trans (add_le_add (hA ξ) (hB ξ))⟩
  | mul _ _ ih ig =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := ig
    refine ⟨A*B,fun ξ => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hA ξ) (hB ξ) (norm_nonneg _) ((norm_nonneg _).trans (hA ξ))

private theorem tone_separates {x z : E m} (hx : x ≠ z) :
    ∃ y : E m, tone y x ≠ tone y z := by
  obtain ⟨t,ht⟩ := DFunLike.ne_iff.mp Real.fourierChar_ne_one
  have hn : ⟪x-z,x-z⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr (sub_ne_zero.mpr hx)
  let y := (-t / ⟪x-z,x-z⟫_ℝ) • (x-z)
  have he : -⟪y,x⟫_ℝ - -⟪y,z⟫_ℝ = t := by
    calc
      _ = -⟪y,x-z⟫_ℝ := by rw [inner_sub_right]; ring
      _ = t := by dsimp [y]; rw [real_inner_smul_left,div_mul_cancel₀ _ hn,neg_neg]
  refine ⟨y,fun h => ht ?_⟩
  rw [one_apply,← he,AddChar.map_sub_eq_div]
  exact div_eq_one.mpr (Circle.coe_injective h)

private theorem past_tone_side (hv : ‖v‖ = 1) (y : E m) :
    Past v (fun ξ => tone y (side v ξ)) := by
  have he : (fun ξ => tone y (side v ξ)) = tone (side v y) := by
    funext ξ
    unfold tone side
    rw [inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm y v,mul_comm ⟪v,ξ⟫_ℝ]
  rw [he]
  apply Past.single
  rw [side,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,
    real_inner_comm y v]
  simp

private theorem side_separates (hv : ‖v‖ = 1) (S : Set (E m)) :
    (pullbackAlgebra v (side v) S).SeparatesPoints := by
  intro x z hx
  obtain ⟨y,hy⟩ := tone_separates (Subtype.val_injective.ne hx)
  have hc : Continuous (tone y) :=
    continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg)
  let f : C(S, ℂ) := ⟨fun x => tone y x,hc.comp continuous_subtypeVal⟩
  refine ⟨_,⟨f,?_,rfl⟩,hy⟩
  refine ⟨_,past_tone_side hv y,?_,fun _ _ => rfl⟩
  have he : star (fun ξ => tone y (side v ξ)) = fun ξ => tone (-y) (side v ξ) := by
    funext ξ
    rw [Pi.star_apply,Complex.star_def,tone,tone,inner_neg_left,
      AddChar.map_neg_eq_inv Real.fourierChar (-⟪y,side v ξ⟫_ℝ),Circle.coe_inv_eq_conj]
  rw [he]
  exact past_tone_side hv (-y)

private theorem disk_clip {R : ℝ} (hR : 0 < R) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∀ z, ‖f z‖ ≤ R) ∧ ∀ z, ‖z‖ ≤ R → f z = z := by
  have hpos (z : ℂ) : 0 < max R ‖z‖ := hR.trans_le (le_max_left _ _)
  refine ⟨fun z => (R / max R ‖z‖) • z, ?_, ?_, ?_⟩
  · exact (continuous_const.div (continuous_const.max continuous_id.norm)
      (fun z => (hpos z).ne')).smul continuous_id
  · intro z
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hR.le (hpos z).le)]
    calc
      _ ≤ R / max R ‖z‖ * max R ‖z‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hR.le (hpos z).le)
      _ = R := div_mul_cancel₀ _ (hpos z).ne'
  · intro z hz
    simp only [max_eq_left hz,div_self hR.ne',one_smul]

/-- Approximate radial clipping on a disk containing the entire range of q. -/
private theorem past_clip {q : E m → ℂ} (hq : Past v q) (hq' : Past v (star q))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r : E m → ℂ, Past v r ∧ (∀ ξ, ‖r ξ‖ ≤ R + ε) ∧
      ∀ ξ, ‖q ξ‖ ≤ R → ‖q ξ - r ξ‖ ≤ ε := by
  obtain ⟨B,hB⟩ := past_bound hq
  let S := closedBall (0 : ℂ) B
  have hS : IsCompact S := isCompact_closedBall _ _
  have hs : (pullbackAlgebra v q S).SeparatesPoints := by
    intro x z hx
    let f : C(S, ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
    exact ⟨_,⟨f,⟨q,hq,hq',fun _ _ => rfl⟩,rfl⟩,Subtype.val_injective.ne hx⟩
  obtain ⟨f,hf,hbound,hfix⟩ := disk_clip hR
  obtain ⟨r,hr,_,he⟩ := pullback_approx hS hs f hf hε
  have hnear (ξ : E m) : ‖f (q ξ) - r ξ‖ ≤ ε :=
    he ξ (mem_closedBall_zero_iff.mpr (hB ξ))
  refine ⟨r,hr,fun ξ => ?_,fun ξ hξ => ?_⟩
  · exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (hbound _) (hnear ξ))
  · simpa only [hfix _ hξ] using hnear ξ

/-- Tangential symbols have compact approximation by past shifts with
a common bound on the entire frequency space. First approximate on the
projected compact set. Then approximate clipping at radius `C + 1/2`,
which fixes the first approximation there and leaves `1/2` of slack
in the global bound. -/
theorem tangent_approx (hv : ‖v‖ = 1) (p : E m → ℂ) (hc : Continuous p)
    {C : ℝ} (hb : ∀ ξ, ‖p ξ‖ ≤ C) :
    BoundedBy v (fun ξ => p (side v ξ)) (C+1) := by
  intro K hK δ hδ
  let ε := min (δ/2) (1/2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hhalf : ε ≤ 1/2 := min_le_right _ _
  have hside : Continuous (side v) := by
    unfold side
    fun_prop
  obtain ⟨q,hq,hq',he⟩ := pullback_approx (hK.image hside)
    (side_separates hv _) p hc hε
  have hnear (ξ : E m) (hξ : ξ ∈ K) : ‖p (side v ξ) - q ξ‖ ≤ ε :=
    he ξ (mem_image_of_mem _ hξ)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  obtain ⟨r,hr,hrb,hre⟩ := past_clip hq hq' (R := C+1/2) (by positivity) hε
  refine ⟨r,hr,fun ξ => (hrb ξ).trans (by linarith),fun ξ hξ => ?_⟩
  have hqξ : ‖q ξ‖ ≤ C+1/2 :=
    (norm_le_norm_add_norm_sub _ _).trans (add_le_add (hb _) ((hnear ξ hξ).trans hhalf))
  have hδε : ε ≤ δ/2 := min_le_left _ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ (q ξ) _).trans
    ((add_le_add (hnear ξ hξ) (hre ξ hqξ)).trans (by linarith))

end Cone

end DrumProof.Grid.Frequency
