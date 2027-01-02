-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeData

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Cone

variable {m : ℕ} {v : E m} {p q : E m → ℂ} {C : ℝ}

theorem Past.continuous (hp : Past v p) : Continuous p := by
  induction hp with
  | const => exact continuous_const
  | single y _ =>
    have h : Continuous (fun ξ : E m => -⟪y,ξ⟫_ℝ) :=
      (continuous_const.inner continuous_id).neg
    exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp h)
  | add _ _ ihp ihq => exact ihp.add ihq
  | mul _ _ ihp ihq => exact ihp.mul ihq

theorem Past.bounded (hp : Past v p) : ∃ C : ℝ, ∀ ξ, ‖p ξ‖ ≤ C := by
  induction hp with
  | const c => exact ⟨‖c‖,fun _ => le_rfl⟩
  | single => exact ⟨1,fun ξ => by simp [tone]⟩
  | add _ _ ihp ihq =>
    obtain ⟨C,hC⟩ := ihp
    obtain ⟨D,hD⟩ := ihq
    exact ⟨C+D,fun ξ => (norm_add_le _ _).trans (add_le_add (hC ξ) (hD ξ))⟩
  | mul _ _ ihp ihq =>
    obtain ⟨C,hC⟩ := ihp
    obtain ⟨D,hD⟩ := ihq
    refine ⟨C*D,fun ξ => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hC ξ) (hD ξ) (norm_nonneg _) ((norm_nonneg _).trans (hC ξ))

/-- Conjugate reflection fixes each tone, preserving its allowed shift. -/
theorem Past.mirror (hp : Past v p) : Past v (mirror p) := by
  induction hp with
  | const c => exact .const (conj c)
  | single y h =>
    have he : Cone.mirror (tone y) = tone y := by
      funext ξ
      rw [Cone.mirror,tone,tone,inner_neg_right,neg_neg,AddChar.map_neg_eq_inv,
        Circle.coe_inv_eq_conj]
    rw [he]
    exact .single y h
  | add _ _ ihp ihq =>
    unfold Cone.mirror
    simp only [map_add]
    exact ihp.add ihq
  | mul _ _ ihp ihq =>
    unfold Cone.mirror
    simp only [map_mul]
    exact ihp.mul ihq

/-- The common bound passes to the target by approximation on singletons. -/
theorem BoundedBy.bound (hp : BoundedBy v p C) (ξ : E m) : ‖p ξ‖ ≤ C := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨q,-,hb,he⟩ := hp {ξ} isCompact_singleton δ hδ
  exact (norm_le_insert' (p ξ) (q ξ)).trans (add_le_add (hb ξ) (he ξ rfl))

theorem approx_const (v : E m) (c : ℂ) : Approx v (fun _ => c) := by
  refine ⟨‖c‖+1,add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,?_⟩
  intro K _ δ hδ
  exact ⟨_,.const c,fun _ => le_add_of_nonneg_right zero_le_one,fun _ _ => by simpa using hδ.le⟩

theorem Approx.const (v : E m) (c : ℂ) : Approx v (fun _ => c) :=
  approx_const v c

theorem Approx.add (hp : Approx v p) (hq : Approx v q) :
    Approx v (fun ξ => p ξ + q ξ) := by
  obtain ⟨C,hC,hp⟩ := hp
  obtain ⟨D,hD,hq⟩ := hq
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro K hK δ hδ
  obtain ⟨a,ha,hA,he⟩ := hp K hK _ (half_pos hδ)
  obtain ⟨b,hb,hB,hf⟩ := hq K hK _ (half_pos hδ)
  refine ⟨_,ha.add hb,fun ξ => (norm_add_le _ _).trans (add_le_add (hA ξ) (hB ξ)),?_⟩
  intro ξ hξ
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (he ξ hξ) (hf ξ hξ)).trans_eq (add_halves δ))

theorem Approx.mul (hp : Approx v p) (hq : Approx v q) :
    Approx v (fun ξ => p ξ * q ξ) := by
  obtain ⟨C,hC,hp⟩ := hp
  obtain ⟨D,hD,hq⟩ := hq
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro K hK δ hδ
  let ε := δ / (C+D)
  have hε : 0 < ε := div_pos hδ (add_pos hC hD)
  obtain ⟨a,ha,hA,he⟩ := hp K hK ε hε
  obtain ⟨b,hb,hB,hf⟩ := hq K hK ε hε
  refine ⟨_,ha.mul hb,fun ξ => ?_,fun ξ hξ => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hA ξ) (hB ξ) (norm_nonneg _) hC.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p ξ * b ξ) _).trans ?_
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul]
  calc
    _ ≤ C*ε + ε*D := add_le_add
      (mul_le_mul (hp.bound ξ) (hf ξ hξ) (norm_nonneg _) hC.le)
      (mul_le_mul (he ξ hξ) (hB ξ) (norm_nonneg _) hε.le)
    _ = δ := by rw [mul_comm ε D,← add_mul,mul_div_cancel₀ _ (add_pos hC hD).ne']

theorem Approx.const_mul (hp : Approx v p) (c : ℂ) : Approx v (fun ξ => c * p ξ) :=
  (approx_const v c).mul hp

theorem Approx.sum {ι : Type*} (s : Finset ι) {f : ι → E m → ℂ}
    (hf : ∀ i ∈ s, Approx v (f i)) : Approx v (fun ξ => ∑ i ∈ s, f i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using approx_const v 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem Approx.mirror (hp : Approx v p) : Approx v (mirror p) := by
  obtain ⟨C,hC,hp⟩ := hp
  refine ⟨C,hC,?_⟩
  intro K hK δ hδ
  obtain ⟨a,ha,hA,he⟩ := hp _ (hK.image continuous_neg) δ hδ
  refine ⟨_,ha.mirror,fun ξ => ?_,fun ξ hξ => ?_⟩
  · rw [Cone.mirror,Complex.norm_conj]
    exact hA (-ξ)
  rw [Cone.mirror,Cone.mirror,← map_sub,Complex.norm_conj]
  exact he _ ⟨ξ,hξ,rfl⟩

end Cone

end DrumProof.Grid.Frequency
