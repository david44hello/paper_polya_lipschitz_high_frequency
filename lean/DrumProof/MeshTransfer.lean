-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionSum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Phase MeasureTheory Set Real
open scoped ENNReal

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {H α ε q r γ k A B cost : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The transfer data needed for a finite family of activated rows. The subdivision
is fixed before sampling. The negligible cost may depend on the finite enlargement.
The majorizing function p includes the boundary layer and the discrepancy of the core. -/
structure Mesh (F : Set (E d)) {e : E d} (f : Frame e) (I : Index d → Set ℝ)
    (H α ε q r γ k A B cost : ℝ) (V : Type) [AddCommGroup V] [Module ℝ V] where
  p : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ p t
  integrable : Integrable p
  bound : (∫ t, p t) ≤ B * transverse F e 1
  n : ℕ
  a : ℕ → ℝ
  step : ∀ j < n, a j < a (j+1)
  cover : ∀ i, I i ⊆ Ioc (a 0) (a n)
  ok : ℝ → Prop
  regular : ∀ᵐ t, ok t
  build : ∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Ioo (a i) (a (i+1)) ∧ ok (x i)) →
    ∀ δ : ℝ, 0 < δ → ∃ (g : Retained V n) (err : ℕ → ℝ),
    (∀ j < n, ∃ s : IntervalData (g.I j), Nonempty
      (Matches s ε q r γ k A (2*α*H^(d-1)) (π*weyl d*vol (sectionAt F f (x j)))
        (activeCount I (x j)) (activeCount (partialTimes F f H I) (x j)) (p (x j))
        (a (j+1)-a j) (err j))) ∧
    π * g.m + (∑ j ∈ Finset.range n, (a (j+1)-a j) * err j) ≤
      cost + δ + ∑ j ∈ Finset.range n, (a (j+1)-a j) *
        charge A (2*α*H^(d-1)) (activeCount I (x j)) (p (x j))

namespace Mesh
variable (m : Mesh F f I H α ε q r γ k A B cost V)

def envelope (t : ℝ) := majorant F f H I (gain ε q r γ A (2*α*H^(d-1))) 1
  (fun t => 13*A*m.p t) t

theorem outside (ha : 0 ≤ A) (t : ℝ) (ht : t ∉ Ioc (m.a 0) (m.a m.n)) :
    0 ≤ m.envelope t := by
  have hz : activeCount I t = 0 := by
    unfold activeCount
    have hv (j) : (I j).indicator (1 : ℝ → ℝ) t = 0 :=
      indicator_of_notMem (fun h => ht (m.cover j h)) _
    simp [hv]
  have hu : 0 ≤ activeCount (partialTimes F f H I) t :=
    tsum_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  rw [envelope,majorant,hz,mul_zero,sub_zero,one_mul]
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg pi_pos.le (weyl_pos d).le)
    (vol_nonneg _)) hu) (mul_nonneg (by positivity) (m.nonneg t))

theorem sampled [FiniteDimensional ℝ V]
    (hε : ε ≤ 1/8) (hq : q ≤ 1/2) (hr : r ≤ q/4) (hγ : 0 < γ) (hγ' : γ ≤ 1/8)
    (hk : 0 ≤ k) (ha : 0 ≤ A) (hf : Integrable m.envelope) :
    π * finrank ℝ V ≤ cost + ∫ t, m.envelope t := by
  obtain ⟨x,hx,hs⟩ := sample_mesh hf m.a m.step (m.outside ha) m.regular
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨g,err,hg,hc⟩ := m.build x hx δ hδ
  have ht := g.sum_bound (fun j => m.a (j+1)-m.a j)
    (fun j => π*weyl d*vol (sectionAt F f (x j))) (fun j => activeCount I (x j))
    (fun j => activeCount (partialTimes F f H I) (x j)) (fun j => m.p (x j)) err
    hε hq hr hγ hγ' hk ha (fun _ _ => m.nonneg _) hg hc
  simp only [envelope,majorant,one_mul] at hs ⊢
  rw [add_right_comm cost _ δ]
  exact ht.trans (add_le_add le_rfl hs)

include m in
theorem count [FiniteDimensional ℝ V]
    (hF : Drum F) (hb : Bornology.IsBounded F) (he : ‖e‖ = 1) (hH : 0 < H)
    (hα : 0 < α) (hI : Activation F f H α I)
    (hε : ε ≤ 1/8) (hq : q ≤ 1/2) (hr : r ≤ q/4) (hγ : 0 < γ) (hγ' : γ ≤ 1/8)
    (hk : 0 ≤ k) (ha : 0 ≤ A) :
    π * finrank ℝ V ≤ cost + π*weyl d*vol F -
      (netGain ε q r γ - 11*A*(2*α*H^(d-1))) * duration I +
      duration (partialTimes F f H I) + 13*A*B*transverse F e 1 := by
  obtain ⟨hi,heq⟩ := majorant_integral hF hb he hH hα hI (gain ε q r γ A (2*α*H^(d-1)))
    1 (m.integrable.const_mul (13*A))
  have ht := m.sampled hε hq hr hγ hγ' hk ha hi
  unfold envelope at ht
  rw [heq,integral_const_mul] at ht
  unfold gain at ht
  linarith only [ht,mul_le_mul_of_nonneg_left m.bound (show 0 ≤ 13*A by positivity)]

end Mesh
end DrumProof.Grid
