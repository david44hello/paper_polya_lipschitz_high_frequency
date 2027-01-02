-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SampleRate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Sample
open Module Real Filter
open scoped Topology

set_option autoImplicit false

/-- Sum the sampled rates at a common regularization and let the total
enlargement error tend to zero. -/
theorem sum_bound {n m : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ε q r γ k A mask cost : ℝ} {width bulk N bad p : Fin n → ℝ}
    (u : ∀ i : Fin n, Sample ε q r A mask (bulk i) (N i) (bad i) (p i))
    (D : V →ₗ[ℝ] (Fin m → ℝ))
    (hε : ε ≤ 1/8) (hq : q ≤ 1/2) (hr : r ≤ q/4) (hγ : 0 < γ) (hγ' : γ ≤ 1/8)
    (hk : 0 ≤ k) (ha : 0 ≤ A) (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 < width i)
    (hc : π*m + (∑ j, width j * (4*k*(u j).u.c)) ≤
      cost + ∑ j, width j * charge A mask (N j) (p j))
    (ht : ∀ ρ : ℝ, ∀ b : ∀ i, (u i).u.Enlargement (u i).nodes k γ ρ,
      π * finrank ℝ (LinearMap.ker D) ≤ ∑ i, width i * (b i).data.phaseRate) :
    π * finrank ℝ V ≤ cost + ∑ i, width i *
      (bulk i - gain ε q r γ A mask * N i + bad i + 13*A*p i) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let T := ∑ i, width i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => (hw i).le
  let η := δ / (6 * (T+1))
  have hη : 0 < η := by unfold η; positivity
  have herr : (∑ i, width i * (6*η)) ≤ δ := by
    rw [← Finset.sum_mul]
    change T * (6*η) ≤ δ
    have he : η * (6*(T+1)) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hη]
  have hall : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i : Fin n,
      ∃ b : (u i).u.Enlargement (u i).nodes k γ ρ, ρ * finrank ℝ b.U < η :=
    eventually_all.mpr fun i =>
      SectionBase.enlarge (u i).regular hε hγ hγ' (u i).withinDomain k hη
  obtain ⟨ρ,hρ⟩ := hall.exists
  choose b hdim using hρ
  let v := fun i => bulk i - gain ε q r γ A mask * N i + bad i + 13*A*p i
  have hs : π * finrank ℝ (LinearMap.ker D) ≤ ∑ i, width i *
      (v i + (4*k*(u i).u.c + 6*η) - charge A mask (N i) (p i)) := by
    refine (ht ρ b).trans (Finset.sum_le_sum fun i _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (hw i).le
    refine ((u i).rate_bound (b i) hε hq hr hγ hγ' hk ha (hp i)).trans ?_
    rw [mul_assoc 6 ρ]
    exact sub_le_sub (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hdim i).le (by norm_num)))) le_rfl
  have hm : finrank ℝ (LinearMap.range D) ≤ m := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range D)
  rw [← D.finrank_range_add_finrank_ker,Nat.cast_add,mul_add]
  have hu := add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) pi_pos.le) hs
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at hu
  change _ ≤ cost + (∑ i, width i * v i) + δ
  linarith only [hu,hc,herr]

end DrumProof.Grid.Sample
