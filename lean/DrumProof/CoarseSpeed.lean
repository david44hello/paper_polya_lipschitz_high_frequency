-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoarseIntegral
public import DrumProof.KineticTrace
public import DrumProof.LowBand
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Phase Projection ProjectionLoss Grid MeasureTheory Set
open scoped InnerProductSpace

variable {H D S K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {p : Compression D H} {q : Compression S H} {T : H →ₗ[ℝ] H}
    {t ζ γ c a : ℝ} {domain : Submodule ℝ S} {L G : S → ℝ} {m n : ℕ}
    {k : Core p q K}

theorem Localization.finite_index (_z : Localization k T domain L G a t ζ γ c m n)
    [FiniteDimensional ℝ (LinearMap.range (T-q.free))]
    (hfinite : ∀ s : ℝ, 0 < s → ∃ d, IndexLE domain L (q.cut q.free) s d) :
    ∀ s : ℝ, 0 < s → ∃ d, IndexLE domain L (q.cut T) s d := by
  intro s hs
  obtain ⟨hf,_⟩ := cut_rank q (T := T) (B := q.free)
  obtain ⟨d,hd⟩ := hfinite s hs
  exact ⟨_,perturb_index (B := q.cut T) hd⟩

theorem band_weight {N B : S →ₗ[ℝ] S} {ι : Type} {b : HilbertBasis ι ℝ S} {u v : ℝ}
    (γ : ℝ) (hu : HasSum (fun i => ⟪B (b i),b i⟫_ℝ) u)
    (hv : HasSum (fun i => ⟪N (B (b i)),b i⟫_ℝ) v) :
    HasSum (fun i => ⟪kineticWeight (γ • N) (B (b i)),b i⟫_ℝ) (u + 2*γ*v) := by
  convert hu.add (hv.mul_left (2*γ)) using 1
  funext i
  change ⟪B (b i) + (2:ℝ) • (γ • N (B (b i))),b i⟫_ℝ =
    ⟪B (b i),b i⟫_ℝ + 2*γ*⟪N (B (b i)),b i⟫_ℝ
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,mul_assoc]

variable {F W : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The finite section speed in B4, with the two kinds of restriction conditions,
the small-shift integral, the regularization and the local potential recorded separately. -/
theorem Localization.speed (z : Localization k T domain L G a t ζ γ c m n)
    (ht : 0 < t) (ha : 0 < a) (hc : 0 ≤ c) (hg : 0 ≤ γ)
    (hsmall : 3*excess t γ c ζ ≤ a*t/8)
    [FiniteDimensional ℝ (LinearMap.range (T-q.free))]
    (hfinite : ∀ s : ℝ, 0 < s → ∃ d, IndexLE domain L (q.cut q.free) s d)
    (hd : IntegrableOn (fun s => (shifted domain L (q.cut q.free) s : ℝ)) (Ioo 0 t))
    {ι : Type} (b : HilbertBasis ι ℝ S)
    (he : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ q.cut T (b i) = m • b i)
    {u w : ℝ} (hu : HasSum (fun i => ⟪q.cut T (b i),b i⟫_ℝ) u)
    (N : S →ₗ[ℝ] S) (hs : N.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪N x,x⟫_ℝ)
    (hn : ∀ x, γ*⟪N x,x⟫_ℝ ≤ 1/2*‖x‖^2)
    (hw : HasSum (fun i => ⟪N (q.cut T (b i)),b i⟫_ℝ) w)
    (P : S →ₗ[ℝ] F) (R : S →ₗ[ℝ] W) (hP : ∀ v, ‖P v‖^2 = ⟪q.cut q.free v,v⟫_ℝ)
    {C M : ℝ} (hC : LowBand.TraceBound domain P R C) (hM : 0 ≤ M)
    (U : Submodule ℝ S) [FiniteDimensional ℝ U] (hU : U ≤ domain)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ U, ‖q.cut T x - U.starProjection (q.cut T x)‖ ≤ ρ * ‖x‖)
    (J : U →ₗ[ℝ] U) (hJ : ∀ x, J x - compression U (γ • N) (J x) = x)
    {l : ℕ} (f : Pencil (fun x : U =>
      ⟪J (repaired U (q.cut T) ρ x),repaired U (q.cut T) ρ x⟫_ℝ - L x - M*‖R x‖^2)
      (fun x : U => ⟪repaired U (q.cut T) ρ x,x⟫_ℝ) (Fin l))
    (g : Pencil (fun x : U => -(M*‖R x‖^2))
      (fun x : U => ⟪repaired U (q.cut T) ρ x,x⟫_ℝ) (Fin l)) :
    LinearMap.trace ℝ U (J.comp (repaired U (q.cut T) ρ)) + (Matrix.trace (correction f)).re ≤
      u + 2*γ*w + 6*ρ*finrank ℝ U +
      2 * ((∫ s in Ioo (0:ℝ) t, (shifted domain L (q.cut q.free) s : ℝ)) +
        t*finrank ℝ (LinearMap.range (T-q.free)) + (1/a)*((m:ℝ)+n)) + 2*(M*C/a) := by
  have hs' : (γ • N).IsSymmetric := by
    intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,hs]
  have hp' (x : S) : 0 ≤ ⟪(γ • N) x,x⟫_ℝ := by
    rw [LinearMap.smul_apply,real_inner_smul_left]
    exact mul_nonneg hg (hp _)
  have hn' (x : S) : ⟪(γ • N) x,x⟫_ℝ ≤ 1/2*‖x‖^2 := by
    rw [LinearMap.smul_apply,real_inner_smul_left]
    exact hn _
  have hb (x : S) : 0 ≤ ⟪q.cut T x,x⟫_ℝ := by rw [q.cut_pair]; exact z.cap.positive _
  have h₁ := kinetic_trace_bound b he (q.cut_symm z.cap.symm) hb hs' hp' hn'
    (band_weight γ hu hw) hρ hloss J hJ
  have hlow (x : U) : a*‖P x‖^2 ≤ ⟪repaired U (q.cut T) ρ x,x⟫_ℝ := by
    rw [hP]
    apply le_trans _ (inner_le_repaired (q.cut T) hρ x.property)
    rw [q.cut_pair,q.cut_pair]
    exact z.lower _
  obtain ⟨hi,h₂⟩ := z.integrated ht ha hc hg hsmall hfinite hd
  have h₃ := LowBand.repaired_cost J (fun x => (inverse_bounds hs' hp' hn' J hJ x).1)
    hρ hb hloss hU L (fun x => M*‖R x‖^2) (z.finite_index hfinite) hi f g
  have h₄ := LowBand.restriction_cost hU hC hM ha hlow g
  linarith only [h₁,h₂,h₃,h₄]

end DrumProof.Barrier
