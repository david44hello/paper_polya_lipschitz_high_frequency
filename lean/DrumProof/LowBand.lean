-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Transfer
public import DrumProof.PacketCount
public import DrumProof.ProjectionLoss
public import DrumProof.InverseCost
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Projection Phase MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace LowBand
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Submodule ℝ H} [FiniteDimensional ℝ X]
    {L : H → ℝ} {B : H →ₗ[ℝ] H} {domain : Submodule ℝ H}
    {D A M : X → ℝ} {n : ℕ}

/-- D is the compressed defect before adding the local potential A. M is the compressed
metric. Restrict only inside the finite enlargement, at the half shift. -/
theorem split (q : Pencil (fun x => -A x) M (Fin n))
    (hX : X ≤ domain) (hD : ∀ x : X, ‖B x‖^2 - L x ≤ D x)
    (hM : ∀ x : X, ⟪B x,x.val⟫_ℝ ≤ M x)
    {s : ℝ} (hs : 0 < s) {d : ℕ} (h : IndexLE domain L B (s/2) d) :
    positiveIndex (fun x => -(D x - A x) - s*M x) ≤
      d + positiveIndex (fun x => -(-A x) - s/2*M x) := by
  have he : (fun x => -(-A x) - s/2*M x) = (fun x => (-(s/2))*M x - (-A x)) := by
    funext x; ring
  rw [he,q.below_index]
  apply positiveIndex_le
  intro V hv
  let R := (q.restrict (-(s/2))).comp V.subtype
  let J := X.subtype.comp V.subtype
  let W := (LinearMap.ker R).map J
  have hi : Function.Injective J := X.subtype_injective.comp V.subtype_injective
  have hsub : W ≤ domain := by
    rintro _ ⟨x,_,rfl⟩
    exact hX x.val.property
  have hw : finrank ℝ W ≤ d := by
    apply h W inferInstance hsub
    rintro _ ⟨x,hx,rfl⟩ hn
    have hl := q.high_energy (-(s/2)) (v := x.val) (LinearMap.mem_ker.mp hx)
    have hne : x.val ≠ 0 := fun h => hn (by change (x.val : H) = 0; rw [h]; rfl)
    have hp := hv x.val x.property hne
    change ‖B x.val‖^2 + s/2 * ⟪B x.val,x.val.val⟫_ℝ < L x.val
    linarith only [hl,hp,hD x.val,mul_le_mul_of_nonneg_left (hM x.val) hs.le]
  have hd : finrank ℝ (LinearMap.ker R) = finrank ℝ W :=
    ((LinearMap.ker R).equivMapOfInjective J hi).finrank_eq
  have hr : finrank ℝ (LinearMap.range R) ≤ q.below (-(s/2)) := by
    simpa [Pencil.below,Module.finrank_pi] using Submodule.finrank_le (LinearMap.range R)
  have he' := R.finrank_range_add_finrank_ker
  omega

private theorem doubled {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun s => f (s/2)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), f (s/2)) = 2 * ∫ s in Ioi (0:ℝ), f s := by
  constructor
  · have h := integrableOn_Ioi_comp_mul_right_iff f 0 (by norm_num : (0:ℝ) < 2⁻¹)
    simpa [div_eq_mul_inv] using h.mpr (by simpa using hf)
  simpa [div_eq_mul_inv,smul_eq_mul] using
    integral_comp_mul_right_Ioi f 0 (by norm_num : (0:ℝ) < 2⁻¹)

/-- The cost of the positive potential is twice its positive trace in metric coordinates,
in addition to twice the integrated base index. -/
theorem positive_cost (p : Pencil (fun x => D x - A x) M (Fin n))
    (q : Pencil (fun x => -A x) M (Fin n))
    (hX : X ≤ domain) (hD : ∀ x : X, ‖B x‖^2 - L x ≤ D x)
    (hM : ∀ x : X, ⟪B x,x.val⟫_ℝ ≤ M x)
    (hfinite : ∀ s : ℝ, 0 < s → ∃ m, IndexLE domain L B s m)
    (hd : IntegrableOn (fun s => (shifted domain L B s : ℝ)) (Ioi 0)) :
    (Matrix.trace (correction p)).re ≤
      2 * (∫ s in Ioi (0:ℝ), (shifted domain L B s : ℝ)) +
      2 * (Matrix.trace (correction q)).re := by
  rw [correction_cost,correction_cost]
  obtain ⟨hf,hef⟩ := doubled hd
  obtain ⟨hg,heg⟩ := doubled q.speed_integrable
  rw [← hef,← heg]
  unfold IntegrableOn at hf hg
  rw [← integral_add hf hg]
  apply setIntegral_mono_on p.speed_integrable (hf.add hg) measurableSet_Ioi
  intro s hs
  have h := (exact_shifted hfinite (s/2) (half_pos hs) _).mpr le_rfl
  simp only [Pi.add_apply]
  exact_mod_cast split q hX hD hM hs h

theorem repaired_cost (R : X →ₗ[ℝ] X) (hr : ∀ x, ⟪x,x⟫_ℝ ≤ ⟪R x,x⟫_ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hb : ∀ v, 0 ≤ ⟪B v,v⟫_ℝ)
    (hloss : ∀ x ∈ X, ‖B x - X.starProjection (B x)‖ ≤ ρ * ‖x‖)
    (hX : X ≤ domain) (L : H → ℝ) (A : X → ℝ)
    (hfinite : ∀ s : ℝ, 0 < s → ∃ m, IndexLE domain L B s m)
    (hd : IntegrableOn (fun s => (shifted domain L B s : ℝ)) (Ioi 0))
    (p : Pencil (fun x : X => ⟪R (ProjectionLoss.repaired X B ρ x),ProjectionLoss.repaired X B ρ x⟫_ℝ
        - L x - A x) (fun x : X => ⟪ProjectionLoss.repaired X B ρ x,x⟫_ℝ) (Fin n))
    (q : Pencil (fun x => -A x) (fun x : X => ⟪ProjectionLoss.repaired X B ρ x,x⟫_ℝ) (Fin n)) :
    (Matrix.trace (correction p)).re ≤
      2 * (∫ s in Ioi (0:ℝ), (shifted domain L B s : ℝ)) +
      2 * (Matrix.trace (correction q)).re := by
  apply positive_cost (D := fun x : X =>
    ⟪R (ProjectionLoss.repaired X B ρ x),ProjectionLoss.repaired X B ρ x⟫_ℝ - L x)
    p q hX _ _ hfinite hd
  · intro x
    have h : ‖B x‖^2 ≤ ‖ProjectionLoss.repaired X B ρ x‖^2 :=
      ProjectionLoss.norm_sq_le_repaired hb hρ hloss x.property
    have he := hr (ProjectionLoss.repaired X B ρ x)
    rw [real_inner_self_eq_norm_sq] at he
    exact sub_le_sub (h.trans he) le_rfl
  intro x
  exact ProjectionLoss.inner_le_repaired B hρ x.property

variable {W F : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Squared Hilbert-Schmidt bound tested on finite Bessel lists in the input norm. -/
def TraceBound (domain : Submodule ℝ H) (P : H →ₗ[ℝ] F) (R : H →ₗ[ℝ] W) (C : ℝ) :=
  ∀ n (v : Fin n → H), (∀ i, v i ∈ domain) →
    (∀ a : Fin n → ℝ, ‖P (∑ i, a i • v i)‖^2 ≤ ∑ i, (a i)^2) →
      ∑ i, ‖R (v i)‖^2 ≤ C

omit [FiniteDimensional ℝ X] in
/-- Use the metric basis as a Bessel list after rescaling. This avoids any choice of
singular vectors for the uncompressed infinite-dimensional output. -/
theorem restriction_cost {P : H →ₗ[ℝ] F} {R : H →ₗ[ℝ] W} {C k c : ℝ}
    (hX : X ≤ domain) (h : TraceBound domain P R C)
    (hk : 0 ≤ k) (hc : 0 < c) (hm : ∀ x : X, c*‖P x‖^2 ≤ M x)
    (q : Pencil (fun x : X => -(k*‖R x‖^2)) M (Fin n)) :
    (Matrix.trace (correction q)).re ≤ k*C/c := by
  let e (i : Fin n) := q.coords.symm (Pi.single i 1)
  have he (i j : Fin n) : q.coords (e i) j = if j = i then 1 else 0 := by
    simp [e,Pi.single_apply]
  have hu (i : Fin n) : -q.eig i = k*‖R (e i)‖^2 := by
    have heq := q.energy (e i)
    simp [he,mul_ite] at heq
    linarith
  have hsum (a : Fin n → ℝ) : M (∑ i, a i • e i) = ∑ i, (a i)^2 := by
    rw [q.metric]
    apply Finset.sum_congr rfl
    intro i _
    simp [map_sum,map_smul,Finset.sum_apply,he,mul_ite]
  let v := fun i => Real.sqrt c • (e i : H)
  have hv (a : Fin n → ℝ) : ‖P (∑ i, a i • v i)‖^2 ≤ ∑ i, (a i)^2 := by
    have h₁ : ∑ i, a i • v i = Real.sqrt c • (↑(∑ i, a i • e i) : H) := by
      simp only [v,Submodule.coe_sum,Submodule.coe_smul,Finset.smul_sum]
      exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
    rw [h₁,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hc.le]
    exact (hm _).trans_eq (hsum a)
  have hz := h n v (fun i => hX (X.smul_mem _ (e i).property)) hv
  simp only [v,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hc.le] at hz
  rw [← Finset.mul_sum] at hz
  rw [correction,Matrix.trace_diagonal,Complex.re_sum,le_div_iff₀ hc]
  simp only [Complex.ofReal_re,hu,max_eq_left (mul_nonneg hk (sq_nonneg _)),← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hz hk]

end LowBand
end DrumProof.Grid
