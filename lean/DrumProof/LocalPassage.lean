-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LiftPassage
public import DrumProof.CoarseBasis
public import DrumProof.RankTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Phase Phase.Channel Projection ProjectionLoss Grid

variable {H D S K F W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {p : Compression D H} {q : Compression S H} {T : H →ₗ[ℝ] H}
    {t ζ γ c a : ℝ} {domain nodes : Submodule ℝ S} {L G : S → ℝ} {m n : ℕ}
    {k : Core p q K}

/-- The phase bound for a fine interval, before estimating the wall
trace and the band trace. The enlarged spaces and their defects are
constructed inside the proof. -/
theorem Localization.interval [FiniteDimensional ℝ V]
    (z : Localization k T domain L G a t ζ γ c m n)
    (ht : 0 < t) (ha : 0 < a) (hc : 0 ≤ c) (hg : 0 ≤ γ)
    (hsmall : 3*excess t γ c ζ ≤ a*t/8)
    [FiniteDimensional ℝ (LinearMap.range (T-q.free))]
    (hfinite : ∀ s : ℝ, 0 < s → ∃ d, IndexLE domain L (q.cut q.free) s d)
    (hd : IntegrableOn (fun s => (shifted domain L (q.cut q.free) s : ℝ)) (Ioo 0 t))
    (hdense : Dense (domain : Set S)) (hL : QuadraticOn (fun x : domain => L x))
    {ι : Type} (b : HilbertBasis ι ℝ S)
    (he : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ q.cut T (b i) = m • b i)
    {u w : ℝ} (hu : HasSum (fun i => ⟪q.cut T (b i),b i⟫_ℝ) u)
    (N : S →ₗ[ℝ] S) (hs : N.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪N x,x⟫_ℝ)
    (hn : ∀ x, γ*⟪N x,x⟫_ℝ ≤ 1/2*‖x‖^2)
    (hw : HasSum (fun i => ⟪N (q.cut T (b i)),b i⟫_ℝ) w)
    (P : S →ₗ[ℝ] F) (R : S →ₗ[ℝ] W) (hP : ∀ v, ‖P v‖^2 = ⟪q.cut q.free v,v⟫_ℝ)
    {C M : ℝ} (hC : LowBand.TraceBound domain P R C) (hM : 0 ≤ M)
    {h : ℝ} (hh : 0 < h) (x y : V →ₗ[ℝ] S) (hx : ∀ v, x v ∈ domain)
    (hy : ∀ v, y v ∈ domain) :
    LimitPassage (traceFamily T (q.J.comp x)) (traceFamily T (q.J.comp y))
      (localAction (γ • N) L M R h x y)
      (h * (u + 2*γ*w +
        2 * ((∫ s in Ioo (0:ℝ) t, (shifted domain L (q.cut q.free) s : ℝ)) +
          t*finrank ℝ (LinearMap.range (T-q.free)) + (1/a)*((m:ℝ)+n)) + 2*(M*C/a))) := by
  let U := LinearMap.range x ⊔ LinearMap.range y
  have hU : U ≤ domain :=
    sup_le (by rintro _ ⟨v,rfl⟩; exact hx v) (by rintro _ ⟨v,rfl⟩; exact hy v)
  have hs' : (γ • N).IsSymmetric := by
    intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,hs]
  have hn' (v : S) : 0 ≤ ⟪(γ • N) v,v⟫_ℝ ∧ ⟪(γ • N) v,v⟫_ℝ ≤ 1/2 * ‖v‖^2 := by
    rw [LinearMap.smul_apply,real_inner_smul_left]
    exact ⟨mul_nonneg hg (hp v),hn v⟩
  have hb (v : S) : 0 ≤ ⟪q.cut T v,v⟫_ℝ := by rw [q.cut_pair]; exact z.cap.positive _
  intro δ hδ
  let η := δ/(6*h)
  have hη : 0 < η := by unfold η; positivity
  have heq : η*(6*h) = δ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [Lift.enlarge b he hu.summable (q.cut_symm z.cap.symm) hb hs' hn'
    hdense hL M R hU hη] with ρ hρ
  obtain ⟨b',hdim⟩ := hρ
  have hrate := z.speed ht ha hc hg hsmall hfinite hd b he hu N hs hp hn hw P R hP hC hM
    b'.U b'.sub b'.pos.le b'.loss b'.J b'.inverse b'.defect b'.potential
  intro S' B hS
  refine Passage.mono (b'.passage z.cap hs' (fun v => (hn' v).2) hh x y
    (fun v => (show LinearMap.range x ≤ U from le_sup_left) (LinearMap.mem_range_self x v))
    (fun v => (show LinearMap.range y ≤ U from le_sup_right) (LinearMap.mem_range_self y v))) ?_ hS
  unfold Lift.rate
  linarith only [heq,mul_le_mul_of_nonneg_left hrate hh.le,mul_lt_mul_of_pos_right hdim hh]

end DrumProof.Barrier
