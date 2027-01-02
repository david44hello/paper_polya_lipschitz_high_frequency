-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionPrice
public import DrumProof.WallBand
public import DrumProof.PotentialPassage
import Mathlib.Tactic

@[expose] public noncomputable section
open Set MeasureTheory Module
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

namespace DrumProof.Barrier
open Phase Phase.Channel Projection ProjectionLoss Grid

variable {H S F W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {q : Compression S H} {T : H →ₗ[ℝ] H} {C : S →ₗ[ℝ] S}
    {domain nodes : Submodule ℝ S} {L : S → ℝ}
    {P : S →ₗ[ℝ] F} {R : S →ₗ[ℝ] W} {a c M ρ t : ℝ}

/-- The speed of a finite enlargement when the shifted index is known
for the compressed metric itself. Only the kinetic trace incurs a
regularization error. -/
theorem Lift.rate_of_index (d : Lift (q.cut T) C domain L M R nodes ρ)
    (hT : Cap T) (hs : C.IsSymmetric)
    (hkin : ∀ x, 0 ≤ ⟪C x,x⟫_ℝ ∧ ⟪C x,x⟫_ℝ ≤ 1/2*‖x‖^2)
    {ι : Type} (e : HilbertBasis ι ℝ S)
    (he : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ q.cut T (e i) = r • e i)
    (ht : HasSum (fun i => ⟪kineticWeight C (q.cut T (e i)),e i⟫_ℝ) t)
    (hfinite : ∀ s : ℝ, 0 < s → ∃ n, IndexLE domain L (q.cut T) s n)
    (hi : IntegrableOn (fun s => (shifted domain L (q.cut T) s : ℝ)) (Ioi 0))
    (ha : 0 < a) (hlower : ∀ v, a*‖P v‖^2 ≤ ⟪q.cut T v,v⟫_ℝ)
    (hcost : LowBand.TraceBound domain P R c) (hM : 0 ≤ M) :
    d.rate ≤ t + 2*(∫ s in Ioi (0:ℝ), (shifted domain L (q.cut T) s : ℝ)) +
      2*(M*c/a) + 6*ρ*finrank ℝ d.U := by
  have hb (v : S) : 0 ≤ ⟪q.cut T v,v⟫_ℝ := by rw [q.cut_pair]; exact hT.positive _
  have hp := fun v => (hkin v).1
  have hn := fun v => (hkin v).2
  have h₁ := kinetic_trace_bound e he (q.cut_symm hT.symm) hb hs hp hn ht
    d.pos.le d.loss d.J d.inverse
  have h₂ := LowBand.repaired_cost d.J (fun x => (inverse_bounds hs hp hn d.J d.inverse x).1)
    d.pos.le hb d.loss d.sub L (fun x => M*‖R x‖^2) hfinite hi d.defect d.potential
  have hlow (x : d.U) : a*‖P x‖^2 ≤ ⟪repaired d.U (q.cut T) ρ x,x⟫_ℝ :=
    (hlower x).trans (inner_le_repaired (q.cut T) d.pos.le x.property)
  have h₃ := LowBand.restriction_cost d.sub hcost hM ha hlow d.potential
  unfold Lift.rate
  linarith only [h₁,h₂,h₃]

/-- Pass to the limit on the nodal span using the full index integral
of the compression. The metric controls the squared low-frequency norm
with any positive factor a. -/
theorem Cap.interval_of_index [FiniteDimensional ℝ V] (hT : Cap T)
    (hs : C.IsSymmetric) (hkin : ∀ x, 0 ≤ ⟪C x,x⟫_ℝ ∧ ⟪C x,x⟫_ℝ ≤ 1/2*‖x‖^2)
    {ι : Type} (e : HilbertBasis ι ℝ S)
    (he : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ q.cut T (e i) = r • e i)
    (hsum : Summable (fun i => ⟪q.cut T (e i),e i⟫_ℝ))
    (ht : HasSum (fun i => ⟪kineticWeight C (q.cut T (e i)),e i⟫_ℝ) t)
    (hfinite : ∀ s : ℝ, 0 < s → ∃ n, IndexLE domain L (q.cut T) s n)
    (hi : IntegrableOn (fun s => (shifted domain L (q.cut T) s : ℝ)) (Ioi 0))
    (hdense : Dense (domain : Set S)) (hL : QuadraticOn (fun x : domain => L x))
    (ha : 0 < a) (hlower : ∀ v, a*‖P v‖^2 ≤ ⟪q.cut T v,v⟫_ℝ)
    (hcost : LowBand.TraceBound domain P R c) (hM : 0 ≤ M)
    {h : ℝ} (hh : 0 < h) (x y : V →ₗ[ℝ] S)
    (hx : ∀ v, x v ∈ domain) (hy : ∀ v, y v ∈ domain) :
    LimitPassage (traceFamily T (q.J.comp x)) (traceFamily T (q.J.comp y))
      (localAction C L M R h x y)
      (h * (t + 2*(∫ s in Ioi (0:ℝ), (shifted domain L (q.cut T) s : ℝ)) +
        2*(M*c/a))) := by
  let U := LinearMap.range x ⊔ LinearMap.range y
  have hU : U ≤ domain :=
    sup_le (by rintro _ ⟨v,rfl⟩; exact hx v) (by rintro _ ⟨v,rfl⟩; exact hy v)
  have hb (v : S) : 0 ≤ ⟪q.cut T v,v⟫_ℝ := by rw [q.cut_pair]; exact hT.positive _
  intro δ hδ
  let η := δ/(6*h)
  have hη : 0 < η := by unfold η; positivity
  have heq : η*(6*h) = δ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [Lift.enlarge e he hsum (q.cut_symm hT.symm) hb hs hkin
    hdense hL M R hU hη] with ρ hρ
  obtain ⟨d,hdim⟩ := hρ
  have hrate := d.rate_of_index hT hs hkin e he ht hfinite hi ha hlower hcost hM
  intro S' B hS
  refine Passage.mono (d.passage hT hs (fun v => (hkin v).2) hh x y
    (fun v => (show LinearMap.range x ≤ U from le_sup_left) (LinearMap.mem_range_self x v))
    (fun v => (show LinearMap.range y ≤ U from le_sup_right) (LinearMap.mem_range_self y v))) ?_ hS
  linarith only [heq,mul_le_mul_of_nonneg_left hrate hh.le,mul_lt_mul_of_pos_right hdim hh]

end DrumProof.Barrier

namespace DrumProof.Grid.Frequency
open Barrier Phase Phase.Channel

variable {m : ℕ} [NeZero m] {S K : Set (E m)} {hS : MeasurableSet S}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {T : FourierSpace m →ₗ[ℝ] FourierSpace m}
    [FiniteDimensional ℝ (LinearMap.range (T-hemisphere m))]
    {ν : Measure (E m)} [IsFiniteMeasure ν] {γ b M h : ℝ}

/-- Boundary passage on one section. The diagonal trace is priced on S
itself, and the defect is charged at the actual compressed metric. -/
theorem boundary_interval [FiniteDimensional ℝ V]
    (hcap : Cap T)
    (hlower : ∀ v, 1/2*⟪hemisphere m v,v⟫_ℝ ≤ ⟪T v,v⟫_ℝ)
    (hfinite : ∀ s : ℝ, 0 < s → ∃ d, Projection.IndexLE (core hS) (wallForm γ b ν)
      ((sectionMetric hS).cut T) s d)
    (hi : IntegrableOn (fun s => (shifted (core hS) (wallForm γ b ν)
      ((sectionMetric hS).cut T) s : ℝ)) (Ioi 0))
    (ho : IsOpen S) (hf : volume S ≠ ⊤) (hk : IsOpen K) (hKS : K ⊆ S)
    (htube : volume (tube K 1) ≠ ⊤) (hg : 0 ≤ γ) (hg' : γ ≤ 1/4)
    (J : ℝ) (hM : 0 ≤ M) (μ : Measure (E m)) [IsFiniteMeasure μ] (hh : 0 < h)
    (x y : V →ₗ[ℝ] sectionSpace hS)
    (hx : ∀ v, x v ∈ core hS) (hy : ∀ v, y v ∈ core hS) :
    LimitPassage (traceFamily T ((sectionMetric hS).J.comp x))
      (traceFamily T ((sectionMetric hS).J.comp y)) (wallAction γ b ν J M μ h x y)
      (h * (sectionPrice T hS +
        2*γ*(bandPrice m * (4*(vol (tube K 1) + vol (S \ K))) +
          4*finrank ℝ (LinearMap.range (T-hemisphere m))) +
        2*(∫ s in Ioi (0:ℝ), (shifted (core hS) (wallForm γ b ν)
          ((sectionMetric hS).cut T) s : ℝ)) + 4*M*(lowCost m * μ.real univ))) := by
  let _ : FiniteDimensional ℝ (LinearMap.range (T-(sectionMetric hS).free)) :=
    inferInstanceAs (FiniteDimensional ℝ (LinearMap.range (T-hemisphere m)))
  obtain ⟨ι,_,e,he,hu⟩ := section_diagonal T hcap hS hf
  obtain ⟨w,hw,hw'⟩ := wall_band_trace (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
    hS hf hk hKS htube J hcap e
  obtain ⟨P,R,hP,_,hcost,heq⟩ := wall_potential hS hf γ b ν J M μ
  have hlow (v : sectionSpace hS) : 1/2*‖P v‖^2 ≤ ⟪(sectionMetric hS).cut T v,v⟫_ℝ := by
    rw [hP,Compression.cut_pair,Compression.cut_pair]
    exact hlower _
  have hs : (γ • bandOp J hS).IsSymmetric := by
    intro u v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,
      real_inner_smul_right,band_symm J hS u v]
  have hkin (v : sectionSpace hS) : 0 ≤ ⟪(γ • bandOp J hS) v,v⟫_ℝ ∧
      ⟪(γ • bandOp J hS) v,v⟫_ℝ ≤ 1/2*‖v‖^2 := by
    rw [LinearMap.smul_apply,real_inner_smul_left]
    have hv := (real_inner_le_norm (bandOp J hS v) v).trans
      (mul_le_mul_of_nonneg_right (band_contract J hS v) (norm_nonneg v))
    rw [← sq] at hv
    exact ⟨mul_nonneg hg (band_positive J hS v),
      mul_le_mul (by linarith only [hg']) hv (band_positive J hS v) (by norm_num)⟩
  have h₀ := hcap.interval_of_index hs hkin e he hu.summable (band_weight γ hu hw)
    hfinite hi (core_dense hS ho) (wall_quad hS hf γ b ν) (by norm_num : (0:ℝ) < 1/2)
    hlow hcost hM hh x y hx hy
  rw [heq,show 2*(M*(lowCost m * μ.real univ)/(1/2)) = 4*M*(lowCost m * μ.real univ)
    by ring] at h₀
  refine h₀.mono (mul_le_mul_of_nonneg_left ?_ hh.le)
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hw' (by positivity))) le_rfl) le_rfl

end DrumProof.Grid.Frequency
