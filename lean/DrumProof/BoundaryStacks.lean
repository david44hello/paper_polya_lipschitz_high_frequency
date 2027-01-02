-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryCell
public import DrumProof.BoundaryTrial
public import DrumProof.BoundarySum
public import DrumProof.BoundaryBalance
public import DrumProof.BoundaryScale
public import DrumProof.Stacks
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Boundary
open Phase.Channel
open scoped symmDiff
variable {d : ℕ} [NeZero (d-1)] {F : Set (E d)} {e : E d} {f : Frame e}
    {γ τ t c r w η δ κ ε ℓ x y s : ℝ} {b : Bump (d-1)}
    {V : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ V]

theorem AtRadius.total (h : AtRadius b w δ η ε γ τ c t κ r)
    (hF : Drum F) (hb : Bornology.IsBounded F) (f : Frame e) (he : ‖e‖ = 1)
    (hconv : ∀ᵐ u, Convex ℝ (sectionAt F f u)) (hs : ∀ u, sectionAt F f u ⊆ ball 0 r)
    (hdom : ∀ x, (sectionAt F f x).Nonempty → x ∈ Ioo 0 s)
    (hg : 0 < γ) (hℓ : 0 < ℓ) (hmin : 16 ≤ b.gain*ℓ) (hlen : ℓ ≤ s)
    {Q : ℝ} (hQ : 0 ≤ Q) (hmot : ∀ u : ℝ, |u| ≤ 2*ℓ → change F (u • e) ≤ Q)
    {n : ℕ} (ht : Trial F 1 n) :
    let A := credit (d-1) ε b.gain r w
    let B := penalty (d-1) ε w
    π*n ≤ (π*weyl d-A)*vol F + B*4*Q + s*(2*A*(δ*r^(d-1)) + η*r^(d-1-1)) := by
  intro A B
  let C := 2*A*(δ*r^(d-1)) + η*r^(d-1-1)
  let J := √(2+3/γ)
  have hj : √2 ≤ J := sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hcut : 3 ≤ γ*(J^2-1) := by
    rw [show J^2 = 2+3/γ from sq_sqrt (by positivity)]
    field_simp
    linarith
  have hw : 0 < w := by linarith only [h.width]
  have hB : 0 ≤ B := (penalty_pos _ h.tune.eps hw).le
  have hi := (boundary_average_integrable f hF hb he hℓ 0 s 0 A B C (π*weyl d)).2
  have hl := hℓ.trans_le hlen
  refine le_trans ?_ (boundary_total (A := A) (W := π*weyl d) (C := C)
    hF hb f he hl hdom hℓ hQ hmot hB)
  apply boundary_finish ht f he hg hj hcut hl hdom
  intro V _ hv L z hz
  have hz' : BoxUnion (∅ : Set (E d)) := ⟨∅,by simp⟩
  refine boundary_mesh hℓ (by simpa using hlen) hi he hz' ?_
  intro x y _ hxy _ hlo hhi
  exact h.cell hF hb f he hconv hs hv L hz J hℓ hmin hxy hlo hhi

open LongSlab

omit [NeZero (d-1)] in
/-- The bounded-motion proof reduces to a raw local estimate on all
convex sections and a strict one on sections occupying a fixed fraction
of the enclosing ball, in addition to the geometric inputs. -/
theorem small_motion (hd : 2 ≤ d)
    (hmono : SurfaceMono (d-1)) (hco : ParallelCoarea (d-1))
    (ha : InballArea (d-1)) (hraw : Raw (d-1)) (hgain : Gain (d-1)) :
    SmallMotion d := by
  intro R v Q hR hv hQ
  have hm : 1 ≤ d-1 := by omega
  let _ : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨b⟩ := bump_exists (d-1)
  let ℓ := max 1 (16/b.gain)
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hlp := zero_lt_one.trans_le hℓ
  have hmin : 16 ≤ b.gain*ℓ := (div_le_iff₀' b.gain_pos).mp (le_max_right _ _)
  have h2 : 1 ≤ 2*ℓ := by linarith
  obtain ⟨w,hw,hb⟩ := boundary_balance hm h2 hv hR hQ b.gain_pos
  let δ := v/4 / R^(d-1)
  obtain ⟨ε,he,hε⟩ := prepare b hmono hco ha hraw hgain hw (show 0 < δ by unfold δ; positivity)
  obtain ⟨η,a,hη,hap,hbound⟩ := hb ε he
  obtain ⟨γ,τ,c,t,κ,r₀,hg,hr₀,hs⟩ := hε η hη
  refine ⟨a,max ℓ (r₀/R),hap,hlp.trans_le (le_max_left _ _),?_⟩
  intro U e hU hvol L hL k hk hmot n hn
  obtain ⟨hkl,hkr⟩ := max_le_iff.mp hk
  have hkp := hlp.trans_le hkl
  have hLp := zero_lt_one.trans_le hL
  have hlen := hkl.trans (le_mul_of_one_le_right hkp.le hL)
  have he' := hU.2.1
  obtain ⟨f⟩ := Frame.exists_frame (by omega : 1 ≤ d) he'
  let F := dilateSet k (stretch U e L)
  obtain ⟨hF,hbd,hV,hconv,hball,hdom⟩ := boundary_scaled_stack hd hU f hLp hkp
  have hh := hs (k*R) ((div_le_iff₀ hR).mp hkr)
  have hp : modScale U e L k ≤ L*k^(d-1)*Q := by
    unfold DrumProof.motion at hmot
    have hpow : k^d = k^(d-1)*k := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [modScale,hpow]
    linarith only [mul_le_mul_of_nonneg_left hmot (show 0 ≤ L*k^(d-1) by positivity)]
  have hchange (u : ℝ) (hu : |u| ≤ 2*ℓ) :
      change F (u • e) ≤ 2*(2*ℓ)*(L*k^(d-1)*Q) :=
    (boundary_scaled_motion hU.1 he' hLp hkp h2 u hu).trans
      (mul_le_mul_of_nonneg_left hp (by positivity))
  have ht := boundary_trial (by omega : 1 ≤ d) (stretched_drum hU.1 he' hLp) hkp hn
  have hsum := hh.total hF hbd f he' hconv hball hdom hg hlp hmin hlen
    (by positivity : 0 ≤ 2*(2*ℓ)*(L*k^(d-1)*Q)) hchange ht
  have hδ : δ * (k*R)^(d-1) = v/4*k^(d-1) := by
    rw [mul_pow,mul_comm (k^_),← mul_assoc]
    unfold δ
    rw [div_mul_cancel₀ _ (by positivity)]
  have hmass : v*L*k^(d-1+1) ≤ vol F := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d),hV]
    linarith only [mul_le_mul_of_nonneg_left hvol (show 0 ≤ k^d*L by positivity)]
  have hfin := hbound k L (vol F) hkp hLp hmass
  dsimp only [credit,penalty] at hsum hfin
  rw [hδ] at hsum
  have hsc : vol F = vol (stretch U e L) * k^d :=
    (vol_dilateSet hkp _).trans (mul_comm _ _)
  rw [hsc] at hsum hfin
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hsum,hfin]

end Boundary

end DrumProof.Grid.Frequency
