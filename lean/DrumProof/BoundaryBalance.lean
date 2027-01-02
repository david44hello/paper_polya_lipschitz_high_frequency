-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LayerPacking
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real

/-- Choose the packing width before the error tolerance, then split the
remaining gain between the boundary error and the positive lower bound. -/
theorem boundary_balance {m : ℕ} (hm : 1 ≤ m) {l v R Q p : ℝ}
    (hl : 1 ≤ l) (hv : 0 < v) (hR : 0 < R) (hQ : 0 < Q) (hp : 0 < p) :
    ∃ w : ℝ, 4 ≤ w ∧ ∀ ε : ℝ, 0 < ε → ∃ η a : ℝ, 0 < η ∧ 0 < a ∧
    ∀ k L V : ℝ, 0 < k → 0 < L → v*L*k^(m+1) ≤ V →
      let A := ε*p/4/(4*(k*R/w)*(packVolume m*(8*w)^m))
      let B := 100*ε/(packVolume m*(w/8)^m)
      π*a*L*k^m ≤ A*V - k*L*(2*A*(v/4*k^m) + η*(k*R)^(m-1)) - B*8*l*(L*k^m*Q) := by
  let T := 100*(64:ℝ)^m*8*l*Q
  let g := p*v/(16*R)
  have hg : 0 < g := by unfold g; positivity
  let w := max 4 (4*T/g)
  have hw : 4 ≤ w := le_max_left _ _
  have hw' : 0 < w := by linarith
  have hwide : 4*T ≤ w*g := (div_le_iff₀ hg).mp (le_max_right _ _)
  refine ⟨w,hw,?_⟩
  intro ε he
  have hpack := pack_pos m
  have hl' : 0 < l := by linarith
  let D := 100*ε/(packVolume m*(w/8)^m)*8*l*Q
  have hD : 0 < D := by unfold D; positivity
  let η := D/2/R^(m-1)
  let a := D/2/π
  have hη : η*R^(m-1) = D/2 := div_mul_cancel₀ _ (by positivity)
  have ha : π*a = D/2 := mul_div_cancel₀ _ pi_pos.ne'
  refine ⟨η,a,by unfold η; positivity,by unfold a; positivity,?_⟩
  intro k L V hk hL hV A B
  have hA : 0 < A := by unfold A; positivity
  have hgain : 4*D ≤ A*k*v := by
    calc
      4*D = 4*T * (ε/(packVolume m*(8*w)^m)) := by
        unfold D T
        rw [show 8*w = 64*(w/8) by ring,mul_pow]
        field_simp
      _ ≤ w*g * (ε/(packVolume m*(8*w)^m)) := mul_le_mul_of_nonneg_right hwide (by positivity)
      _ = A*k*v := by
        unfold A g
        field_simp
        ring
  have herr : k*(η*(k*R)^(m-1)) = D/2*k^m := by
    calc
      k*(η*(k*R)^(m-1)) = η*R^(m-1)*(k^(m-1)*k) := by rw [mul_pow]; ring
      _ = D/2*k^m := by rw [hη,← pow_succ,Nat.sub_add_cancel hm]
  have hcost : B*8*l*(L*k^m*Q) = D*(L*k^m) := by
    change B*8*l*(L*k^m*Q) = B*8*l*Q*(L*k^m)
    ring
  rw [ha,hcost]
  rw [pow_succ] at hV
  linarith only [mul_le_mul_of_nonneg_left hV hA.le,
    mul_le_mul_of_nonneg_right hgain (show 0 ≤ L*k^m by positivity),
    congrArg (fun x => x*L) herr]

end DrumProof.Grid.Frequency
