import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.Algebra.Order.Field.Basic
@provides: ratio, Side, Legal, Reach, insert_eq, insert_bound, Reach.legal, normalize, triple, direct, selected_start, weighted_call
@combines-with: Support, GreedyChainCut, PascadiPlacement

Ratio invariant for reviews/optwu.md. All variables range over a linearly
ordered field. The inequalities include boundary points by continuity of
the algebraic expressions. Mark admissibility and sieve estimates are external.
-/
namespace OptWu
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {w d r s v A B V x x₁ x₂ x₃ z : K}

def ratio (w d : K) := (1 - w) / d

theorem insert_eq (hd : 0 < d) (hr : r < d) :
    ratio (w+r) (d-r) = ratio w d + (ratio w d - 1) * (r/(d-r)) := by
  have hp := sub_pos.mpr hr
  unfold ratio
  field_simp
  ring

/-- The extra slack is nonnegative even at the boundary R = 2. -/
theorem insert_bound (hd : 0 < d) (hR : 2 ≤ ratio w d)
    (hr : 0 ≤ r) (hhalf : 2*r ≤ d) :
    0 < d-r ∧ 0 ≤ r/(d-r) ∧ r/(d-r) ≤ 1 ∧
    2 + r/(d-r) ≤ ratio (w+r) (d-r) := by
  have hp : 0 < d-r := by linarith
  have hv := div_nonneg hr hp.le
  refine ⟨hp, hv, (div_le_iff₀ hp).2 (by linarith), ?_⟩
  rw [insert_eq hd (by linarith)]
  nlinarith only [hR, mul_nonneg (sub_nonneg.mpr hR) hv]

inductive Side where
  | lower
  | upper

def Legal : Side → K → K → K → Prop
  | .lower, w, d, s => 0 < d ∧ 0 ≤ s ∧ 2*s ≤ 1 ∧ 2 ≤ ratio w d
  | .upper, w, d, v => 0 < d ∧ 0 ≤ v ∧ v ≤ 1 ∧ 2+v ≤ ratio w d

/-- Finite call paths. Delay arguments and band endpoints are fractions of d.
The upper-to-lower delay includes the P(A) term by taking r ≤ A*d.
The last constructor permits an earlier row of the running maximum. -/
inductive Reach : Side → K → K → K → Prop where
  | start {side : Side} {w d s : K} (h : Legal side w d s) : Reach side w d s
  | first {w d s r : K} (p : Reach .lower w d s) (hr : 0 ≤ r) (h : r ≤ s*d) :
      Reach .upper (w+r) (d-r) (r/(d-r))
  | second {w d v r : K} (p : Reach .upper w d v) (hr : 0 ≤ r)
      (h : r ≤ v*d) (hc : 3*r ≤ d) :
      Reach .lower (w+r) (d-r) (r/(d-r))
  | weighted {w d v A x B : K} (p : Reach .upper w d v)
      (ha : 0 < A) (hl : A ≤ x) (hb : x ≤ B) (hv : B ≤ v)
      (hh : 2*B < 1) (hc : 2*A+B < 1) :
      Reach .lower (w+x*d) (d-x*d) (A/(1-x))
  | earlier {w d v V : K} (p : Reach .upper w d v) (hz : 0 ≤ V) (hv : V ≤ v) :
      Reach .upper w d V

theorem Reach.legal {side : Side} (p : Reach side w d s) : Legal side w d s := by
  induction p with
  | start h => exact h
  | @first w d s r _ hr h ih =>
    obtain ⟨hd, _, hs, hR⟩ := ih
    have hh : 2*r ≤ d := by nlinarith only [h, mul_le_mul_of_nonneg_right hs hd.le]
    obtain ⟨hp, hz, hv, hq⟩ := insert_bound hd hR hr hh
    exact ⟨hp, hz, hv, hq⟩
  | @second w d v r _ hr _ hc ih =>
    obtain ⟨hd, hv, _, hR⟩ := ih
    obtain ⟨hp, hz, _, hq⟩ := insert_bound hd (show 2 ≤ ratio w d by linarith)
      hr (by linarith)
    have hmul := div_mul_cancel₀ r hp.ne'
    refine ⟨hp, hz, ?_, by linarith⟩
    exact le_of_mul_le_mul_right (by linarith only [hmul, hc]) hp
  | @weighted w d v A x B _ ha hl hb _ hh hc ih =>
    obtain ⟨hd, hv, _, hR⟩ := ih
    have hxd : 0 ≤ x*d := mul_nonneg (ha.le.trans hl) hd.le
    have hh' : 2*(x*d) ≤ d := by
      have hx : 2*x ≤ 1 := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hx hd.le]
    obtain ⟨hp, hz, _, hq⟩ := insert_bound hd (show 2 ≤ ratio w d by linarith) hxd hh'
    have hx : 0 < 1-x := by linarith
    have hmul := div_mul_cancel₀ A hx.ne'
    refine ⟨hp, div_nonneg ha.le hx.le, ?_, by linarith⟩
    exact le_of_mul_le_mul_right (by linarith only [hmul, hc, hb]) hx
  | earlier _ hz hv ih =>
    obtain ⟨hd, _, hu, hR⟩ := ih
    exact ⟨hd, hz, hv.trans hu, by linarith⟩

omit [IsStrictOrderedRing K] in
/-- Conversion from the absolute argument in Sharp (11). -/
theorem normalize (hd : 0 < d) (hx : 0 < x₂) :
    (1-w-d*(x₁+x₂+x₃))/(d*x₂) = (ratio w d-x₁-x₂-x₃)/x₂ := by
  unfold ratio
  field_simp
  ring

/-- z is any right endpoint covering x₂ within the row. -/
theorem triple (p : Reach .upper w d v) (hv : V ≤ v) (hb : B ≤ V)
    (hh : 2*B < 1) (hx : 0 < x₂) (h₁ : x₁ ≤ x₂) (h₂ : x₂ ≤ x₃)
    (h₃ : x₃ ≤ B) (hl : x₂ ≤ z) (hu : z ≤ B) :
    2 < 2/B-2 ∧ 2/B-2 ≤ (2+V-B)/z-2 ∧
    (2+V-B)/z-2 ≤ (1-w-d*(x₁+x₂+x₃))/(d*x₂) := by
  obtain ⟨hd, _, _, hR⟩ := p.legal
  have hz := hx.trans_le hl
  have hB := hz.trans_le hu
  have hn : 0 ≤ 2+V-B := by linarith
  rw [normalize hd hx]
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hB]
    linarith
  · have h₄ : 2/B ≤ (2+V-B)/B := (div_le_div_of_nonneg_right (by linarith) hB.le)
    have h₅ := div_le_div_of_nonneg_left hn hz hu
    linarith
  · have h₄ := div_le_div_of_nonneg_left hn hx hl
    refine le_trans (show (2+V-B)/z-2 ≤ (2+V-B)/x₂-2 by linarith) ?_
    rw [le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne']
    linarith

theorem direct (p : Reach .upper w d v) (hv : V ≤ v) (hV : 0 < V) :
    3 ≤ 1+2/V ∧ 1+2/V ≤ ratio w d / V := by
  obtain ⟨_, _, hu, hR⟩ := p.legal
  constructor
  · have h : 2 ≤ 2/V := (le_div_iff₀ hV).2 (by linarith)
    linarith
  · rw [le_div_iff₀ hV, add_mul, div_mul_cancel₀ _ hV.ne']
    linarith

/-- Extra (7) gives an initial lower state, including reduced allowances. -/
theorem selected_start {H : K} (hx : x ≤ w) (hH : 2*H ≤ 1+x)
    (hd : 0 < d) (ha : d ≤ H-w) (hz : 0 ≤ z) (hc : 2*z ≤ d) :
    Reach .lower w d (z/d) := by
  apply Reach.start
  have hm := div_mul_cancel₀ z hd.ne'
  refine ⟨hd, div_nonneg hz hd.le, ?_, ?_⟩
  · exact le_of_mul_le_mul_right (by linarith only [hm, hc]) hd
  · unfold ratio
    exact (le_div_iff₀ hd).2 (by linarith)

omit [IsStrictOrderedRing K] in
/-- In particular A = x gives the delay argument at r = x*d. -/
theorem fraction_eq (hd : 0 < d) : A*d/(d-x*d) = A/(1-x) := by
  rw [show d-x*d = (1-x)*d by ring]
  exact mul_div_mul_right _ _ hd.ne'

/-- The weighted lower call has absolute cutoff A*d at or below its new mark. -/
theorem weighted_call (p : Reach .upper w d v)
    (ha : 0 < A) (hl : A ≤ x) (hb : x ≤ B) (hv : B ≤ v)
    (hh : 2*B < 1) (hc : 2*A+B < 1) :
    A*d ≤ x*d ∧ 2*(x*d) < d ∧ Legal .lower (w+x*d) (d-x*d) (A*d/(d-x*d)) := by
  have hd : 0 < d := p.legal.1
  refine ⟨mul_le_mul_of_nonneg_right hl hd.le, ?_, ?_⟩
  · have hx : 2*x < 1 := by linarith
    nlinarith only [mul_lt_mul_of_pos_right hx hd]
  · rw [fraction_eq hd]
    exact (Reach.weighted p ha hl hb hv hh hc).legal

#print axioms selected_start
#print axioms fraction_eq
#print axioms weighted_call
#print axioms insert_eq
#print axioms insert_bound
#print axioms Reach.legal
#print axioms normalize
#print axioms triple
#print axioms direct
end OptWu
