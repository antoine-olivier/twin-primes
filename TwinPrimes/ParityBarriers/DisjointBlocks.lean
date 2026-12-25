import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Strict decay across disjoint positive real blocks

Real squared-modulus product inequality from the `h1-2` campaign: for any non-zero
shift `(x, y) ≠ (0, 0)` and two non-empty blocks `a < b` of positive reals, equality
`∏_{i ∈ a} ((i - x)^2 + y^2) = ∏_{i ∈ a} i^2` on the lower block forces strict inequality
`∏_{j ∈ b} ((j - x)^2 + y^2) < ∏_{j ∈ b} j^2` on the upper block.

Scope: real product inequality only; no statement about determinants, primes, or asymptotics.

@domain ParityBarriers
@role disjoint-block-decay
@status proved
@requires none
@provides block, second_block_strict
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.DisjointBlocks

noncomputable def block (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 1
  | a :: as => f a * block f as

private theorem compare {f g : ℝ → ℝ} (s : List ℝ)
    (h : ∀ a ∈ s, 0 ≤ f a ∧ f a < g a) :
    0 < block g s ∧ block f s ≤ block g s ∧
      (s ≠ [] → block f s < block g s) := by
  induction s with
  | nil => simp [block]
  | cons a s ih =>
    have ha := h a (by simp)
    have ht := ih (fun i hi => h i (by simp [hi]))
    have hpos := ha.1.trans_lt ha.2
    have hlt : block f (a :: s) < block g (a :: s) := by
      change f a * block f s < g a * block g s
      exact (mul_le_mul_of_nonneg_left ht.2.1 ha.1).trans_lt
        (mul_lt_mul_of_pos_right ha.2 ht.1)
    exact ⟨mul_pos hpos ht.1, hlt.le, fun _ => hlt⟩

theorem second_block_strict {x y : ℝ} {a b : List ℝ}
    (hne : 0 < x ^ 2 + y ^ 2)
    (ha : a ≠ []) (hb : b ≠ [])
    (hpos : ∀ i ∈ a, 0 < i)
    (horder : ∀ i ∈ a, ∀ j ∈ b, i < j)
    (heq : block (fun i => (i - x) ^ 2 + y ^ 2) a =
            block (fun i => i ^ 2) a) :
    block (fun j => (j - x) ^ 2 + y ^ 2) b < block (fun j => j ^ 2) b := by
  have hex : ∃ i ∈ a, (i - x) ^ 2 + y ^ 2 ≤ i ^ 2 := by
    by_contra! h
    have hh := compare (f := fun i => i ^ 2)
      (g := fun i => (i - x) ^ 2 + y ^ 2) a
      (fun i hi => ⟨sq_nonneg _, h i hi⟩)
    exact (ne_of_lt (hh.2.2 ha)) heq.symm
  obtain ⟨i, hi, hdist⟩ := hex
  have hx : 0 < x := by
    by_contra! hz
    have hm := mul_nonpos_of_nonneg_of_nonpos (hpos i hi).le hz
    nlinarith only [hm, hne, hdist]
  apply (compare (f := fun j => (j - x) ^ 2 + y ^ 2)
    (g := fun j => j ^ 2) b ?_).2.2 hb
  intro j hj
  refine ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  have hjx := mul_lt_mul_of_pos_right (horder i hi j hj) hx
  nlinarith only [hdist, hjx]

#print axioms second_block_strict

end TwinPrimes.ParityBarriers.DisjointBlocks
