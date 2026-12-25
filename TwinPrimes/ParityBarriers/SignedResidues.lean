import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Affine-involution forcing on prime fields

Algebraic step from the `h1-2` campaign: over any field `K` of characteristic `≠ 2`
generated additively by `1` (in particular every prime field `𝔽_p`, `p ≥ 3`), any non-empty
predicate `S : K → Prop` closed under reflection `x ↦ 2 - x` and a periodic turn
`x ↦ b * (2 - x)` (`b ≠ 1`, `b^(n+1) = 1`) is closed under translation by `2 * (b - 1)`
and therefore forced to contain `2`.

Scope: pure field-theoretic step; prime supply and mass estimates are separate.

@domain ParityBarriers
@role affine-involution-residue-forcing
@status proved
@requires none
@provides translation, forced
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.SignedResidues

variable {K : Type*} [Field K]

theorem translation (b : K) (S : K → Prop)
    (flip : ∀ x, S x → S (2 - x))
    (turn : ∀ x, S x → S (b * (2 - x)))
    (period : ∃ n : ℕ, b * b ^ n = 1)
    (x : K) (hx : S x) :
    S (x + 2 * (b - 1)) := by
  have scale : ∀ y, S y → S (b * y) := by
    intro y hy
    simpa only [sub_sub_cancel] using turn (2 - y) (flip y hy)
  have iter : ∀ n : ℕ, S (b ^ n * (2 - x)) := by
    intro n
    induction n with
    | zero => simpa using flip x hx
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact scale _ ih
  obtain ⟨n, hn⟩ := period
  have eq : b * (2 - b ^ n * (2 - x)) = x + 2 * (b - 1) := by
    rw [mul_sub, ← mul_assoc, hn]
    ring
  exact eq ▸ turn _ (iter n)

theorem forced (b : K) (S : K → Prop) (h2 : (2 : K) ≠ 0) (hb : b ≠ 1)
    (flip : ∀ x, S x → S (2 - x))
    (turn : ∀ x, S x → S (b * (2 - x)))
    (period : ∃ n : ℕ, b * b ^ n = 1)
    (cyclic : ∀ y : K, ∃ n : ℕ, (n : K) = y)
    (start : ∃ x, S x) :
    S 2 := by
  obtain ⟨x, hx⟩ := start
  let d := 2 * (b - 1)
  have hd : d ≠ 0 := mul_ne_zero h2 (sub_ne_zero.mpr hb)
  have paths : ∀ n : ℕ, S (x + (n : K) * d) := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact translation b S flip turn period _ ih
  obtain ⟨n, hn⟩ := cyclic ((2 - x) / d)
  have last := paths n
  rw [hn, div_mul_cancel₀ _ hd] at last
  have eq : x + (2 - x) = 2 := by ring
  rwa [eq] at last

#print axioms translation
#print axioms forced

end TwinPrimes.ParityBarriers.SignedResidues
