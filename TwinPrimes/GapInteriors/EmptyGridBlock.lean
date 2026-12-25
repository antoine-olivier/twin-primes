import Std

/-!
# Empty Grid Block of Gap

A gap of at least `m + s` between consecutive retained points contains
a closed block of `m` integers. The grid has at most `(h - 1 - m) / s` indices.

@domain GapInteriors
@role lemma
@status verified
@requires Std
@provides empty_grid_block_of_gap
@combines-with TwinPrimes.GapInteriors.GapInteriorUniform, TwinPrimes.GapInteriors.PairStrictKernel
-/

namespace TwinPrimes.GapInteriors.EmptyGridBlock

/-- A gap of at least `m + s` between consecutive retained points contains
a closed block of `m` integers. The grid has at most `(h - 1 - m) / s` indices. -/
theorem empty_grid_block_of_gap
    (R : Nat → Prop) (h m s a b : Nat)
    (_hm : 1 ≤ m) (hs : 1 ≤ s)
    (ha : 0 < a) (hab : a < b) (hb : b < h)
    (_hRa : R a) (_hRb : R b)
    (hnext : ∀ x : Nat, a < x → x < b → ¬ R x)
    (hgap : m + s ≤ b - a) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ (h - 1 - m) / s ∧
      a < j * s + 1 ∧ j * s + m < b ∧ j * s + m < h ∧
      ∀ x : Nat, j * s + 1 ≤ x → x ≤ j * s + m → ¬ R x := by
  -- The open interval exclusion suffices even for empty blocks or unretained endpoints.
  let j := (a - 1) / s + 1
  have hj : 1 ≤ j := Nat.succ_pos _
  have hlo : a ≤ j * s := by
    have hlt : a - 1 < j * s := by
      rw [Nat.mul_comm j s]
      exact Nat.lt_mul_div_succ (a - 1) hs
    omega
  have hhi : j * s ≤ a - 1 + s := by
    unfold j
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self (a - 1) s) s
  have hend : j * s + m < b := by omega
  have hcount : j ≤ (h - 1 - m) / s :=
    (Nat.le_div_iff_mul_le hs).mpr (by omega)
  refine ⟨j, hj, hcount, by omega, hend, Nat.lt_trans hend hb, ?_⟩
  intro x hx hy
  exact hnext x (by omega) (by omega)

#print axioms empty_grid_block_of_gap

end TwinPrimes.GapInteriors.EmptyGridBlock
