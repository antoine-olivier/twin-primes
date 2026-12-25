import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime

/-!
# Admissible Geometry `k = 34`, Diameter `156` (`H(34) ≤ 156`)

Pure Lean 4 module (`0 sorry`, `0` external axioms, `0 native_decide`) verifying
the admissible 34-tuple of diameter `156` from Jihao Liu (`liuxiv:2612.0029v6`, Lemma 2.1, p. 5):
`H34 = [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156]`.

Verified results:
1. `H34` has `34` distinct elements, all within `[0, 156]`.
2. Every pair `(x, y)` in `H34` (as `List` or `Finset`) satisfies `x - y ≤ 156`.
3. `H34` (as `List` or `Finset`) is **admissible** for every prime `p`:
   `∀ p, Nat.Prime p → ∃ r < p, ∀ x ∈ H34, x % p ≠ r`.

@domain H1Record156
@role admissible-34-tuple-certificate
@status proved
@requires none
@provides h34List, h34Set, h34List_length, h34List_nodup, h34Set_card, h34List_le_156, h34Set_le_156, h34List_pair_gap_le_156, h34Set_pair_gap_le_156, h34List_admissible, h34Set_admissible
@combines-with H1Record156
-/

namespace TwinPrimes.H1Record156

/-- Admissible 34-tuple of diameter `156` (Liu, `liuxiv:2612.0029v6`, Lemma 2.1, p. 5). -/
def h34List : List ℕ :=
  [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156]

/-- Finite set associated with `h34List`. -/
def h34Set : Finset ℕ := h34List.toFinset

theorem h34List_length : h34List.length = 34 := by decide

theorem h34List_nodup : h34List.Nodup := by decide

theorem h34Set_card : h34Set.card = 34 := by
  rw [h34Set, List.toFinset_card_of_nodup h34List_nodup, h34List_length]

theorem h34List_le_156 : ∀ x ∈ h34List, x ≤ 156 := by decide

theorem h34Set_le_156 : ∀ x ∈ h34Set, x ≤ 156 := by
  intro x hx
  exact h34List_le_156 x (List.mem_toFinset.mp hx)

/-- Every pair of elements in `h34List` satisfies `x - y ≤ 156`. -/
theorem h34List_pair_gap_le_156 :
    ∀ x ∈ h34List, ∀ y ∈ h34List, x - y ≤ 156 := by
  intro x hx y _
  exact le_trans (Nat.sub_le x y) (h34List_le_156 x hx)

/-- Every pair of elements in `h34Set` satisfies `x - y ≤ 156`. -/
theorem h34Set_pair_gap_le_156 :
    ∀ x ∈ h34Set, ∀ y ∈ h34Set, x - y ≤ 156 := by
  intro x hx y _
  exact le_trans (Nat.sub_le x y) (h34Set_le_156 x hx)

/-- For a prime `p ≤ 34`, there exists a residue class modulo `p` avoided by `h34List`. -/
private theorem avoids_residue_small :
    ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31],
      ∃ r < p, ∀ x ∈ h34List, x % p ≠ r := by
  intro p hp
  rcases (by simpa using hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨
      p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨9, by decide, by decide⟩
  · exact ⟨11, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩

/-- Every prime `p ≤ 34` belongs to the list of the eleven primes `≤ 34`. -/
private theorem prime_le_34_mem :
    ∀ p ≤ 34, Nat.Prime p → p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] := by
  intro p hp hprime
  match p with
  | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 => decide
  | 0 | 1 | 4 | 6 | 8 | 9 | 10 | 12 | 14 | 15 | 16 | 18 | 20
  | 21 | 22 | 24 | 25 | 26 | 27 | 28 | 30 | 32 | 33 | 34 =>
    norm_num at hprime
  | n + 35 => omega

/-- **Full admissibility of `h34List`**: for every prime `p`,
there exists a residue `r < p` not realized modulo `p` by any element of `h34List`. -/
theorem h34List_admissible :
    ∀ p : ℕ, Nat.Prime p → ∃ r < p, ∀ x ∈ h34List, x % p ≠ r := by
  intro p hprime
  by_cases hle : p ≤ 34
  · exact avoids_residue_small p (prime_le_34_mem p hle hprime)
  · have hlt : 34 < p := Nat.lt_of_not_ge hle
    have hcard_img : (h34Set.image (· % p)).card < (Finset.range p).card := by
      calc (h34Set.image (· % p)).card
          ≤ h34Set.card := Finset.card_image_le
        _ = 34 := h34Set_card
        _ < p := hlt
        _ = (Finset.range p).card := (Finset.card_range p).symm
    have hsub : h34Set.image (· % p) ⊆ Finset.range p := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt x hprime.pos)
    have hne : (Finset.range p \ h34Set.image (· % p)).Nonempty := by
      exact Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_eq_card hsub
        omega)
    rcases hne with ⟨r, hr⟩
    rw [Finset.mem_sdiff, Finset.mem_range] at hr
    refine ⟨r, hr.1, ?_⟩
    intro x hx heq
    apply hr.2
    exact Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, heq⟩

/-- **Full admissibility of `h34Set`**: for every prime `p`,
there exists a residue `r < p` not realized modulo `p` by any element of `h34Set`. -/
theorem h34Set_admissible :
    ∀ p : ℕ, Nat.Prime p → ∃ r < p, ∀ x ∈ h34Set, x % p ≠ r := by
  intro p hp
  rcases h34List_admissible p hp with ⟨r, hr, hfor⟩
  refine ⟨r, hr, ?_⟩
  intro x hx
  exact hfor x (List.mem_toFinset.mp hx)

end TwinPrimes.H1Record156

#print axioms TwinPrimes.H1Record156.h34List_admissible
