import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime

/-!
# Géométrie admissible `k = 23`, diamètre `94` (`H(23) = 94`)

Brique Lean 4 pure (`0 sorry`, `0` axiome externe) vérifiant le 23-uplet admissible minimal de diamètre `94` :
`H23 = [0, 4, 10, 12, 18, 22, 24, 28, 34, 40, 42, 48, 52, 54, 60, 64, 70, 78, 82, 84, 88, 90, 94]`.

Résultats vérifiés :
1. `H23` a `23` éléments distincts (strictement croissant), tous dans `[0, 94]`.
2. `H23` est **admissible** pour tout nombre premier `p` :
   `∀ p, Nat.Prime p → ∃ r < p, ∀ x ∈ H23, x % p ≠ r`.
3. Toute paire distincte `(x, y)` de `H23` vérifie `max x y - min x y ≤ 94 < 98 < 100`
   (aucune paire extrême à exclure, contrairement à la géométrie `k = 24`, diamètre `100`).

@domain BoundedGapSieve
@role admissible-23-tuple-certificate
@status proved
@requires none
@provides h23List, h23Set, h23List_length, h23List_nodup, h23Set_card, h23List_le_94, h23List_pair_gap_le_94, h23List_pair_gap_lt_100
@combines-with BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve

/-- Le 23-uplet admissible minimal de diamètre `94`. -/
def h23List : List ℕ :=
  [0, 4, 10, 12, 18, 22, 24, 28, 34, 40, 42, 48, 52, 54, 60, 64, 70, 78, 82, 84, 88, 90, 94]

/-- Ensemble fini associé à `h23List`. -/
def h23Set : Finset ℕ := h23List.toFinset

theorem h23List_length : h23List.length = 23 := by decide

theorem h23List_nodup : h23List.Nodup := by decide

theorem h23Set_card : h23Set.card = 23 := by decide

theorem h23List_le_94 : ∀ x ∈ h23List, x ≤ 94 := by decide

/-- Toute paire d'éléments de `h23List` est à distance au plus `94` (strictement `< 100`). -/
theorem h23List_pair_gap_le_94 :
    ∀ x ∈ h23List, ∀ y ∈ h23List, x - y ≤ 94 := by decide

theorem h23List_pair_gap_lt_100 :
    ∀ x ∈ h23List, ∀ y ∈ h23List, x - y < 100 := by
  intro x hx y hy
  exact Nat.lt_of_le_of_lt (h23List_pair_gap_le_94 x hx y hy) (by decide)

/-- Pour un premier `p`, il existe une classe modulo `p` évitée par `h23List` (cas `p ≤ 23`). -/
private theorem avoids_residue_small :
    ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23],
      ∃ r < p, ∀ x ∈ h23List, x % p ≠ r := by
  decide

/-- Tout nombre premier `p ≤ 23` appartient à la liste des neuf premiers impairs/pairs `≤ 23`. -/
private theorem prime_le_23_mem :
    ∀ p ≤ 23, Nat.Prime p → p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23] := by
  intro p hp hprime
  match p with
  | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 => decide
  | 0 | 1 | 4 | 6 | 8 | 9 | 10 | 12 | 14 | 15 | 16 | 18 | 20 | 21 | 22 =>
    norm_num at hprime
  | n + 24 => omega

/-- **Admissibilité complète de `h23List`** : pour tout nombre premier `p`,
il existe un reste `r < p` qu'aucun élément de `h23List` ne réalise modulo `p`. -/
theorem h23List_admissible :
    ∀ p : ℕ, Nat.Prime p → ∃ r < p, ∀ x ∈ h23List, x % p ≠ r := by
  intro p hprime
  by_cases hle : p ≤ 23
  · exact avoids_residue_small p (prime_le_23_mem p hle hprime)
  · have hlt : 23 < p := Nat.lt_of_not_ge hle
    have hcard_img : (h23Set.image (· % p)).card < (Finset.range p).card := by
      calc (h23Set.image (· % p)).card
          ≤ h23Set.card := Finset.card_image_le
        _ = 23 := h23Set_card
        _ < p := hlt
        _ = (Finset.range p).card := (Finset.card_range p).symm
    have hsub : h23Set.image (· % p) ⊆ Finset.range p := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt x hprime.pos)
    have hne : (Finset.range p \ h23Set.image (· % p)).Nonempty := by
      exact Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_eq_card hsub
        omega)
    rcases hne with ⟨r, hr⟩
    rw [Finset.mem_sdiff, Finset.mem_range] at hr
    refine ⟨r, hr.1, ?_⟩
    intro x hx heq
    apply hr.2
    exact Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, heq⟩

/-- Si deux positions distinctes de `h23List` sont premières pour un même décalage `n`,
leur écart est strictement positif et au plus `94` (`< 98 < 100`). -/
theorem h23_two_primes_gap_lt_100 {n x y : ℕ}
    (hx : x ∈ h23List) (hy : y ∈ h23List) (hxy : x < y) :
    (n + y) - (n + x) ≤ 94 ∧ (n + y) - (n + x) < 100 := by
  have h1 : (n + y) - (n + x) = y - x := by omega
  rw [h1]
  exact ⟨h23List_pair_gap_le_94 y hy x hx, h23List_pair_gap_lt_100 y hy x hx⟩

end TwinPrimes.BoundedGapSieve

#print axioms TwinPrimes.BoundedGapSieve.h23List_pair_gap_lt_100
#print axioms TwinPrimes.BoundedGapSieve.h23List_admissible
#print axioms TwinPrimes.BoundedGapSieve.h23_two_primes_gap_lt_100
