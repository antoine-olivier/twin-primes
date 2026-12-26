import Mathlib.Data.Finset.Max
import TwinPrimes.H1Record156.Admissible34

/-!
# Diameter 156 is necessary for 34 admissible shifts

The exhaustiveness proof uses only primes up to 13. At every step the
surviving list contains the translated tuple, so early pruning is sound.
The kernel checks the finite computation.
-/

set_option autoImplicit false
namespace TwinPrimes.H1Record154
open TwinPrimes.H1Record156

def Admissible (T : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ r < p, ∀ x ∈ T, x % p ≠ r

private def small : List ℕ → List ℕ → Bool
  | [], s => decide (s.length < 34)
  | p :: ps, s =>
    decide (s.length < 34) ||
      (List.range (p-1)).all fun i => small ps (s.filter fun x => x % p != i+1)

private theorem sound (T : Finset ℕ) (h0 : 0 ∈ T) (ha : Admissible T)
    (ps s : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (hs : ∀ x ∈ T, x ∈ s)
    (hc : small ps s = true) : T.card < 34 := by
  have bound : T.card ≤ s.length :=
    (Finset.card_le_card (show T ⊆ s.toFinset from
      fun x hx => List.mem_toFinset.mpr (hs x hx))).trans (List.toFinset_card_le _)
  induction ps generalizing s with
  | nil => exact bound.trans_lt (of_decide_eq_true hc)
  | cons p ps ih =>
    rw [small, Bool.or_eq_true] at hc
    rcases hc with h | h
    · exact bound.trans_lt (of_decide_eq_true h)
    obtain ⟨r, hr, hmiss⟩ := ha p (hp p (by simp))
    have hr0 : 0 ≠ r := by simpa using hmiss 0 h0
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Ne.symm hr0)
    have hsub : ∀ x ∈ T, x ∈ s.filter (fun x => x % p != i+1) := by
      intro x hx
      exact List.mem_filter.mpr ⟨hs x hx, by simpa using hmiss x hx⟩
    apply ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hsub
    all_goals first
      | exact (List.all_eq_true.mp h) i (List.mem_range.mpr (by omega))
      | exact (Finset.card_le_card (show T ⊆ (s.filter fun x => x % p != i+1).toFinset
          from fun x hx => List.mem_toFinset.mpr (hsub x hx))).trans (List.toFinset_card_le _)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem exhaustive : small [2,3,5,7,11,13] (List.range 156) = true := by
  decide +kernel

theorem normalized_card_lt_34 (T : Finset ℕ) (h0 : 0 ∈ T) (ha : Admissible T)
    (hb : ∀ x ∈ T, x < 156) : T.card < 34 :=
  sound T h0 ha _ _ (by decide) (fun x hx => List.mem_range.mpr (hb x hx)) exhaustive

/-- No translation, reflection or replacement of the 34 shifts can shorten
the diameter past 156 while preserving admissibility. -/
theorem diameter_ge_156 (T : Finset ℕ) (ha : Admissible T) (hc : 34 ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T, 156 ≤ y - x := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  let a := T.min' hne
  have ham : a ∈ T := Finset.min'_mem _ _
  have low : ∀ x ∈ T, a ≤ x := fun x hx => Finset.min'_le T x hx
  let U := T.image (fun x => x - a)
  have h0 : 0 ∈ U := Finset.mem_image.mpr ⟨a, ham, Nat.sub_self a⟩
  have hu : U.card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have := low x hx
    have := low y hy
    change x - a = y - a at he
    omega
  have hau : Admissible U := by
    intro p hp
    obtain ⟨r, hr, hmiss⟩ := ha p hp
    let d := r + p - a % p
    have hda : d + a % p = r + p := Nat.sub_add_cancel (by have := Nat.mod_lt a hp.pos; omega)
    refine ⟨d % p, Nat.mod_lt _ hp.pos, ?_⟩
    intro z hz he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    apply hmiss x hx
    calc
      x % p = (x - a + a) % p := by rw [Nat.sub_add_cancel (low x hx)]
      _ = (d % p + a % p) % p := by rw [Nat.add_mod (x - a), he]
      _ = (d + a % p) % p := Nat.mod_add_mod _ _ _
      _ = r := by rw [hda, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  by_contra! h
  have hb : ∀ z ∈ U, z < 156 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact h a ham x hx
  exact (not_lt.mpr (hu.symm ▸ hc : 34 ≤ U.card)) (normalized_card_lt_34 U h0 hau hb)

theorem diameter_34_exact :
    (∃ T : Finset ℕ, Admissible T ∧ T.card = 34 ∧ ∀ x ∈ T, ∀ y ∈ T, y - x ≤ 156) ∧
    (∀ T : Finset ℕ, Admissible T → 34 ≤ T.card → ∃ x ∈ T, ∃ y ∈ T, 156 ≤ y - x) :=
  ⟨⟨h34Set, h34Set_admissible, h34Set_card, fun x hx y hy => h34Set_pair_gap_le_156 y hy x hx⟩,
    diameter_ge_156⟩

#print axioms diameter_34_exact
end TwinPrimes.H1Record154
