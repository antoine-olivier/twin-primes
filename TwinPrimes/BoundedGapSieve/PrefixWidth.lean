import Std

/-!
# Arbitrary-depth prefix width cuts and gap amplification

Inductive combinatorial model for recursive factor-width splitting:
- `capacity` splits any `Good (j + k + 1) W xs` list into a `Cut xs ys zs` fitting any
  target split `u + v = mass xs + W` while preserving `Good j W ys` and `Good k W zs`.
- `allDepths` iterates `capacity` to arbitrary request depth `n`.
- `initial` and `grow` prove the inductive hole-amplification sharpness step.

Scope: discrete natural-number model; real logarithms and prime supplies are external.

@domain BoundedGapSieve
@role prefix-width-amplification
@status proved
@requires none
@provides mass, Good, Fits, capacity, Requests, allDepths, Insert, BoundedBy
@combines-with BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.PrefixWidth

def mass : List Nat → Nat
  | [] => 0
  | a :: xs => a + mass xs

def Good (l W : Nat) : List Nat → Prop
  | [] => True
  | a :: xs => l * a ≤ mass xs + W ∧ Good l W xs

inductive Cut : List Nat → List Nat → List Nat → Prop where
  | nil : Cut [] [] []
  | leftPart {a : Nat} {xs ys zs : List Nat} : Cut xs ys zs → Cut (a :: xs) (a :: ys) zs
  | second {a : Nat} {xs ys zs : List Nat} : Cut xs ys zs → Cut (a :: xs) ys (a :: zs)

def Fits (W u : Nat) (xs : List Nat) : Prop :=
  mass xs ≤ u ∧ u ≤ mass xs + W

theorem capacity (j k W : Nat) (xs : List Nat) (u v : Nat)
    (hp : Good (j + k + 1) W xs) (hs : u + v = mass xs + W) :
    ∃ ys zs, Cut xs ys zs ∧ Fits W u ys ∧ Fits W v zs ∧
        Good j W ys ∧ Good k W zs := by
  induction xs generalizing u v with
  | nil =>
    refine ⟨[], [], Cut.nil, ?_, ?_, True.intro, True.intro⟩ <;>
      simp only [Fits, mass] at * <;> omega
  | cons a xs ih =>
    change (j + k + 1) * a ≤ mass xs + W ∧ Good (j + k + 1) W xs at hp
    obtain ⟨ha, hp⟩ := hp
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at ha
    change u + v = a + mass xs + W at hs
    by_cases hj : j * a + a ≤ u
    · have hsum : u - a + v = mass xs + W := by omega
      obtain ⟨ys, zs, hcut, hy, hz, hj', hk'⟩ := ih (u - a) v hp hsum
      refine ⟨a :: ys, zs, Cut.leftPart hcut, ?_, hz, ?_, hk'⟩
      · change a + mass ys ≤ u ∧ u ≤ a + mass ys + W
        unfold Fits at hy
        omega
      · change j * a ≤ mass ys + W ∧ Good j W ys
        unfold Fits at hy
        exact ⟨by omega, hj'⟩
    · have hk : k * a + a ≤ v := by omega
      have hsum : u + (v - a) = mass xs + W := by omega
      obtain ⟨ys, zs, hcut, hy, hz, hj', hk'⟩ := ih u (v - a) hp hsum
      refine ⟨ys, a :: zs, Cut.second hcut, hy, ?_, hj', ?_⟩
      · change a + mass zs ≤ v ∧ v ≤ a + mass zs + W
        unfold Fits at hz
        omega
      · change k * a ≤ mass zs + W ∧ Good k W zs
        unfold Fits at hz
        exact ⟨by omega, hk'⟩

def Requests (W : Nat) : Nat → Nat → List Nat → Prop
  | 0, _, _ => True
  | n + 1, l, xs =>
    ∀ j k u v : Nat, j + k + 1 = l → u + v = mass xs + W →
      ∃ ys zs, Cut xs ys zs ∧ Fits W u ys ∧ Fits W v zs ∧
        Requests W n j ys ∧ Requests W n k zs

theorem allDepths (W n l : Nat) (xs : List Nat)
    (hp : Good l W xs) : Requests W n l xs := by
  induction n generalizing l xs with
  | zero => exact True.intro
  | succ n ih =>
    intro j k u v he hs
    subst l
    obtain ⟨ys, zs, hc, hy, hz, ha, hb⟩ := capacity j k W xs u v hp hs
    exact ⟨ys, zs, hc, hy, hz, ih j ys ha, ih k zs hb⟩

def Insert (W a : Nat) (S : Nat → Prop) (x : Nat) : Prop :=
  S x ∨ ∃ t, S t ∧ a ≤ t + W ∧ x = t + a

def BoundedBy (u : Nat) (S : Nat → Prop) : Prop := ∀ x, S x → x ≤ u
def Hole (u g : Nat) (S : Nat → Prop) : Prop := ∀ x, S x → u < x → u + g ≤ x

theorem initial {S : Nat → Prop} {W u a y : Nat} (h : BoundedBy u S)
    (hw : W + 2 = 2 * y) (ha : 2 * a = u + 2 * y) : Hole u 2 (Insert W a S) := by
  intro x hx hu
  rcases hx with hx | ⟨t, _, ht, hx⟩
  · have := h x hx
    omega
  · omega

theorem grow {S : Nat → Prop} {W u a b c g : Nat}
    (hu : BoundedBy (u + a) S) (hg : Hole u g S)
    (hb : u + a + g + W ≤ b + b) (hc : c = u + a + W + 1)
    (he : u + 2 * a + b + 1 = c + u + a) :
    Hole (u + 2 * a + b) (g + 1) (Insert W c (Insert W b (Insert W a S))) := by
  have hide : Hole (u + a) g (Insert W b (Insert W a S)) := by
    intro x hx ht
    rcases hx with (hx | ⟨t, hy, _, hx⟩) | ⟨t, _, hy, hx⟩
    · have := hu x hx
      omega
    · have := hg t hy (by omega)
      omega
    · omega
  intro x hx ht
  rcases hx with ((hx | ⟨t, hy, _, hx⟩) | ⟨t, hy, _, hx⟩) | ⟨t, hy, hw, hx⟩
  · have := hu x hx
    omega
  · have := hu t hy
    omega
  · rcases hy with hy | ⟨s, hz, _, heq⟩
    · have := hu t hy
      omega
    · have := hu s hz
      omega
  · have := hide t hy (by omega)
    omega

#print axioms capacity
#print axioms allDepths
#print axioms initial
#print axioms grow

end TwinPrimes.BoundedGapSieve.PrefixWidth
