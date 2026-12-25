import Std

/-!
# Shared ternary-cone subdivision and witness engine

Inductive cone `Cone a b c` in homogeneous barycentric coordinates on the simplex vertices
`(0, 1)`, `(0, 1/2)`, `(1/2, 1/2)` under the two nonnegative integer transition matrices
`A` and `R = B ∘ A`, together with sound recursive subdivision (`safeSound`) and exact
zero-locus witness verification (`testSound`).

Used by `TwinPrimes.BoundedGapSieve.DualGate` and `TwinPrimes.BoundedGapSieve.ExponentGate`.

@domain BoundedGapSieve
@role ternary-cone-subdivision-engine
@status proved
@requires none
@provides swap, positive, Valid, positiveForm, descend, safe, safeSound, Touch
@combines-with DualGate, ExponentGate, BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.ConeSubdivision

inductive Cone : Int → Int → Int → Prop where
  | left : Cone 1 0 0
  | right : Cone 0 0 1
  | stepA {a b c : Int} : Cone a b c → Cone (a + a + b + c) (b + c) c
  | stepR {a b c : Int} : Cone a b c → Cone c (b + c) (a + a + b + c)
  | plus {a b c x y z : Int} : Cone a b c → Cone x y z → Cone (a + x) (b + y) (c + z)

theorem swap {a b c : Int} (h : Cone a b c) : Cone c b a := by
  induction h with
  | left => exact Cone.right
  | right => exact Cone.left
  | stepA h _ => exact Cone.stepR h
  | stepR h _ => exact Cone.stepA h
  | plus _ _ hx hy => exact Cone.plus hx hy

theorem positive {a b c : Int} (h : Cone a b c) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < a + b + c := by
  induction h <;> omega

def Valid (i j k : Int) : Prop :=
  ∀ a b c : Int, Cone a b c → 0 ≤ i * a + j * b + k * c

theorem positiveForm {i j k : Int} (h : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k) :
    Valid i j k := by
  intro a b c habc
  obtain ⟨ha, hb, hc, _⟩ := positive habc
  have hi := Int.mul_nonneg h.1 ha
  have hj := Int.mul_nonneg h.2.1 hb
  have hk := Int.mul_nonneg h.2.2 hc
  omega

theorem descend {i j k : Int} (ends : 0 ≤ i ∧ 0 ≤ k)
    (ha : Valid (i + i) (i + j) (i + j + k))
    (hr : Valid (k + k) (j + k) (i + j + k)) : Valid i j k := by
  intro a b c h
  induction h with
  | left => simpa using ends.1
  | right => simpa using ends.2
  | stepA h _ =>
    have w := ha _ _ _ h
    simp only [Int.add_mul, Int.mul_add] at w ⊢
    omega
  | stepR h _ =>
    have w := hr _ _ _ h
    simp only [Int.add_mul, Int.mul_add] at w ⊢
    omega
  | plus _ _ hx hy =>
    simp only [Int.mul_add]
    omega

def safe : Nat → Int → Int → Int → Bool
  | 0, i, j, k => decide (0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k)
  | n + 1, i, j, k =>
    if 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k then true
    else decide (0 ≤ i ∧ 0 ≤ k) &&
      (safe n (i + i) (i + j) (i + j + k) && safe n (k + k) (j + k) (i + j + k))

theorem safeSound {n : Nat} {i j k : Int} (h : safe n i j k = true) :
    Valid i j k := by
  induction n generalizing i j k with
  | zero =>
    simp [safe] at h
    exact positiveForm h
  | succ n ih =>
    by_cases ok : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k
    · exact positiveForm ok
    · simp only [safe, ok, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      exact descend h.1 (ih h.2.1) (ih h.2.2)

def Touch (i j k : Int) : Prop :=
  ∃ a b c : Int, Cone a b c ∧ i * a + j * b + k * c = 0

def test : List Bool → Int → Int → Int → Bool
  | [], _, _, k => decide (k = 0)
  | false :: ws, i, j, k => test ws (i + i) (i + j) (i + j + k)
  | true :: ws, i, j, k => test ws (k + k) (j + k) (i + j + k)

theorem testSound {w : List Bool} {i j k : Int} (h : test w i j k = true) :
    Touch i j k := by
  induction w generalizing i j k with
  | nil =>
    simp [test] at h
    exact ⟨0, 0, 1, Cone.right, by simp [h]⟩
  | cons t ws ih =>
    cases t with
    | false =>
      rw [test] at h
      obtain ⟨a, b, c, hc, e⟩ := ih h
      refine ⟨_, _, _, Cone.stepA hc, ?_⟩
      simp only [Int.add_mul, Int.mul_add] at e ⊢
      omega
    | true =>
      rw [test] at h
      obtain ⟨a, b, c, hc, e⟩ := ih h
      refine ⟨_, _, _, Cone.stepR hc, ?_⟩
      simp only [Int.add_mul, Int.mul_add] at e ⊢
      omega

#print axioms swap
#print axioms positive
#print axioms positiveForm
#print axioms descend
#print axioms safeSound
#print axioms testSound

end TwinPrimes.BoundedGapSieve.ConeSubdivision
