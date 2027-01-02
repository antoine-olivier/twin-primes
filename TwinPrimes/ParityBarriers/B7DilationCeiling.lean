-- B7DilationCeiling.lean
-- Rational (M, B) rough-pair dilation ceiling.
-- Abstract lemma: if a rational weight w = W/M differs from 1 only on a
-- z-rough twin-pair set with |w(n) - 1| ≤ 1, then for any rational function
-- F = G/B with |F(n)| ≤ 1:
--     |∑_{n ∈ [1, X]} W(n) G(n) - M · ∑_{n ∈ [1, X]} G(n)| ≤ M · B · R_c(X, z).
-- Dependencies: pure Lean 4 (0 external imports, 0 Mathlib, 0 sorry, 0 native_decide, 0 custom axioms).

namespace B7DilationCeiling

/-- Integer sum over a finite list of natural numbers. -/
def sumInt (f : Nat → Int) : List Nat → Int
  | []      => 0
  | x :: xs => f x + sumInt f xs

/-- Naive decidable primality check (reference specification). -/
def isPrimeNat (p : Nat) : Bool :=
  p ≥ 2 && (List.range' 2 (p - 2)).all (fun d => p % d != 0)

/-- An integer n is z-rough if it has no prime divisor ≤ z. -/
def isRough (z n : Nat) : Bool :=
  (List.range' 2 (z - 1)).all (fun d => !isPrimeNat d || n % d != 0)

/-- A z-rough twin pair (n, n+2): both n and n+2 have no prime divisor ≤ z. -/
def isRoughPair (z n : Nat) : Bool :=
  isRough z n && isRough z (n + 2)

/-- Number of z-rough pairs (n, n+2) in [1, X]. -/
def R_c (X z : Nat) : Nat :=
  ((List.range' 1 X).filter (isRoughPair z)).length

/-- Scaled rough-pair dilation predicate with positive denominator `M`
    (representing a rational weight `w(n) = W(n) / M`):
    - `0 < M`,
    - `W n = M` outside the `z`-rough pairs of `[1, X]`,
    - `|W n - M| ≤ M` on `[1, X]` (i.e. `|w(n) - 1| ≤ 1`). -/
def IsCM1CoreScaled (X z M : Nat) (W : Nat → Int) : Prop :=
  0 < M ∧
  (∀ n ∈ List.range' 1 X, isRoughPair z n = false → W n = (M : Int)) ∧
  (∀ n ∈ List.range' 1 X, (W n - (M : Int)).natAbs ≤ M)

/-- Scaled abstract dilation lemma (covers any rational w = W/M, F = G/B):
    |(∑ W(n)G(n)) - M·(∑ G(n))| ≤ M·B·#{n ∈ xs : rough n}. -/
theorem dilation_ceiling_scaled
    (rough : Nat → Bool) (xs : List Nat)
    (W G : Nat → Int) (M B : Nat)
    (h_eq : ∀ n ∈ xs, rough n = false → W n = (M : Int))
    (h_W  : ∀ n ∈ xs, (W n - (M : Int)).natAbs ≤ M)
    (h_G  : ∀ n ∈ xs, (G n).natAbs ≤ B) :
    (sumInt (fun n => W n * G n) xs - (M : Int) * sumInt G xs).natAbs
      ≤ M * B * (xs.filter rough).length := by
  induction xs with
  | nil => simp [sumInt]
  | cons a rest ih =>
    have h_eq_r : ∀ n ∈ rest, rough n = false → W n = (M : Int) :=
      fun n hn => h_eq n (List.mem_cons_of_mem a hn)
    have h_W_r : ∀ n ∈ rest, (W n - (M : Int)).natAbs ≤ M :=
      fun n hn => h_W n (List.mem_cons_of_mem a hn)
    have h_G_r : ∀ n ∈ rest, (G n).natAbs ≤ B :=
      fun n hn => h_G n (List.mem_cons_of_mem a hn)
    have ih' := ih h_eq_r h_W_r h_G_r
    have h_split :
        sumInt (fun n => W n * G n) (a :: rest) - (M : Int) * sumInt G (a :: rest)
          = (W a - (M : Int)) * G a
            + (sumInt (fun n => W n * G n) rest - (M : Int) * sumInt G rest) := by
      simp only [sumInt]
      have h1 : (M : Int) * (G a + sumInt G rest) = (M : Int) * G a + (M : Int) * sumInt G rest :=
        Int.mul_add (M : Int) (G a) (sumInt G rest)
      have h2 : (W a - (M : Int)) * G a = W a * G a - (M : Int) * G a :=
        Int.sub_mul (W a) (M : Int) (G a)
      rw [h1, h2]
      omega
    rw [h_split]
    have h_tri := Int.natAbs_add_le
      ((W a - (M : Int)) * G a)
      (sumInt (fun n => W n * G n) rest - (M : Int) * sumInt G rest)
    rw [Int.natAbs_mul] at h_tri
    cases hr : rough a with
    | false =>
      have hWa : W a = (M : Int) := h_eq a (List.mem_cons_self ..) hr
      have hzero : (W a - (M : Int)).natAbs = 0 := by simp [hWa]
      have hfilt : ((a :: rest).filter rough).length = (rest.filter rough).length := by
        simp [hr]
      rw [hfilt]
      rw [hzero, Nat.zero_mul, Nat.zero_add] at h_tri
      exact Nat.le_trans h_tri ih'
    | true =>
      have hprod : (W a - (M : Int)).natAbs * (G a).natAbs ≤ M * B :=
        Nat.mul_le_mul (h_W a (List.mem_cons_self ..)) (h_G a (List.mem_cons_self ..))
      have hfilt : ((a :: rest).filter rough).length = (rest.filter rough).length + 1 := by
        simp [hr]
      rw [hfilt, Nat.mul_succ]
      omega

/-- Unit case M = 1, B = 1: |∑ w(n) F(n) - ∑ F(n)| ≤ #{n ∈ xs : rough n}. -/
theorem dilation_ceiling_unit
    (rough : Nat → Bool) (xs : List Nat) (w F : Nat → Int)
    (h_eq : ∀ n ∈ xs, rough n = false → w n = 1)
    (h_w  : ∀ n ∈ xs, (w n - 1).natAbs ≤ 1)
    (h_F  : ∀ n ∈ xs, (F n).natAbs ≤ 1) :
    (sumInt (fun n => w n * F n) xs - sumInt F xs).natAbs
      ≤ (xs.filter rough).length := by
  have h := dilation_ceiling_scaled rough xs w F 1 1 h_eq h_w h_F
  simpa using h

/-- Scaled rational rough-pair dilation corollary on `[1, X]` at threshold `z`,
    for any positive integers `(M, B)` representing `w = W/M, F = G/B ∈ ℚ`:
    `|∑ W(n) G(n) - M · ∑ G(n)| ≤ M · B · R_c(X, z)`. -/
theorem b7_cm1_core_ceiling_scaled
    (X z M B : Nat) (W G : Nat → Int)
    (hW : IsCM1CoreScaled X z M W)
    (_hB : 0 < B)
    (hG : ∀ n ∈ List.range' 1 X, (G n).natAbs ≤ B) :
    (sumInt (fun n => W n * G n) (List.range' 1 X)
      - (M : Int) * sumInt G (List.range' 1 X)).natAbs
      ≤ M * B * R_c X z :=
  dilation_ceiling_scaled (isRoughPair z) (List.range' 1 X) W G M B hW.2.1 hW.2.2 hG

/-- Unit case `M = 1, B = 1` of the rough-pair dilation corollary on `[1, X]`. -/
theorem b7_cm1_core_ceiling
    (X z : Nat) (w F : Nat → Int)
    (h_eq : ∀ n ∈ List.range' 1 X, isRoughPair z n = false → w n = 1)
    (h_w  : ∀ n ∈ List.range' 1 X, (w n - 1).natAbs ≤ 1)
    (h_F  : ∀ n ∈ List.range' 1 X, (F n).natAbs ≤ 1) :
    (sumInt (fun n => w n * F n) (List.range' 1 X) - sumInt F (List.range' 1 X)).natAbs
      ≤ R_c X z := by
  have h := b7_cm1_core_ceiling_scaled X z 1 1 w F ⟨Nat.zero_lt_one, h_eq, h_w⟩ Nat.zero_lt_one h_F
  simpa using h

/-- Scaled rational filter-survival bound `(M, B)`: if
    `M · B · R_c(X, z) + E < M · |∑ G|`, then any rough-pair reweighting `W`
    satisfying `IsCM1CoreScaled X z M W` still satisfies `E < |∑ W · G|`. -/
theorem b7_filter_survival_scaled
    (X z M B E : Nat) (W G : Nat → Int)
    (hW : IsCM1CoreScaled X z M W)
    (hB : 0 < B)
    (hG : ∀ n ∈ List.range' 1 X, (G n).natAbs ≤ B)
    (h_lb : M * B * R_c X z + E < M * (sumInt G (List.range' 1 X)).natAbs) :
    E < (sumInt (fun n => W n * G n) (List.range' 1 X)).natAbs := by
  have hceil := b7_cm1_core_ceiling_scaled X z M B W G hW hB hG
  have hmul : ((M : Int) * sumInt G (List.range' 1 X)).natAbs
      = M * (sumInt G (List.range' 1 X)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have htri : ((M : Int) * sumInt G (List.range' 1 X)).natAbs
      ≤ (sumInt (fun n => W n * G n) (List.range' 1 X)).natAbs
        + (sumInt (fun n => W n * G n) (List.range' 1 X)
          - (M : Int) * sumInt G (List.range' 1 X)).natAbs := by
    have heq : (M : Int) * sumInt G (List.range' 1 X)
        = sumInt (fun n => W n * G n) (List.range' 1 X)
          + -(sumInt (fun n => W n * G n) (List.range' 1 X)
            - (M : Int) * sumInt G (List.range' 1 X)) := by
      omega
    calc ((M : Int) * sumInt G (List.range' 1 X)).natAbs
        = (sumInt (fun n => W n * G n) (List.range' 1 X)
            + -(sumInt (fun n => W n * G n) (List.range' 1 X)
              - (M : Int) * sumInt G (List.range' 1 X))).natAbs := by
          rw [← heq]
      _ ≤ (sumInt (fun n => W n * G n) (List.range' 1 X)).natAbs
            + (-(sumInt (fun n => W n * G n) (List.range' 1 X)
              - (M : Int) * sumInt G (List.range' 1 X))).natAbs :=
          Int.natAbs_add_le ..
      _ = _ := by rw [Int.natAbs_neg]
  rw [hmul] at htri
  omega

/-- Unit case `M = 1, B = 1` of the filter-survival bound. -/
theorem b7_filter_survival
    (X z E : Nat) (w F : Nat → Int)
    (h_eq : ∀ n ∈ List.range' 1 X, isRoughPair z n = false → w n = 1)
    (h_w  : ∀ n ∈ List.range' 1 X, (w n - 1).natAbs ≤ 1)
    (h_F  : ∀ n ∈ List.range' 1 X, (F n).natAbs ≤ 1)
    (h_lb : R_c X z + E < (sumInt F (List.range' 1 X)).natAbs) :
    E < (sumInt (fun n => w n * F n) (List.range' 1 X)).natAbs := by
  refine b7_filter_survival_scaled X z 1 1 E w F ⟨Nat.zero_lt_one, h_eq, h_w⟩ Nat.zero_lt_one h_F ?_
  simpa using h_lb

/-- Concrete non-vacuity, sharpness, and out-of-class witnesses:
    on `[1, 20]` with `z = 3`, the `3`-rough pairs `(n, n+2)` are `{5, 11, 17}` (`R_c = 3`). -/
def wWitness (n : Nat) : Int := if isRoughPair 3 n then 2 else 1
def fWitness (_ : Nat) : Int := 1

/-- Non-trivial rational witness `M = 2, B = 3` (`W = 4` on rough pairs, `2` elsewhere; `G = 3`). -/
def wWitnessScaled (n : Nat) : Int := if isRoughPair 3 n then 4 else 2
def gWitnessScaled (_ : Nat) : Int := 3

/-- Corrupted witness: `W(n) = 2*M + 1` on rough pairs (so `|W(n) - M| = M + 1 > M`). -/
def wCorrupted (M : Nat) (n : Nat) : Int :=
  if isRoughPair 3 n then ((2 * M + 1 : Nat) : Int) else (M : Int)

theorem b7_witness_Rc : R_c 20 3 = 3 := by decide

theorem b7_witness_sharp :
    (sumInt (fun n => wWitness n * fWitness n) (List.range' 1 20)
      - sumInt fWitness (List.range' 1 20)).natAbs = R_c 20 3 := by decide

/-- Non-trivial rational sharpness for `M = 2, B = 3`:
    `wWitnessScaled` satisfies `IsCM1CoreScaled 20 3 2`, `|gWitnessScaled| ≤ 3`,
    and attains equality `M · B · R_c(20, 3) = 2 · 3 · 3 = 18`. -/
theorem b7_witness_sharp_scaled :
    IsCM1CoreScaled 20 3 2 wWitnessScaled ∧
    (∀ n ∈ List.range' 1 20, (gWitnessScaled n).natAbs ≤ 3) ∧
    (sumInt (fun n => wWitnessScaled n * gWitnessScaled n) (List.range' 1 20)
      - (2 : Int) * sumInt gWitnessScaled (List.range' 1 20)).natAbs = 2 * 3 * R_c 20 3 := by
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

/-- Rejection of the corrupted witness (`M = 2, B = 3`, `|W(5) - M| = M + 1 = 3`):
    the corrupted weight violates `IsCM1CoreScaled 20 3 2` and strictly exceeds the
    ceiling `2 · 3 · R_c(20, 3) = 18` (attained discrepancy: `27 > 18`). -/
theorem b7_corrupted_witness_violates_ceiling :
    (wCorrupted 2 5 - (2 : Int)).natAbs = 2 + 1 ∧
    ¬ IsCM1CoreScaled 20 3 2 (wCorrupted 2) ∧
    2 * 3 * R_c 20 3 <
      (sumInt (fun n => wCorrupted 2 n * gWitnessScaled n) (List.range' 1 20)
        - (2 : Int) * sumInt gWitnessScaled (List.range' 1 20)).natAbs := by
  refine ⟨by decide, ?_, by decide⟩
  intro h
  have h5 : (wCorrupted 2 5 - (2 : Int)).natAbs ≤ 2 := h.2.2 5 (by decide)
  have hval : (wCorrupted 2 5 - (2 : Int)).natAbs = 3 := by decide
  omega

#print axioms dilation_ceiling_scaled
#print axioms dilation_ceiling_unit
#print axioms b7_cm1_core_ceiling_scaled
#print axioms b7_cm1_core_ceiling
#print axioms b7_filter_survival_scaled
#print axioms b7_filter_survival
#print axioms b7_witness_Rc
#print axioms b7_witness_sharp
#print axioms b7_witness_sharp_scaled
#print axioms b7_corrupted_witness_violates_ceiling

end B7DilationCeiling
