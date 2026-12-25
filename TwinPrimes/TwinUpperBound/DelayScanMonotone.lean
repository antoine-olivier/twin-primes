import Std

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Std
@provides: R, idx, delay, upper, weighted, R_mono, R_compare, delay_mono, upper_mono, upper_flat, upper_compare, rounding, cell, delay_lower
@combines-with: DepositScanRecursion, IntervalQuadrature, BuchstabSlices
-/

namespace TwinPrimes.TwinUpperBound.DelayScanMonotone

def R (S : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => R S j + S j / (j + 1)

def idx (N i : Nat) := i * N / (N - i)
def delay (N : Nat) (S : Nat → Nat) (i : Nat) := R S (idx N i)
def upper (N : Nat) (S : Nat → Nat) (i : Nat) :=
  delay N (delay N S) (min i (N / 3))

@[simp] theorem R_zero (S) : R S 0 = 0 := rfl
theorem R_step (S j) : R S (j+1) = R S j + S j / (j+1) := rfl

theorem R_mono (S) {i j : Nat} (h : i ≤ j) : R S i ≤ R S j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i ≤ j
    · exact Nat.le_trans (ih hij) (Nat.le_add_right _ _)
    · have : i = j+1 := by omega
      subst i; exact Nat.le_refl _

theorem R_compare {S T : Nat → Nat} {n : Nat} (h : ∀ j, j < n → S j ≤ T j) :
    R S n ≤ R T n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun j hj => h j (by omega)))
      (Nat.div_le_div_right (h n (by omega)))

theorem idx_mono {N i k : Nat} (h : i ≤ k) (hk : k < N) : idx N i ≤ idx N k :=
  Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right N h))
    (Nat.div_le_div_left (Nat.sub_le_sub_left h N) (by omega))

theorem idx_floor {N i : Nat} (hi : i < N) :
    idx N i * (N-i) ≤ i*N ∧ i*N < (idx N i + 1)*(N-i) := by
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [Nat.mul_comm (idx N i + 1)]
  exact Nat.lt_mul_div_succ _ (by omega)

theorem half {N i : Nat} (hN : 0 < N) (hi : i ≤ N/2) : idx N i ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N-i by omega)
  rw [Nat.mul_comm (N-i) (idx N i)]
  exact Nat.le_trans (idx_floor (by omega : i < N)).1 (Nat.mul_le_mul_right N (by omega))

theorem third {N i : Nat} (hN : 0 < N) (hi : i ≤ N/3) : idx N i ≤ N/2 := by
  have h := (idx_floor (by omega : i < N)).1
  have m := Nat.mul_le_mul_right N (show i+i ≤ N-i by omega)
  rw [Nat.add_mul] at m
  have e : (N-i) * (idx N i + idx N i) ≤ (N-i)*N := by
    rw [Nat.mul_add, Nat.mul_comm (N-i) (idx N i)]
    exact Nat.le_trans (Nat.add_le_add h h) m
  have := Nat.le_of_mul_le_mul_left e (by omega)
  omega

theorem delay_mono (S) {N i k : Nat} (h : i ≤ k) (hk : k < N) :
    delay N S i ≤ delay N S k := R_mono _ (idx_mono h hk)

theorem upper_mono (S) {N i k : Nat} (hN : 0 < N) (h : i ≤ k) :
    upper N S i ≤ upper N S k := by
  unfold upper
  apply delay_mono <;> omega

theorem upper_flat (S) {N i : Nat} (hi : N/3 ≤ i) :
    upper N S i = delay N (delay N S) (N/3) := by
  unfold upper
  rw [Nat.min_eq_right hi]

theorem upper_compare {N : Nat} (hN : 0 < N) {S T : Nat → Nat}
    (h : ∀ j, j < N → S j ≤ T j) (i : Nat) : upper N S i ≤ upper N T i := by
  unfold upper delay
  apply R_compare
  intro j hj
  have hj' := third hN (show min i (N/3) ≤ N/3 by omega)
  have hj'' := half hN (show j ≤ N/2 by omega)
  apply R_compare
  exact fun k hk => h k (by omega)

/-- A common denominator D gives exact cell weights W when W j * (j+1) = D. -/
def weighted (S W : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => weighted S W j + S j * W j

theorem rounding (S W : Nat → Nat) (D n : Nat)
    (hw : ∀ j, j < n → (j+1)*W j = D) :
    R S n * D ≤ weighted S W n ∧ weighted S W n ≤ R S n * D + n*D := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (fun j hj => hw j (by omega))
    have low := Nat.mul_le_mul_right (W n) (Nat.div_mul_le_self (S n) (n+1))
    rw [Nat.mul_assoc, hw n (by omega)] at low
    have high := Nat.mul_le_mul_right (W n)
      (Nat.le_of_lt (Nat.lt_mul_div_succ (S n) (show 0 < n+1 by omega)))
    rw [Nat.mul_comm (n+1), Nat.mul_assoc, hw n (by omega), Nat.add_mul,
        Nat.one_mul] at high
    rw [R_step, weighted, Nat.add_mul, Nat.succ_mul]
    omega

/-- At v = p/q in a cell with Nv ≤ j+1, the rectangle contribution
    is at most S j / (Nv). Both sides are cross-multiplied. -/
theorem cell (S : Nat → Nat) (N j p q : Nat) (hr : N*p ≤ (j+1)*q) :
    S j / (j+1) * (N*p) ≤ S j * q := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ hr)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right q (Nat.div_mul_le_self _ _)

/-- Inductive comparison for a cumulative lower bound, at an arbitrary scale. -/
theorem delay_lower (S F : Nat → Nat) (N i D : Nat)
    (h : ∀ j, j < idx N i → F j + S j / (j+1) * D ≤ F (j+1)) :
    delay N S i * D ≤ F (idx N i) := by
  unfold delay
  generalize idx N i = m at *
  induction m with
  | zero => simp
  | succ m ih =>
    rw [R_step, Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_right (ih (fun j hj => h j (by omega))) _)
      (h m (by omega))

end TwinPrimes.TwinUpperBound.DelayScanMonotone

#print axioms TwinPrimes.TwinUpperBound.DelayScanMonotone.rounding
#print axioms TwinPrimes.TwinUpperBound.DelayScanMonotone.cell
#print axioms TwinPrimes.TwinUpperBound.DelayScanMonotone.delay_lower
