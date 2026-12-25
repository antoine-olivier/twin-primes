import TwinPrimes.ShortGapFrequency.GramMatrix47
import Mathlib.Data.Nat.Totient

/-!
# Prime-Row Discrepancy and Cross-Term Forecast

Defines `predicted`, `discrepancy`, `residual`, `forecast`, `errors`, and
`cross`, proving `prime_error` and `cross_lower`.

@domain ShortGapFrequency
@role prime-row-discrepancy
@status proved
@requires GramMatrix47
@provides prime, predicted, discrepancy, residual, forecast, errors, prime_error, cross, cross_lower
@combines-with BilinearForms47, GramMatrix47
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def prime (i n : ℕ) : ℝ := if Nat.Prime (n+i) then 1 else 0
def predicted (X : ℝ) (h i : ℕ) (r : Cell) :=
  if ∃ n, r.hit n ∧ Nat.Coprime (n+i) r.q then
    ((origins X h).card:ℝ) / (Real.log X * (Nat.totient r.q:ℝ))
  else 0

def discrepancy (X : ℝ) (h i : ℕ) (r : Cell) :=
  |test (origins X h) (prime i) r - predicted X h i r|

def residual (X : ℝ) (h i : ℕ) (A B : Form) :=
  ∑ j ∈ A.rows, ∑ k ∈ B.rows,
    |A.coef j| * |B.coef k| * discrepancy X h i (meet (A.cell j) (B.cell k))

def forecast (X : ℝ) (h : ℕ) (H : Finset ℕ) (A : Form) (T : ℕ → Form) :=
  ∑ i ∈ H, (2 * pairing A (T i) (predicted X h i) - pairing (T i) (T i) (predicted X h i))

def errors (X : ℝ) (h : ℕ) (H : Finset ℕ) (A : Form) (T : ℕ → Form) :=
  ∑ i ∈ H, (2 * residual X h i A (T i) + residual X h i (T i) (T i))

theorem prime_error (X : ℝ) (h i : ℕ) (A B : Form) :
    |(∑ n ∈ origins X h, prime i n * (eval A n * eval B n)) -
      pairing A B (predicted X h i)| ≤ residual X h i A B := by
  rw [expand]
  exact bound_pair A B _ _ _ (fun _ _ _ _ => le_rfl)

def cross (H : Finset ℕ) (A : Form) (T : ℕ → Form) (n : ℕ) :=
  ∑ i ∈ C47.primeSites n H, (2 * eval A n * eval (T i) n - eval (T i) n ^ 2)

theorem cross_lower (X : ℝ) (h : ℕ) (H : Finset ℕ) (A : Form) (T : ℕ → Form) :
    forecast X h H A T - errors X h H A T ≤
    ∑ n ∈ origins X h, cross H A T n := by
  unfold forecast errors cross C47.primeSites
  simp only [sum_filter]
  rw [← sum_sub_distrib,sum_comm (s:=origins X h)]
  refine sum_le_sum fun i hi => ?_
  have h1 := (abs_le.mp (prime_error X h i A (T i))).1
  have h2 := (abs_le.mp (prime_error X h i (T i) (T i))).2
  calc
    _ ≤ 2 * (∑ n ∈ origins X h, prime i n * (eval A n * eval (T i) n)) -
      ∑ n ∈ origins X h, prime i n * (eval (T i) n * eval (T i) n) := by
      linarith only [h1,h2]
    _ = _ := by
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun n hn => ?_
      unfold prime
      split_ifs <;> ring

end C47.Progression

#print axioms C47.Progression.prime_error
#print axioms C47.Progression.cross_lower
