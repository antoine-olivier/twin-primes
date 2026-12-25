import TwinPrimes.ShortGapFrequency.Progressions

/-!
# Gram Matrix Expansion and Mass Upper Bound

Formalizes finite `Form` pairings, `gram`, and the discrepancy bound
`gram_error`, yielding the diagonal mass upper bound `mass_upper`.

@domain ShortGapFrequency
@role gram-matrix-expansion
@status proved
@requires Progressions
@provides Form, eval, l1, pairing, gram, actual, gram_error, unitCell, mass_upper
@combines-with BilinearForms47, BoundaryTerms47, SieveDefect47, PrimeRows, CellModel
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

structure Form where
  rows : Finset ℕ
  cell : ℕ → Cell
  coef : ℕ → ℝ

def eval (A : Form) (n : ℕ) :=
  ∑ j ∈ A.rows, A.coef j * ind (A.cell j) n

def l1 (A : Form) := ∑ j ∈ A.rows, |A.coef j|

def pairing (A B : Form) (f : Cell → ℝ) :=
  ∑ i ∈ A.rows, ∑ j ∈ B.rows,
    A.coef i * B.coef j * f (meet (A.cell i) (B.cell j))

def test (Ω : Finset ℕ) (u : ℕ → ℝ) (r : Cell) :=
  ∑ n ∈ Ω, u n * ind r n

lemma ind_meet (r s : Cell) (n : ℕ) : ind (meet r s) n = ind r n * ind s n := by
  by_cases a : r.hit n <;> by_cases b : s.hit n <;> simp [ind,meet,a,b]

theorem expand (Ω : Finset ℕ) (u : ℕ → ℝ) (A B : Form) :
    ∑ n ∈ Ω, u n * (eval A n * eval B n) = pairing A B (test Ω u) := by
  unfold pairing test eval
  simp only [sum_mul, mul_sum,ind_meet]
  rw [sum_comm, sum_comm (s:=A.rows)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun n _ => by ring

lemma bound_pair (A B : Form) (f g w : Cell → ℝ)
    (h : ∀ i ∈ A.rows, ∀ j ∈ B.rows,
      let r := meet (A.cell i) (B.cell j)
      |f r - g r| ≤ w r) :
    |pairing A B f - pairing A B g| ≤
      ∑ i ∈ A.rows, ∑ j ∈ B.rows,
        |A.coef i| * |B.coef j| * w (meet (A.cell i) (B.cell j)) := by
  unfold pairing
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← mul_sub,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi j hj) (by positivity)

def gram (r : Cell) (A : Form) := pairing A A (fun s => density (meet r s))
def actual (Ω : Finset ℕ) (r : Cell) (A : Form) :=
  ∑ n ∈ Ω, ind r n * (eval A n)^2

theorem gram_error (X : ℝ) (h : ℕ) (r : Cell) (A : Form) :
    |actual (origins X h) r A - ((origins X h).card:ℝ) * gram r A| ≤ l1 A ^ 2 := by
  let Ω := origins X h
  have hd : (Ω.card:ℝ) * gram r A =
      pairing A A (fun s => (Ω.card:ℝ) * density (meet r s)) := by
    unfold gram pairing
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hh (s : Cell) : |test Ω (ind r) s - (Ω.card:ℝ) * density (meet r s)| ≤ (1:ℝ) := by
    have hc : test Ω (ind r) s = count Ω (meet r s) := by simp [test,count,ind_meet]
    rw [hc]
    exact count_error X h _
  unfold actual
  simp only [sq]
  rw [expand,hd]
  refine (bound_pair A A _ _ (fun _ => 1) (fun i _ j _ => hh _)).trans_eq ?_
  simp only [l1,mul_one,sum_mul,mul_sum]
  rw [sum_comm]

def unitCell := C47.Progression.all

theorem mass_upper (X : ℝ) (h : ℕ) (A : Form) :
    ∑ n ∈ origins X h, eval A n ^ 2 ≤
      ((origins X h).card:ℝ) * gram unitCell A + l1 A ^ 2 := by
  have b := (abs_le.mp (gram_error X h unitCell A)).2
  have e : actual (origins X h) unitCell A =
      ∑ n ∈ origins X h, eval A n ^ 2 := by simp [actual,unitCell,ind,C47.Progression.all]
  rw [e] at b
  linarith only [b]

end C47.Progression

#print axioms C47.Progression.expand
#print axioms C47.Progression.gram_error
#print axioms C47.Progression.mass_upper
