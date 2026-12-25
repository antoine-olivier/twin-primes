import Std

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Std
@provides: Row, deposit, scan, envelope, accum, delay, baseGain, bonus, score, step, G, exact_threshold, transfer, certified
@combines-with: DelayScanMonotone, IntervalQuadrature, BuchstabSlices
-/
namespace TwinPrimes.TwinUpperBound.DepositScanRecursion

abbrev Table := Nat → Nat
structure Row where
  a : Nat
  b : Nat
  w : Nat

def deposit (base : Table) (val : Row → Nat) (i : Nat) : List Row → Nat
  | [] => base i
  | r :: rs => if r.b = i then max (val r) (deposit base val i rs)
               else deposit base val i rs

def scan (f : Table) : Table
  | 0 => f 0
  | i+1 => max (scan f i) (f (i+1))

def envelope (base : Table) (val : Row → Nat) (rs : List Row) :=
  scan (fun i => deposit base val i rs)

theorem leMax {t a b : Nat} : t ≤ max a b ↔ t ≤ a ∨ t ≤ b := by omega

theorem deposit_exact (base : Table) (val : Row → Nat) (i t : Nat) (rs : List Row) :
    t ≤ deposit base val i rs ↔ t ≤ base i ∨ ∃ r ∈ rs, r.b = i ∧ t ≤ val r := by
  induction rs with
  | nil => simp [deposit]
  | cons r rs ih =>
    by_cases h : r.b = i
    · simp only [deposit, ite_eq_left h, leMax, ih, List.mem_cons]
      grind
    · simp only [deposit, ite_eq_right h, ih, List.mem_cons]
      grind

theorem scan_exact (f : Table) (t i : Nat) :
    t ≤ scan f i ↔ ∃ j ≤ i, t ≤ f j := by
  induction i with
  | zero => simp [scan]
  | succ i ih =>
    rw [scan, leMax, ih]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨i+1, Nat.le_refl _, h⟩
    · rintro ⟨j,hj,h⟩
      by_cases hj' : j = i+1
      · subst j; exact Or.inr h
      · exact Or.inl ⟨j, by omega, h⟩

theorem exact_threshold (base : Table) (val : Row → Nat) (rs : List Row) (t i : Nat) :
    t ≤ envelope base val rs i ↔
      (∃ j ≤ i, t ≤ base j) ∨ ∃ r ∈ rs, r.b ≤ i ∧ t ≤ val r := by
  simp only [envelope, scan_exact, deposit_exact]
  constructor
  · rintro ⟨j,hj,h | ⟨r,hr,hb,ht⟩⟩
    · exact Or.inl ⟨j,hj,h⟩
    · exact Or.inr ⟨r,hr,by omega,ht⟩
  · rintro (⟨j,hj,h⟩ | ⟨r,hr,hb,ht⟩)
    · exact ⟨j,hj,Or.inl h⟩
    · exact ⟨r.b,hb,Or.inr ⟨r,hr,rfl,ht⟩⟩

def accum (f : Table) : Table
  | 0 => 0
  | i+1 => accum f i + f (i+1)

def delay (N : Nat) (g : Table) (i : Nat) :=
  accum (fun j => g (j-1) / j) (i*N/(N-i))

def baseGain (N : Nat) (g : Table) (i : Nat) :=
  delay N (delay N g) (min i (N/3))

def bonus (N : Nat) (g : Table) (r : Row) :=
  accum (fun k => let j := r.a + k
                  delay N g (N*r.a/(N-j+1)) * N / (2*j*(N-j+1))) (r.b-r.a)

def score (N : Nat) (g : Table) (r : Row) :=
  r.w + baseGain N g r.a + bonus N g r

def step (N : Nat) (rs : List Row) (g : Table) :=
  envelope (baseGain N g) (score N g) rs

def G (N : Nat) (rs : List Row) : Nat → Table
  | 0 => fun _ => 0
  | k+1 => step N rs (G N rs k)


def Below (f g : Table) := ∀ i, f i ≤ g i

theorem accum_mono {f g : Table} (h : Below f g) : Below (accum f) (accum g) := by
  intro i
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.add_le_add ih (h _)

theorem delay_mono {f g : Table} (N : Nat) (h : Below f g) :
    Below (delay N f) (delay N g) := by
  intro i
  unfold delay
  apply accum_mono
  intro j
  exact Nat.div_le_div_right (h _)

theorem base_mono {f g : Table} (N : Nat) (h : Below f g) :
    Below (baseGain N f) (baseGain N g) :=
  fun _ => delay_mono N (delay_mono N h) _

theorem score_mono {f g : Table} (N : Nat) (h : Below f g) (r : Row) :
    score N f r ≤ score N g r := by
  apply Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (base_mono N h r.a))
  unfold bonus
  apply accum_mono
  intro j
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (delay_mono N h _))

theorem step_mono {f g : Table} (N : Nat) {rs ss : List Row}
    (inc : ∀ r ∈ rs, r ∈ ss) (h : Below f g) : Below (step N rs f) (step N ss g) := by
  intro i
  apply (exact_threshold _ _ _ _ _).mpr
  rcases (exact_threshold (baseGain N f) (score N f) rs (step N rs f i) i).mp
    (Nat.le_refl _) with ⟨j,hj,ht⟩ | ⟨r,hr,hb,ht⟩
  · exact Or.inl ⟨j,hj,Nat.le_trans ht (base_mono N h j)⟩
  · exact Or.inr ⟨r,inc r hr,hb,Nat.le_trans ht (score_mono N h r)⟩

theorem later (N : Nat) (rs : List Row) (k : Nat) : Below (G N rs k) (G N rs (k+1)) := by
  induction k with
  | zero => exact fun _ => Nat.zero_le _
  | succ k ih => exact step_mono N (fun _ hr => hr) ih

theorem transfer (N : Nat) {rs ss : List Row} (inc : ∀ r ∈ rs, r ∈ ss)
    {k l : Nat} (time : k ≤ l) : Below (G N rs k) (G N ss l) := by
  induction time with
  | refl =>
    induction k with
    | zero => exact fun _ => Nat.le_refl _
    | succ k ih => exact step_mono N inc ih
  | step h ih => exact fun i => Nat.le_trans (ih i) (later N ss _ i)

theorem certified (N : Nat) (rs : List Row) (B : Nat → Table)
    (base : ∀ k j, baseGain N (B k) j ≤ B (k+1) j)
    (row : ∀ k r, r ∈ rs → score N (B k) r ≤ B (k+1) r.b)
    (mono : ∀ k i j, i ≤ j → B (k+1) i ≤ B (k+1) j)
    (k : Nat) : Below (G N rs k) (B k) := by
  induction k with
  | zero => exact fun _ => Nat.zero_le _
  | succ k ih =>
    intro i
    apply Nat.le_trans (step_mono N (rs := rs) (ss := rs) (fun _ h => h) ih i)
    rcases (exact_threshold (baseGain N (B k)) (score N (B k)) rs
      (step N rs (B k) i) i).mp (Nat.le_refl _) with ⟨j,hj,ht⟩ | ⟨r,hr,hb,ht⟩
    · exact Nat.le_trans ht (Nat.le_trans (base k j) (mono k j i hj))
    · exact Nat.le_trans ht (Nat.le_trans (row k r hr) (mono k r.b i hb))

#print axioms exact_threshold
#print axioms transfer
#print axioms certified
end TwinPrimes.TwinUpperBound.DepositScanRecursion
