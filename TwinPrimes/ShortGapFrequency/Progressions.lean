import TwinPrimes.ShortGapFrequency.LowerMoments

/-!
# Arithmetic Progression Cells and Uniform Count Error

Defines `Cell`, `meet`, `divides`, `density`, and `count`, establishing the
uniform progression counting discrepancy bound `count_error`.

@domain ShortGapFrequency
@role progression-cells
@status proved
@requires LowerMoments
@provides Cell, all, meet, divides, density, ind, count, count_error
@combines-with GramMatrix47, LowerMoments
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

structure Cell where
  q : ℕ
  pos : 0 < q
  hit : ℕ → Prop
  orbit : ∀ a, hit a → ∀ n, hit n ↔ n ≡ a [MOD q]

def all : Cell where
  q := 1
  pos := Nat.zero_lt_one
  hit := fun _ => True
  orbit := by intro a _ n; simp [Nat.ModEq,Nat.mod_one]

lemma lcm_iff (n a d e : ℕ) :
    n ≡ a [MOD Nat.lcm d e] ↔ n ≡ a [MOD d] ∧ n ≡ a [MOD e] := by
  rcases le_total n a with h|h
  · rw [Nat.modEq_iff_dvd' h,Nat.modEq_iff_dvd' h,Nat.modEq_iff_dvd' h,Nat.lcm_dvd_iff]
  · have aux (q : ℕ) : n ≡ a [MOD q] ↔ q ∣ n-a :=
      ⟨fun t => (Nat.modEq_iff_dvd' h).mp t.symm,fun t => ((Nat.modEq_iff_dvd' h).mpr t).symm⟩
    rw [aux,aux,aux,Nat.lcm_dvd_iff]

def meet (r s : Cell) : Cell where
  q := Nat.lcm r.q s.q
  pos := Nat.lcm_pos r.pos s.pos
  hit := fun n => r.hit n ∧ s.hit n
  orbit := by
    intro a ha n
    exact (and_congr (r.orbit a ha.1 n) (s.orbit a ha.2 n)).trans (lcm_iff _ _ _ _).symm

def divides (p i : ℕ) : Cell where
  q := p+1
  pos := Nat.succ_pos _
  hit := fun n => p+1 ∣ n+i
  orbit := by
    intro a ha n
    constructor
    · intro hd
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl i)
        ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr ha).symm)
    · intro h
      exact Nat.modEq_zero_iff_dvd.mp ((h.add_right i).trans (Nat.modEq_zero_iff_dvd.mpr ha))

def density (r : Cell) : ℝ := if ∃ n, r.hit n then 1/(r.q:ℝ) else 0
def ind (r : Cell) (n : ℕ) : ℝ := if r.hit n then 1 else 0
def count (Ω : Finset ℕ) (r : Cell) := ∑ n ∈ Ω, ind r n

lemma ind_mod (r : Cell) : Sieve.Period r.q (ind r) := by
  intro i j h
  have he : r.hit i ↔ r.hit j :=
    ⟨fun t => (r.orbit i t j).mpr h.symm, fun t => (r.orbit j t i).mpr h⟩
  simp only [ind,he]

lemma one_block (r : Cell) (b : ℕ) :
    ∑ i ∈ range r.q, ind r (b+i) = (r.q:ℝ)*density r := by
  have hp := r.pos
  have e := Sieve.permute (ind r) b hp (Nat.coprime_one_right r.q) (ind_mod r)
  simp only [one_mul,add_comm _ b] at e
  rw [e,density]
  split_ifs with h
  · obtain ⟨a,ha⟩ := h
    have hh : ∀ i ∈ range r.q, ind r i = if i = a % r.q then 1 else 0 := by
      intro i hi
      simp only [ind,r.orbit a ha,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [sum_congr rfl hh, sum_ite_eq']
    simp [Nat.mod_lt a hp, hp.ne']
  · push Not at h
    simp [ind,h]

lemma count_range (r : Cell) (b m : ℕ) :
    |(∑ i ∈ range m, ind r (b+i)) - (m:ℝ)*density r| ≤ 1 := by
  have full (k : ℕ) : ∑ i ∈ range (r.q*k), ind r (b+i) = ((r.q*k:ℕ):ℝ)*density r := by
    rw [Sieve.sum_blocks]
    simp_rw [← Nat.add_assoc,one_block, sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
    ring
  have hp := r.pos
  have mono {k j : ℕ} (h : k ≤ j) :
      ∑ i ∈ range k, ind r (b+i) ≤ ∑ i ∈ range j, ind r (b+i) :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; unfold ind; split <;> norm_num)
  let t := m/r.q
  have h1 : r.q*t ≤ m := Nat.mul_div_le _ _
  have h2 : m ≤ r.q*(t+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod m r.q
    have := Nat.mod_lt m hp
    unfold t; omega
  have hf := mono h1
  have hg := mono h2
  rw [full] at hf hg
  have hd : 0 ≤ density r := by unfold density; split <;> positivity
  have hu : (r.q:ℝ)*density r ≤ 1 := by
    unfold density
    split <;> simp [hp.ne']
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h1) hd
  have hr := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h2) hd
  push_cast at hf hg hl hr
  rw [abs_le]
  constructor <;> linarith only [hf,hg,hl,hr,hu]

lemma origins_ico (X : ℝ) (h : ℕ) :
    origins X h = Ico ⌈X⌉₊ (⌈2*X⌉₊ - h) := by
  ext n
  simp only [origins,mem_filter,mem_range,mem_Ico,Nat.ceil_le]
  rw [← Nat.cast_add,← Nat.lt_ceil,Nat.lt_sub_iff_add_lt]
  exact ⟨fun h => h.2, fun h => ⟨(Nat.le_add_right n _).trans_lt h.2,h⟩⟩

theorem count_error (X : ℝ) (h : ℕ) (r : Cell) :
    |count (origins X h) r - ((origins X h).card:ℝ)*density r| ≤ 1 := by
  rw [origins_ico,count,Nat.card_Ico, Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.add_comm] using count_range r ⌈X⌉₊ (⌈2*X⌉₊ - h - ⌈X⌉₊)
end C47.Progression

#print axioms C47.Progression.count_error
