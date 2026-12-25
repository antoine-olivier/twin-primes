import TwinPrimes.ShortGapFrequency.GramMatrix47
import Mathlib.Algebra.BigOperators.Fin

/-!
# Residue Cell Model and Tuple Form Packing

Packages finite residue intersections (`cells`, `res`), linear form packing
(`pack_form`), and row-pool tuple cells (`rowPool`, `tupleHit`, `tuple_cell`).

@domain ShortGapFrequency
@role cell-model
@status proved
@requires GramMatrix47
@provides cells, res, pack_form, rowPool, tupleHit, tuple_cell
@combines-with RowCount, GramMatrix47
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open C47.Sieve

/-- Finite intersections still have at most one residue, with positive modulus. -/
lemma cells {ι : Type} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ s, ∃ r : Cell, ∀ n, r.hit n ↔ P i n) :
    ∃ r : Cell, ∀ n, r.hit n ↔ ∀ i ∈ s, P i n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨unitCell,fun n => by simp [unitCell,C47.Progression.all]⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr⟩ := h i (mem_insert_self _ _)
    obtain ⟨t,ht⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨meet r t,fun n => by simp [meet,hr,ht]⟩

def res (q b : ℕ) (hq : 0 < q) : Cell where
  q := q
  pos := hq
  hit := fun n => n ≡ b [MOD q]
  orbit := by
    intro a ha n
    exact ⟨fun h => h.trans ha.symm,fun h => h.trans ha⟩

lemma pack_form {ι : Type} (s : Finset ι) (r : ι → Cell) (v : ι → ℝ) :
    ∃ A : Form, (∀ n, eval A n = ∑ j ∈ s, v j * ind (r j) n) ∧
      l1 A = ∑ j ∈ s, |v j| := by
  let e := (Fintype.equivFin ↥s).symm
  let b := Fintype.card ↥s
  let A : Form := ⟨range b, (fun i => if h : i < b then r (e ⟨i,h⟩).val else unitCell),
    (fun i => if h : i < b then v (e ⟨i,h⟩).val else 0)⟩
  have he (f : ι → ℝ) :
      ∑ i ∈ range b, (if h : i < b then f (e ⟨i,h⟩).val else 0) = ∑ j ∈ s, f j := by
    rw [← sum_attach s f]
    change _ = ∑ j : ↥s, f j.val
    rw [← Equiv.sum_comp e (fun j => f j.val)]
    exact (Fin.sum_univ_eq_sum_range (fun i => if h : i < b then f (e ⟨i,h⟩).val else 0) b
      |>.symm).trans (sum_congr rfl fun i _ => by simp [i.isLt])
  refine ⟨A,?_,?_⟩
  · intro n
    rw [← he (fun j => v j * ind (r j) n)]
    exact sum_congr rfl fun i hi => by simp [A,mem_range.mp hi]
  · rw [← he (fun j => |v j|)]
    exact sum_congr rfl fun i hi => by simp [A,mem_range.mp hi]

def rowPool (X : ℝ) (h : ℕ) (H : NS) :=
  (origins X h).biUnion fun n => box H n
def tupleHit (H : NS) (d : Choice H) (n : ℕ) :=
  ∀ i : ↥H, ∀ p ∈ d i.val i.property, p ∣ n+i.val

lemma tuple_cell {X : ℝ} {h : ℕ} {H : NS} {d : Choice H}
    (hd : d ∈ rowPool X h H) :
    ∃ r : Cell, ∀ n, r.hit n ↔ tupleHit H d n := by
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp hd
  have ht (i : ↥H) : ∃ r : Cell, ∀ n, r.hit n ↔ ∀ p ∈ d i.val i.property, p ∣ n+i.val := by
    apply cells _ (fun p n => p ∣ n+i.val)
    intro p hp
    have hh := Nat.prime_of_mem_primeFactors
      (mem_powerset.mp (mem_pi.mp hm i.val i.property) hp)
    exact ⟨divides (p-1) i.val,fun n => by simp [divides,Nat.sub_add_cancel hh.pos]⟩
  obtain ⟨r,hr⟩ := cells univ (fun i : ↥H => fun n => ∀ p ∈ d i.val i.property, p ∣ n+i.val)
    (fun i _ => ht i)
  exact ⟨r,fun n => by simpa [tupleHit] using hr n⟩

lemma tuple_test {X : ℝ} {h n : ℕ} {H : NS} {d : Choice H}
    (hd : d ∈ rowPool X h H) (hn : 0 < n) :
    d ∈ box H n ↔ tupleHit H d n := by
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp hd
  constructor
  · intro ht i p hp
    exact (Nat.mem_primeFactors.mp (mem_powerset.mp (mem_pi.mp ht i.val i.property) hp)).2.1
  · intro ht
    apply Finset.mem_pi.mpr
    intro i hi
    apply mem_powerset.mpr
    intro p hp
    have hh := Nat.prime_of_mem_primeFactors
      (mem_powerset.mp (mem_pi.mp hm i hi) hp)
    exact Nat.mem_primeFactors.mpr ⟨hh,ht ⟨i,hi⟩ p hp,by omega⟩


lemma coeff_mod {X : ℝ} {Q : ℕ} {H : NS} (F : (↥H → ℝ) → ℝ) (n : ℕ)
    (d : Choice H) :
    coeff X Q H F (n%Q) d = coeff X Q H F n d := by
  have e (i : ℕ) : (n%Q + i).Coprime Q ↔ (n+i).Coprime Q := by
    unfold Nat.Coprime
    have hr (m : ℕ) : Nat.gcd m Q = Nat.gcd (m%Q) Q := by
      rw [Nat.gcd_comm m Q,Nat.gcd_rec Q m]
    rw [hr (n%Q+i),hr (n+i),Nat.mod_add_mod]
  simp only [coeff,e]

theorem realize {X : ℝ} (hx : 2 ≤ X) (h : ℕ) {Q : ℕ} (hq : 0 < Q)
    (H : NS) (F : (↥H → ℝ) → ℝ) :
    ∃ A : Form, (∀ n ∈ origins X h, eval A n = amplitude H (coeff X Q H F) n) ∧
    l1 A = ∑ z ∈ range Q ×ˢ rowPool X h H, |coeff X Q H F z.1 z.2| := by
  have hc : ∀ d ∈ rowPool X h H, ∃ r : Cell, ∀ n, r.hit n ↔ tupleHit H d n :=
    fun d hd => tuple_cell hd
  let : Nonempty Cell := ⟨unitCell⟩
  choose! r hr using hc
  let c := coeff X Q H F
  let v (z : ℕ × Choice H) := c z.1 z.2
  let t (z : ℕ × Choice H) := meet (res Q z.1 hq) (r z.2)
  obtain ⟨A,ha,hl⟩ := pack_form (range Q ×ˢ rowPool X h H) t v
  refine ⟨A,?_,hl⟩
  intro n hn
  have hn0 : 0 < n := by
    have := (mem_filter.mp hn).2.1
    exact_mod_cast (show (0:ℝ) < n by linarith)
  rw [ha,sum_product]
  have e (b : ℕ) (hb : b ∈ range Q) :
      ∑ d ∈ rowPool X h H, v (b,d) * ind (t (b,d)) n =
        if b = n%Q then amplitude H c n else 0 := by
    split_ifs with he
    · subst b
      have ee : (rowPool X h H).filter (fun d => tupleHit H d n) = box H n := by
        ext d
        rw [mem_filter]
        exact ⟨fun h => (tuple_test h.1 hn0).mpr h.2,fun hh =>
          let ht : d ∈ rowPool X h H := mem_biUnion.mpr ⟨n,hn,hh⟩
          ⟨ht,(tuple_test ht hn0).mp hh⟩⟩
      unfold amplitude
      rw [← ee, sum_filter]
      refine sum_congr rfl fun d hd => ?_
      have hv : v (n%Q,d) = c n d := coeff_mod F n d
      rw [hv]
      simp only [t,ind,meet,res,hr d hd,Nat.ModEq,Nat.mod_mod]
      simp
    · apply sum_eq_zero
      intro d hd
      have hh : ¬ n ≡ b [MOD Q] := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt (mem_range.mp hb)]
        exact Ne.symm he
      simp [ind,t,meet,res,hh]
  rw [sum_congr rfl e, sum_ite_eq']
  simp [Nat.mod_lt n hq,c]
end C47.Progression

#print axioms C47.Progression.realize
