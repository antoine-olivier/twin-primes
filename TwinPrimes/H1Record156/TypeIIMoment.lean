import TwinPrimes.AnalyticFoundations.VaughanIdentity
import Mathlib.Data.Nat.Totient

/-!
# Cancellation in the truncated Möbius factor of Vaughan's identity

The complete divisor sum of μ(rd) is bounded by one independently of r.
Counting multiples then bounds every harmonic prefix by one. This avoids
taking absolute values term by term in the quadratic form.

@domain H1Record156
@role type-II-coefficient
@status proved
@requires VaughanIdentity
-/

namespace TwinPrimes.H1Record156
open Finset ArithmeticFunction
open TwinPrimes.AnalyticFoundations.VaughanIdentity
noncomputable section

abbrev muR (n : ℕ) : ℝ := ((moebius n : ℤ) : ℝ)

private lemma product_bound {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) :
    x * y ≤ 1 := (mul_le_of_le_one_left hy0 hx).trans hy

private lemma mu_bound (n : ℕ) : |muR n| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := n))

/-- The divisors of n coprime to r are exactly the divisors of one integer. -/
private lemma coprime_part (r n : ℕ) (hn : 0 < n) :
    ∃ b : ℕ, (n.divisors.filter (fun d => r.Coprime d)) = b.divisors := by
  let S := n.divisors.filter (fun d => r.Coprime d)
  have hS : S.Nonempty := ⟨1, mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩, Nat.coprime_one_right _⟩⟩
  let b := S.max' hS
  have hb : b ∈ S := max'_mem _ _
  obtain ⟨hbn, hrb⟩ := mem_filter.mp hb
  have hb0 := Nat.pos_of_mem_divisors hbn
  have hbd := Nat.dvd_of_mem_divisors hbn
  refine ⟨b, ?_⟩
  ext d
  rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdn, _⟩, hrd⟩
    have hl : Nat.lcm b d ∈ S :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd hbd hdn, hn.ne'⟩,
        (hrb.mul_right hrd).of_dvd_right
          (Nat.lcm_dvd (dvd_mul_right b d) (dvd_mul_left d b))⟩
    have hlb : Nat.lcm b d ≤ b := le_max' S _ hl
    have heq : Nat.lcm b d = b := le_antisymm hlb
      (Nat.le_of_dvd (Nat.pos_of_mem_divisors (mem_filter.mp hl).1) (Nat.dvd_lcm_left _ _))
    exact ⟨heq ▸ Nat.dvd_lcm_right b d, hb0.ne'⟩
  · rintro ⟨hdb, _⟩
    exact ⟨⟨hdb.trans hbd, hn.ne'⟩, hrb.of_dvd_right hdb⟩

private lemma shifted_mu_divisors (r n : ℕ) (hn : 0 < n) :
    |∑ d ∈ n.divisors, muR (r * d)| ≤ 1 ∧
    (n ≠ 1 → r.Coprime n → (∑ d ∈ n.divisors, muR (r * d)) = 0) := by
  obtain ⟨b, hb⟩ := coprime_part r n hn
  have he : (∑ d ∈ n.divisors, muR (r * d)) =
      muR r * ∑ d ∈ b.divisors, muR d := by
    rw [← hb, mul_sum, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : r.Coprime d
    · simp [muR, h, isMultiplicative_moebius.map_mul_of_coprime h]
    · have h0 := moebius_eq_zero_of_not_squarefree (n := r * d)
        (fun hs => h (Nat.coprime_of_squarefree_mul hs))
      simp [muR, h, h0]
  have hsum : (∑ d ∈ b.divisors, muR d) = (1 : ArithmeticFunction ℝ) b := by
    rw [← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply]
    simp
  rw [he, hsum, ArithmeticFunction.one_apply]
  constructor
  · split <;> simp [mu_bound]
  · intro hn1 hr
    have hnb : n ∈ b.divisors := by
      rw [← hb]
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩, hr⟩
    have hb1 : b ≠ 1 := fun e => hn1 (Nat.eq_one_of_dvd_one
      (e ▸ Nat.dvd_of_mem_divisors hnb : n ∣ 1))
    simp [hb1]

private lemma count_multiples (B d : ℕ) (hd : 0 < d) :
    ((Icc 1 B).filter (fun n => d ∣ n)).card = B / d := by
  have he : ((Icc 1 B).filter (fun n => d ∣ n)) =
      (Icc 1 (B / d)).image (fun k => k * d) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image, Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨⟨hn, hu⟩, k, rfl⟩
      exact ⟨k, ⟨Nat.pos_of_mul_pos_left hn, by rwa [mul_comm]⟩, mul_comm _ _⟩
    · rintro ⟨k, ⟨hk, hu⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hk hd, hu⟩, dvd_mul_left _ _⟩
  rw [he, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h)]
  simp

private lemma sum_multiples (B d : ℕ) (hd : 0 < d) (x : ℝ) :
    (∑ n ∈ Icc 1 B, if d ∣ n then x else 0) = (↑(B / d) : ℝ) * x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, count_multiples B d hd]

private lemma floor_error (B q : ℕ) (hq : 0 < q) :
    |(↑(B / q) : ℝ) - (B : ℝ) / q| ≤ 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : (↑(B / q) : ℝ) ≤ (B : ℝ) / q :=
    (le_div_iff₀ hq').mpr (by exact_mod_cast Nat.div_mul_le_self B q)
  have hu : (B : ℝ) / q < (↑(B / q) : ℝ) + 1 :=
    (div_lt_iff₀ hq').mpr (by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ B hq)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma divisors_inside {n U : ℕ} (hn : n ∈ Icc 1 U) :
    (Icc 1 U).filter (fun d => d ∣ n) = n.divisors := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  ext d
  rw [mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, Nat.ne_of_gt hl⟩, fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl, (Nat.le_of_dvd hl h.1).trans hu⟩, h.1⟩⟩

/-- Uniform in the common divisor r, without a divisor-counting factor. -/
theorem shifted_mu_harmonic (r U : ℕ) :
    |∑ k ∈ Icc 1 U, muR (r*k) / k| ≤ 1 := by
  by_cases hu : U = 0
  · simp [hu]
  let T := Icc 1 U
  have hc : (T.card : ℝ) = U := by simp [T]
  let F (k : ℕ) := (↑(U / k) : ℝ) * muR (r*k)
  have he : (∑ k ∈ T, F k) = ∑ n ∈ T, ∑ k ∈ n.divisors, muR (r*k) := by
    calc
      _ = ∑ k ∈ T, ∑ n ∈ T, if k ∣ n then muR (r*k) else 0 :=
        sum_congr rfl fun k hk => (sum_multiples U k (mem_Icc.mp hk).1 _).symm
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun n hn => ?_
        rw [← sum_filter, divisors_inside hn]
  -- At index n > 1, the complete sum and the rounding term have
  -- disjoint supports. At n = 1 the rounding term is exactly zero.
  have hU : 0 < (U : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu
  apply le_of_mul_le_mul_left _ hU
  rw [mul_one, ← abs_of_pos hU, ← abs_mul, abs_of_pos hU]
  let R (k : ℕ) := ((↑(U / k) : ℝ) - (U : ℝ) / k) * muR (r*k)
  have he' : (U : ℝ) * (∑ k ∈ T, muR (r*k) / k) =
      (∑ k ∈ T, F k) - ∑ k ∈ T, R k := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold F R
    ring
  change |(U : ℝ) * (∑ k ∈ T, muR (r*k) / k)| ≤ U
  rw [he', he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _n ∈ T, (1:ℝ)) ?_ (by simp [hc]))
  refine sum_le_sum fun n hn => ?_
  have hn0 := (mem_Icc.mp hn).1
  obtain ⟨hb, hz⟩ := shifted_mu_divisors r n hn0
  by_cases hn1 : n = 1
  · subst n
    simpa [R] using hb
  by_cases h : r.Coprime n
  · rw [hz hn1 h, zero_sub, abs_neg]
    unfold R
    rw [abs_mul]
    exact product_bound (floor_error U n hn0) (abs_nonneg _) (mu_bound _)
  · have h0 := moebius_eq_zero_of_not_squarefree (n := r * n)
      (fun hs => h (Nat.coprime_of_squarefree_mul hs))
    simpa [R, muR, h0] using hb

/-- The signed quadratic form for the long coefficient. -/
def muEnergy (U : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U, muR d * muR e / (Nat.lcm d e : ℝ)

def muColumn (U r : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U, if r ∣ d then muR d / d else 0

private lemma column_bound {U r : ℕ} (hr : 0 < r) :
    |muColumn U r| ≤ 1 / (r : ℝ) := by
  have he : muColumn U r = (∑ k ∈ Icc 1 (U / r), muR (r*k) / k) / (r : ℝ) := by
    unfold muColumn
    rw [← sum_filter, sum_div]
    symm
    refine sum_bij (fun k _ => r*k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hl,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr).mp hu⟩, dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h
    · intro d hd
      obtain ⟨hd, k, rfl⟩ := mem_filter.mp hd
      obtain ⟨hl,hu⟩ := mem_Icc.mp hd
      exact ⟨k, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,
        (Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm])⟩, rfl⟩
    · intro k _
      rw [Nat.cast_mul, div_div, mul_comm (k:ℝ)]
  rw [he, abs_div, abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  exact div_le_div_of_nonneg_right (shifted_mu_harmonic r _) (Nat.cast_nonneg _)

/-- Diagonalization by the common divisors of each pair. -/
theorem muEnergy_eq (U : ℕ) :
    muEnergy U = ∑ r ∈ Icc 1 U, (r.totient : ℝ) * (muColumn U r)^2 := by
  let T := Icc 1 U
  let f (r d : ℕ) := if r ∣ d then muR d / d else 0
  have hde (d : ℕ) (hd : d ∈ T) (e : ℕ) (he : e ∈ T) :
      muR d * muR e / (Nat.lcm d e : ℝ) =
        ∑ r ∈ T, (r.totient : ℝ) * (f r d * f r e) := by
    have hd0 := (mem_Icc.mp hd).1
    have he0 := (mem_Icc.mp he).1
    have hg : Nat.gcd d e ∈ Icc 1 U := mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left e hd0, (Nat.gcd_le_left e hd0).trans (mem_Icc.mp hd).2⟩
    have hid (r : ℕ) : (r.totient : ℝ) * (f r d * f r e) =
        if r ∣ Nat.gcd d e then (r.totient : ℝ) * (muR d / d * (muR e / e)) else 0 := by
      simp only [f, Nat.dvd_gcd_iff]
      by_cases h : r ∣ d <;> by_cases k : r ∣ e <;> simp [h, k]
    simp_rw [hid]
    rw [← sum_filter, divisors_inside hg, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    have hg0 : (Nat.gcd d e : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left e hd0).ne'
    have hde : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = d * (e : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    rw [div_mul_div_comm, ← hde, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hg0]
  calc
    _ = ∑ d ∈ T, ∑ e ∈ T, ∑ r ∈ T, (r.totient : ℝ) * (f r d * f r e) :=
      sum_congr rfl fun d hd => sum_congr rfl fun e he => hde d hd e he
    _ = ∑ d ∈ T, ∑ r ∈ T, ∑ e ∈ T, (r.totient : ℝ) * (f r d * f r e) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [muColumn, sq, sum_mul_sum]
      simp only [mul_sum, T, f]

theorem muEnergy_le (U : ℕ) :
    muEnergy U ≤ ∑ r ∈ Icc 1 U, (1 : ℝ) / r := by
  rw [muEnergy_eq]
  refine sum_le_sum fun r hr => ?_
  have h := (mem_Icc.mp hr).1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast h
  have ht : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
  have hs := pow_le_pow_left₀ (abs_nonneg _) (column_bound (U := U) h) 2
  rw [sq_abs] at hs
  exact (mul_le_mul ht hs (sq_nonneg _) hr0.le).trans (by field_simp; exact le_rfl)

/-- The short Möbius divisor sum. Above U it is minus the long factor. -/
def shortMu (U m : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U, if d ∣ m then muR d else 0

theorem shortMu_mean_square (B U : ℕ) :
    |(∑ m ∈ Icc 1 B, shortMu U m ^ 2) - (B : ℝ) * muEnergy U| ≤ (U : ℝ)^2 := by
  let T := Icc 1 U
  let F (d e m : ℕ) := if Nat.lcm d e ∣ m then muR d * muR e else 0
  have hex (m : ℕ) : shortMu U m ^ 2 = ∑ d ∈ T, ∑ e ∈ T, F d e m := by
    rw [shortMu, sq, sum_mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    by_cases h : d ∣ m <;> by_cases k : e ∣ m <;> simp [F, Nat.lcm_dvd_iff, h, k]
  have hid : (∑ m ∈ Icc 1 B, shortMu U m ^ 2) =
      ∑ d ∈ T, ∑ e ∈ T, (↑(B / Nat.lcm d e) : ℝ) * (muR d * muR e) := by
    simp_rw [hex]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_comm]
    exact sum_congr rfl fun e he =>
      sum_multiples B _ (Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1) _
  rw [hid, muEnergy, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans (b := ∑ _d ∈ T, ∑ _e ∈ T, (1:ℝ)) ?_ (by simp [T, sq]))
  refine sum_le_sum fun d hd => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [show (B : ℝ) * (muR d * muR e / (Nat.lcm d e : ℝ)) =
    (B : ℝ) / Nat.lcm d e * (muR d * muR e) by ring, ← sub_mul, abs_mul, abs_mul]
  exact product_bound (floor_error B _ (Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (product_bound (mu_bound d) (abs_nonneg _) (mu_bound e))

theorem longMu_eq_neg {U m : ℕ} (hU : 0 < U) (hm : U < m) :
    (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) m = -shortMu U m := by
  have h1 : m ≠ 1 := by omega
  have hμ : truncGt (moebius : ArithmeticFunction ℝ) U =
      (moebius : ArithmeticFunction ℝ) - truncLe (moebius : ArithmeticFunction ℝ) U :=
    eq_sub_of_add_eq' (truncLe_add_truncGt (moebius : ArithmeticFunction ℝ) U)
  rw [hμ, sub_mul, coe_moebius_mul_coe_zeta, sub_eq_add_neg,
    ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    ArithmeticFunction.one_apply_ne h1, zero_add, coe_mul_zeta_apply, shortMu, ← sum_filter]
  simp only [truncLe_apply]
  rw [← sum_filter]
  have he : m.divisors.filter (fun d => d ≤ U) = (Icc 1 U).filter (fun d => d ∣ m) := by
    ext d
    rw [mem_filter, mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (hU.trans hm), h.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, (hU.trans hm).ne'⟩, h.1.2⟩⟩
  rw [he]
  simp [muR]

/-- Unconditional unweighted second moment, uniform in both cutoffs. -/
theorem typeII_mean_square (B U : ℕ) (hU : 0 < U) :
    (∑ m ∈ Icc (U+1) B, ((truncGt (moebius : ArithmeticFunction ℝ) U * zeta) m)^2) ≤
      (B : ℝ) * (∑ r ∈ Icc 1 U, (1:ℝ) / r) + (U:ℝ)^2 := by
  calc
    _ = ∑ m ∈ Icc (U+1) B, shortMu U m ^ 2 := by
      refine sum_congr rfl fun m hm => ?_
      rw [longMu_eq_neg hU (mem_Icc.mp hm).1, neg_sq]
    _ ≤ ∑ m ∈ Icc 1 B, shortMu U m ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega))
        (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      have h := (abs_le.mp (shortMu_mean_square B U)).2
      linarith only [h, mul_le_mul_of_nonneg_left (muEnergy_le U) (Nat.cast_nonneg (α := ℝ) B)]

end
#print axioms shifted_mu_harmonic
#print axioms muEnergy_eq
#print axioms muEnergy_le
#print axioms shortMu_mean_square
#print axioms typeII_mean_square
end TwinPrimes.H1Record156
