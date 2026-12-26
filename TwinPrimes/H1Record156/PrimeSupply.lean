import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# Large dyadic increments of the Chebyshev functions

An elementary factorial argument gives the full lower limsup constant one.
An eventual deficit on every dyadic window would contradict this.
@domain H1Record156
@role prime-supply
@status proved
@requires Chebyshev
-/

namespace TwinPrimes.H1Record156
open Finset Filter Chebyshev
noncomputable section

theorem sum_psi_floor (N : ℕ) :
    (∑ d ∈ Icc 1 N, psi (↑(N / d) : ℝ)) = Real.log (N.factorial : ℝ) := by
  have hf (n : ℕ) : (∑ m ∈ Icc 1 n, Real.log m) = Real.log (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'), add_comm]
  have hp (d : ℕ) : psi (↑(N / d) : ℝ) =
      ∑ m ∈ Icc 1 (N / d), ArithmeticFunction.vonMangoldt m := by
    rw [psi, Nat.floor_natCast]
    congr 1
  rw [← hf]
  simp_rw [hp, ← ArithmeticFunction.vonMangoldt_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun p _ => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro p h
    obtain ⟨hd, hm⟩ := mem_sigma.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    have hpos := Nat.mul_pos (mem_Icc.mp hd).1 hl
    have hb := (Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mp hu
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, by rwa [mul_comm]⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hpos.ne'⟩⟩
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ _ h
    have hb : 0 < b := (mem_Icc.mp (mem_sigma.mp ha).2).1
    have he : a*b = c*d := congrArg Sigma.fst h
    have hbd : b = d := congrArg (fun p : (Σ _ : ℕ, ℕ) => p.2) h
    subst d
    rw [Nat.eq_of_mul_eq_mul_right hb he]
  · rintro ⟨n,m⟩ h
    obtain ⟨hn,hm⟩ := mem_sigma.mp h
    change n ∈ Icc 1 N at hn
    change m ∈ n.divisors at hm
    have hm0 := Nat.pos_of_mem_divisors hm
    obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hm
    subst n
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have hk0 := Nat.pos_of_mul_pos_left hl
    exact ⟨⟨k,m⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hk0, (Nat.le_mul_of_pos_left k hm0).trans hu⟩,
      mem_Icc.mpr ⟨hm0, (Nat.le_div_iff_mul_le hk0).mpr hu⟩⟩, by simp [mul_comm]⟩
  · intro p _
    rfl

theorem psi_no_global_deficit {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (A : ℝ) :
    ¬ ∀ n : ℕ, psi n ≤ c * n + A := by
  intro h
  obtain ⟨N,hn,hN⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      (eventually_gt_atTop ((1+c+A)/(1-c))))).exists
  change (1+c+A)/(1-c) < Real.log N at hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hn
  have hu : Real.log (N.factorial : ℝ) ≤ c * N * (1 + Real.log N) + N * A := by
    rw [← sum_psi_floor]
    calc
      _ ≤ ∑ d ∈ Icc 1 N, (c * N * (d:ℝ)⁻¹ + A) := by
        refine sum_le_sum fun d hd => (h (N/d)).trans ?_
        rw [mul_assoc, ← div_eq_mul_inv]
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
        have hq : (↑(N/d) : ℝ) ≤ (N:ℝ) / d := (le_div_iff₀ hd0).mpr
          (by exact_mod_cast Nat.div_mul_le_self N d)
        exact add_le_add (mul_le_mul_of_nonneg_left hq hc) le_rfl
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        have hH := harmonic_le_one_add_log N
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hH
        simpa using add_le_add (mul_le_mul_of_nonneg_left hH (mul_nonneg hc hN0.le))
          (le_refl ((N:ℝ) * A))
  have he := Real.pow_div_factorial_le_exp N hN0.le N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hl := Real.log_le_log (div_pos (pow_pos hN0 N) hf) he
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hl
  have ht := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by linarith : 0 < 1-c)).mp hN) hN0
  linarith only [ht, hl, hu]

theorem theta_no_global_deficit {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (A : ℝ) :
    ¬ ∀ n : ℕ, theta n ≤ c * n + A := by
  intro h
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  let δ := (1-c)/2
  have hd : 0 < δ := by unfold δ; linarith
  apply psi_no_global_deficit (c := c+δ) (by linarith) (by unfold δ; linarith)
    (A + C^2 / (4*δ))
  intro n
  have hy : C * Real.sqrt n ≤ δ * n + C^2 / (4*δ) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2*δ*Real.sqrt n - C),
      congrArg (fun x : ℝ => 4*δ^2*x) (Real.sq_sqrt (Nat.cast_nonneg n))]
  linarith only [h n, hC n, hy]

/-- Every fixed trimming at the left endpoint preserves the lower limsup. -/
theorem frequently_trimmed_theta {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (L : ℕ) :
    ∃ᶠ N : ℕ in atTop, c * N <
      theta (↑(2*N-1) : ℝ) - theta (↑(N+L) : ℝ) := by
  by_contra h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (not_frequently.mp h)
  let b := (1+c)/2
  have hcb : c < b := by unfold b; linarith
  have hb : 0 ≤ b := hc.trans hcb.le
  obtain ⟨R,hR⟩ := exists_nat_gt (b*((L:ℝ)+2)/(b-c))
  have hr := (div_lt_iff₀ (sub_pos.mpr hcb)).mp hR
  let T := 2*(R+M+L+2)
  apply theta_no_global_deficit hb (by unfold b; linarith) (theta T)
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x ≤ T
    · exact (theta_mono (by exact_mod_cast hx : (x:ℝ) ≤ T)).trans
        (le_add_of_nonneg_left (mul_nonneg hb (Nat.cast_nonneg _)))
    let N := x/2 + 1
    have hN : M ≤ N := by unfold N; unfold T at hx; omega
    have hRN : (R:ℝ) ≤ N := by exact_mod_cast (show R ≤ N by unfold N; unfold T at hx; omega)
    have hsm : N+L < x := by unfold N; unfold T at hx; omega
    have h1 := le_of_not_gt (hM N hN)
    have h2 := ih (N+L) hsm
    rw [Nat.cast_add] at h1 h2
    have h3 := theta_mono (show (x:ℝ) ≤ ↑(2*N-1) by
      exact_mod_cast (show x ≤ 2*N-1 by unfold N; omega))
    have h4 : 2*(N:ℝ) ≤ (x:ℝ)+2 := by
      exact_mod_cast (show 2*N ≤ x+2 by unfold N; omega)
    linarith only [h1,h2,h3,hr,mul_le_mul_of_nonneg_left h4 hb,
      mul_le_mul_of_nonneg_right hRN (sub_pos.mpr hcb).le]

end
#print axioms sum_psi_floor
#print axioms psi_no_global_deficit
#print axioms frequently_trimmed_theta
end TwinPrimes.H1Record156
