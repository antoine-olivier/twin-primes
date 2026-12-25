import TwinPrimes.TwistedWeights.Quadratic

/-!
# Wave W26: Complete Theorem `F_twist ⟹ Infinitely Many Twin Primes` (without `λ`, without `HC3`)

Directly connects the twisted identity `Ftwist` from `TwinPrimes.TwistedWeights.Quadratic` to the final theorem
of infinitely many twin primes `∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime`:
1. **Exact decomposition identity** (for any `u`, any `x`, any function `χ : ℕ → ℝ` with
   `χ 1 = 1` and `χ q ∈ {-1, 0, 1}` for every prime `q`):
   `Npos u x ≤ SFtwist χ u x + SFtwistBad χ u x + 3 * Tw u x`,
   with no non-squarefree `o(Π₂)` error and **without the Liouville function `λ`**.
2. **Abstract theorem `twin_primes_of_Ftwist_hypotheses`**:
   If `HBFI K`, `HPasc K u`, `HSFtwist χ K u δ_F`, `HSFtwistBad χ K u δ_bad` with
   `δ_F + δ_bad < Lbound u`, then there exist infinitely many prime pairs `(p, p + 2)`.
3. **Instance `u = 3.99` (`twin_primes_of_Ftwist_bound`)**:
   **Without `HC3` or `hI3num`** (unlike `TwinPrimes.WFlatWeights.Definition` and `TwinPrimes.WFlatWeights.SiegelCharacters`), any budget
   `δ_F + δ_bad ≤ 105917 / 100000` (`1.05917`, i.e., `+85.3 %` over `0.57161` from `W21-R1`)
   implies, under the remaining hypotheses of the theorem, infinitely many twin primes.

@domain TwistedWeights
@role quadratic-twist-twin-prime-reduction
@status conditional
@requires Quadratic
@provides SFtwist, SFtwistBad, HSFtwist, HSFtwistBad, one_sub_Ftwist_prime_le_of_three, Npos_le_SFtwist_add_bad_add_three_Tw, twin_primes_of_Ftwist_hypotheses, twin_primes_of_Ftwist_bound
@combines-with QuarticGaussian, Quadratic
-/

open Filter

namespace TwinSp

noncomputable section

/-- Twisted sum `SFtwist χ u x = ∑_{p ∈ sifted u x} Ftwist χ (p + 2)`. -/
def SFtwist (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, Ftwist χ (p + 2)

/-- Error sum over composites in `sifted u x`:
`SFtwistBad χ u x = ∑_{p ∈ sifted u x, ¬(p+2).Prime} (1 - Ftwist χ (p + 2))`. -/
def SFtwistBad (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ (sifted u x).filter (fun p => ¬ (p + 2).Prime), (1 - Ftwist χ (p + 2))

/-- Hypothesis `HSFtwist`: `limsup SFtwist χ u x / Π₂(K, x) ≤ δ`. -/
def HSFtwist (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist χ u x ≤ (δ + ε) * Pi2 K x

/-- Hypothesis `HSFtwistBad`: `limsup SFtwistBad χ u x / Π₂(K, x) ≤ δ`. -/
def HSFtwistBad (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwistBad χ u x ≤ (δ + ε) * Pi2 K x

/-- On a prime `q`, if `χ 1 = 1` and `χ q ∈ {-1, 0, 1}`, then `1 - Ftwist χ q ≤ 3`. -/
theorem one_sub_Ftwist_prime_le_of_three {χ : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hχ1 : χ 1 = 1) (hχq : χ q = -1 ∨ χ q = 0 ∨ χ q = 1) :
    1 - Ftwist χ q ≤ 3 := by
  rw [Ftwist_prime hq hχ1]
  rcases hχq with h | h | h <;> rw [h] <;> norm_num

/-- **Exact combinatorial inequality** (no `o(Π₂)` error and no `λ`):
`Npos u x ≤ SFtwist χ u x + SFtwistBad χ u x + 3 * Tw u x`. -/
theorem Npos_le_SFtwist_add_bad_add_three_Tw {χ : ℕ → ℝ} (hχ1 : χ 1 = 1)
    (hχvals : ∀ q : ℕ, q.Prime → χ q = -1 ∨ χ q = 0 ∨ χ q = 1)
    (u : ℝ) (x : ℕ) :
    Npos u x ≤ SFtwist χ u x + SFtwistBad χ u x + 3 * Tw u x := by
  have hsplit : Npos u x - SFtwist χ u x =
      ∑ p ∈ sifted u x, (1 - Ftwist χ (p + 2)) := by
    unfold Npos SFtwist
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart : ∑ p ∈ sifted u x, (1 - Ftwist χ (p + 2)) =
      (∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist χ (p + 2))) +
      SFtwistBad χ u x := by
    unfold SFtwistBad
    rw [Finset.sum_filter_add_sum_filter_not]
  have hprime_le :
      ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist χ (p + 2)) ≤
        3 * Tw u x := by
    calc
      ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist χ (p + 2))
          ≤ ∑ _p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (3 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp2 : (p + 2).Prime := (Finset.mem_filter.mp hp).2
            exact one_sub_Ftwist_prime_le_of_three hp2 hχ1 (hχvals (p + 2) hp2)
      _ = 3 * Tw u x := by
            unfold Tw
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
  linarith

private lemma twin_primes_of_Tw_lb_w26 {K u c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hTw : ∀ᶠ x : ℕ in atTop, c * Pi2 K x ≤ Tw u x) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  intro N
  by_contra hcon
  push Not at hcon
  have hcnt : ∀ x : ℕ, twinCount x ≤ N + 1 := by
    intro x
    calc
      twinCount x ≤ (Finset.range (N + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        by_contra hc'
        exact hcon p (by omega) hp.2.1 hp.2.2
      _ = N + 1 := Finset.card_range _
  have hlim := (Pi2_tendsto hK).const_mul_atTop hc
  have hbig := hlim.eventually_ge_atTop ((N : ℝ) + 2)
  obtain ⟨x, hx1, hx2⟩ := (hTw.and hbig).exists
  have h3 := Tw_le_twinCount u x
  have h4 := hcnt x
  have h5 : (twinCount x : ℝ) ≤ N + 1 := by exact_mod_cast h4
  linarith

private lemma Npos_lb_w26 {K u η : ℝ} (hu0 : 0 < u) (hu1 : 5 / 2 < u) (hu2 : u ≤ 4)
    (hBFI : HBFI K) (hPasc : HPasc K u) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (Lbound u - 2 * η) * Pi2 K x ≤ Npos u x := by
  have hlogdiv : Real.log (3 / (2 * u - 5)) = Real.log 3 - Real.log (2 * u - 5) :=
    Real.log_div (by norm_num) (by linarith)
  filter_upwards [hBFI η hη, hPasc η hη] with x h1 h2
  have e1 := buchstab_split u hu0 (by linarith) x
  have hL : Lbound u = 3 / 2 * Real.log 3 - 4 * Real.log 2 + 2 * Real.log (2 * u - 5) := rfl
  rw [hlogdiv] at h2
  rw [hL]
  linarith

/-- **Abstract theorem `W26-R1` (`Ftwist ⟹ infinitely many twin primes`, no `HC3`, no `λ`)**:
If `δ_F + δ_bad < Lbound u`, then there exist infinitely many twin primes. -/
theorem twin_primes_of_Ftwist_hypotheses
    (χ : ℕ → ℝ) (hχ1 : χ 1 = 1)
    (hχvals : ∀ q : ℕ, q.Prime → χ q = -1 ∨ χ q = 0 ∨ χ q = 1)
    (K : ℝ) (hK : 0 < K) (u δ_F δ_bad : ℝ) (hu1 : 5 / 2 < u) (hu2 : u ≤ 4)
    (hBFI : HBFI K) (hPasc : HPasc K u)
    (hF : HSFtwist χ K u δ_F) (hBad : HSFtwistBad χ K u δ_bad)
    (hnum : δ_F + δ_bad < Lbound u) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hu0 : 0 < u := by linarith
  set m : ℝ := Lbound u - (δ_F + δ_bad) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  have hc : 0 < m / 6 := by positivity
  refine twin_primes_of_Tw_lb_w26 hK hc (u := u) ?_
  have hN := Npos_lb_w26 hu0 hu1 hu2 hBFI hPasc hη
  filter_upwards [hN, hF η hη, hBad η hη] with x hNx hFx hBadx
  have hcomb := Npos_le_SFtwist_add_bad_add_three_Tw hχ1 hχvals u x
  have hP := Pi2_nonneg hK.le x
  have hlin : (m / 2) * Pi2 K x = ((Lbound u - 2 * η) - (δ_F + η) - (δ_bad + η)) * Pi2 K x := by
    simp only [m, η]; ring
  linarith

/-- **Instance `W26-R1` (`u = 3.99`, budget `1.05917`, zero `HC3`, zero `hI3num`, zero `λ`)**:
Any bound `HSFtwist` + `HSFtwistBad` summing to `≤ 105917 / 100000` (`+85.3 %` over
`0.57161` from `W21-R1`) implies, under the remaining hypotheses of the theorem, infinitely many twin primes. -/
theorem twin_primes_of_Ftwist_bound
    (χ : ℕ → ℝ) (hχ1 : χ 1 = 1)
    (hχvals : ∀ q : ℕ, q.Prime → χ q = -1 ∨ χ q = 0 ∨ χ q = 1)
    (K : ℝ) (hK : 0 < K) (δ_F δ_bad : ℝ)
    (hsum : δ_F + δ_bad ≤ 105917 / 100000)
    (hBFI : HBFI K) (hPasc : HPasc K (399 / 100))
    (hF : HSFtwist χ K (399 / 100) δ_F)
    (hBad : HSFtwistBad χ K (399 / 100) δ_bad) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_Ftwist_hypotheses χ hχ1 hχvals K hK (399 / 100) δ_F δ_bad
    (by norm_num) (by norm_num) hBFI hPasc hF hBad ?_
  have h1 := log3_lb
  have h2 := log_298_100_lb
  have h3 := log2_ub
  unfold Lbound
  have e : (2 * (399 / 100 : ℝ) - 5) = 298 / 100 := by norm_num
  rw [e]
  norm_num at h1 h2 h3 ⊢
  linarith

end

#print axioms Npos_le_SFtwist_add_bad_add_three_Tw
#print axioms twin_primes_of_Ftwist_hypotheses
#print axioms twin_primes_of_Ftwist_bound

end TwinSp
