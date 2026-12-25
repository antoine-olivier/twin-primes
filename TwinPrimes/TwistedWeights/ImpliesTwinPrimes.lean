import TwinPrimes.TwistedWeights.Quadratic

/-!
# Vague W26 : Théorème complet `F_twist ⟹ infinité de nombres premiers jumeaux` (sans `λ`, sans `HC3`)

Connecte directement l'identité tordue `Ftwist` de `TwinPrimes.TwistedWeights.Quadratic` au théorème final d'infinité
des nombres premiers jumeaux `∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime` :
1. **Identité de décomposition exacte** (pour tout `u`, tout `x`, toute fonction `χ : ℕ → ℝ` avec
   `χ 1 = 1` et `χ q ∈ {-1, 0, 1}` pour tout premier `q`) :
   `Npos u x ≤ SFtwist χ u x + SFtwistBad χ u x + 3 * Tw u x`,
   sans aucune erreur `o(Π₂)` de non sans-carré et **sans fonction de Liouville `λ`**.
2. **Théorème abstrait `twin_primes_of_Ftwist_hypotheses`** :
   Si `HBFI K`, `HPasc K u`, `HSFtwist χ K u δ_F`, `HSFtwistBad χ K u δ_bad` avec
   `δ_F + δ_bad < Lbound u`, alors il existe une infinité de paires `(p, p + 2)` de premiers.
3. **Instance `u = 3,99` (`twin_primes_of_Ftwist_bound`)** :
   **Sans `HC3` ni `hI3num`** (contrairement à `TwinPrimes.WFlatWeights.Definition` et `TwinPrimes.WFlatWeights.SiegelCharacters`), tout budget
   `δ_F + δ_bad ≤ 105917 / 100000` (`1,05917`, soit `+85,3 %` par rapport à `0,57161` de `W21-R1`)
   implique, sous les autres hypothèses du théorème, une infinité de nombres premiers jumeaux.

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

/-- Somme tordue `SFtwist χ u x = ∑_{p ∈ sifted u x} Ftwist χ (p + 2)`. -/
def SFtwist (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, Ftwist χ (p + 2)

/-- Somme d'erreur sur les composites de `sifted u x` :
`SFtwistBad χ u x = ∑_{p ∈ sifted u x, ¬(p+2).Prime} (1 - Ftwist χ (p + 2))`. -/
def SFtwistBad (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ (sifted u x).filter (fun p => ¬ (p + 2).Prime), (1 - Ftwist χ (p + 2))

/-- Hypothèse `HSFtwist` : `limsup SFtwist χ u x / Π₂(K, x) ≤ δ`. -/
def HSFtwist (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist χ u x ≤ (δ + ε) * Pi2 K x

/-- Hypothèse `HSFtwistBad` : `limsup SFtwistBad χ u x / Π₂(K, x) ≤ δ`. -/
def HSFtwistBad (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwistBad χ u x ≤ (δ + ε) * Pi2 K x

/-- Sur un premier `q`, si `χ 1 = 1` et `χ q ∈ {-1, 0, 1}`, alors `1 - Ftwist χ q ≤ 3`. -/
theorem one_sub_Ftwist_prime_le_of_three {χ : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hχ1 : χ 1 = 1) (hχq : χ q = -1 ∨ χ q = 0 ∨ χ q = 1) :
    1 - Ftwist χ q ≤ 3 := by
  rw [Ftwist_prime hq hχ1]
  rcases hχq with h | h | h <;> rw [h] <;> norm_num

/-- **Inégalité combinatoire exacte** (sans erreur `o(Π₂)` et sans `λ`) :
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

/-- **Théorème abstrait `W26-R1` (`Ftwist ⟹ infinité de premiers jumeaux`, sans `HC3` ni `λ`)** :
Si `δ_F + δ_bad < Lbound u`, alors il existe une infinité de nombres premiers jumeaux. -/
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

/-- **Instance `W26-R1` (`u = 3,99`, budget `1,05917`, zéro `HC3`, zéro `hI3num`, zéro `λ`)** :
Toute borne `HSFtwist` + `HSFtwistBad` de somme `≤ 105917 / 100000` (`+85,3 %` par rapport à
`0,57161` de `W21-R1`) implique, sous les autres hypothèses du théorème, une infinité de nombres premiers jumeaux. -/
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
