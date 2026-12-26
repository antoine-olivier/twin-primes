import TwinPrimes.H1Record156.MainTheorem156

/-!
# From a 34-site sieve to gaps at most 154

The old analytic hypotheses are retained. The additional estimate concerns
only positive surplus on consecutive gaps of size exactly 156. The last
theorem gives a sufficient one-prime bound for this estimate.
-/

set_option autoImplicit false
namespace TwinPrimes.H1Record154
open TwinPrimes.H1Record156 Filter
noncomputable section

def ShortPair (n : ℕ) : Prop :=
  ∃ p q : ℕ, n ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 154

def Exact156 (n : ℕ) : Prop :=
  n.Prime ∧ (n + 156).Prime ∧ ∀ m : ℕ, n < m → m < n + 156 → ¬ m.Prime

private theorem separated (a b : ℕ) (ha : a ∈ h34Set) (hb : b ∈ h34Set) :
    b - a ≤ 154 ∨ (a = 0 ∧ b = 156) := by
  have check : ∀ i ∈ h34List, ∀ j ∈ h34List, j - i ≤ 154 ∨ (i = 0 ∧ j = 156) := by
    decide
  exact check a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)

/-- If two sites are prime and there is no short pair, exactly two sites
are prime and they are consecutive even in the full sequence of primes. -/
theorem only_endpoints (n : ℕ) (hn : ¬ ShortPair n) (hr : 2 ≤ h34PrimeCount n) :
    Exact156 n ∧ h34PrimeCount n = 2 := by
  let T := h34Set.filter (fun h => (n + h).Prime)
  have ht : (↑T : Set ℕ).Nontrivial := Finset.one_lt_card_iff_nontrivial.mp hr
  obtain ⟨a, ha, b, hb, hab⟩ := ht.exists_lt
  obtain ⟨haT, haP⟩ := Finset.mem_filter.mp (show a ∈ T from ha)
  obtain ⟨hbT, hbP⟩ := Finset.mem_filter.mp (show b ∈ T from hb)
  rcases separated a b haT hbT with hs | ⟨rfl, rfl⟩
  · exact (hn ⟨n+a, n+b, by omega, by omega, haP, hbP, by omega⟩).elim
  rw [Nat.add_zero] at haP
  have empty : ∀ m : ℕ, n < m → m < n + 156 → ¬ m.Prime := by
    intro m hm hlt hp
    apply hn
    by_cases h : m - n ≤ 154
    · exact ⟨n, m, le_rfl, hm, haP, hp, h⟩
    · exact ⟨m, n+156, by omega, hlt, hp, hbP, by omega⟩
  have hsub : T ⊆ ({0,156} : Finset ℕ) := by
    intro h hh
    obtain ⟨hhT, hp⟩ := Finset.mem_filter.mp hh
    have := h34Set_le_156 h hhT
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! hne
    exact empty (n+h) (by omega) (by omega) hp
  exact ⟨⟨haP, hbP, empty⟩, le_antisymm
    ((Finset.card_le_card hsub).trans (by decide)) hr⟩

open scoped Classical in
def charge (n : ℕ) (H D : ℝ) : ℝ :=
  if Exact156 n then max 0 (2*H-D) else 0

def endpointCost (i : Liu156AnalyticInputs) (x : ℝ) : ℝ :=
  ∑ n ∈ i.window x, i.ω x n * charge n (i.H x n) (i.D x n)

theorem score_le_charge (n : ℕ) (H D : ℝ) (hd : max 0 H ≤ D) (hn : ¬ ShortPair n) :
    (h34PrimeCount n : ℝ) * H - D ≤ charge n H D := by
  classical
  by_cases hr : 2 ≤ h34PrimeCount n
  · obtain ⟨he,hc⟩ := only_endpoints n hn hr
    rw [charge, ite_eq_left he, hc, Nat.cast_ofNat]
    exact le_max_right _ _
  have hzero : 0 ≤ charge n H D := by
    unfold charge
    split
    · exact le_max_left _ _
    · exact le_rfl
  refine le_trans (sub_nonpos.mpr ?_) hzero
  obtain ⟨h0,h1⟩ := max_le_iff.mp hd
  have hor : h34PrimeCount n = 0 ∨ h34PrimeCount n = 1 := by omega
  rcases hor with h | h <;> simp [h, h0, h1]

def margin : ℝ := 71394337692673 / 10 ^ 18

/-- Only cofinally many windows are needed. No claim is made that the
distribution inputs alone imply either asymptotic or the cost estimate. -/
theorem primeGapLiminf_le_154 (i : Liu156AnalyticInputs)
    (hc : ∃ c : ℝ, c < margin ∧ ∃ᶠ x in atTop, endpointCost i x ≤ c) :
    primeGapLiminf ≤ (154 : EReal) := by
  obtain ⟨c, hcm, hcheap⟩ := hc
  have hm := liu156_final_margin_pos i
  unfold margin at hcm
  have hsep := lt_sub_iff_add_lt.mp (hcm.trans_le hm)
  rw [add_comm] at hsep
  have hpos := eventually_sub_pos_of_lower_gt_tendsto
    i.rH_mean (fun x => i.D_mean x + c) _ _
    (eventually_gt_of_EReal_liminf_ge _ _ i.hrH_liminf)
    (i.hD_tendsto.add_const c) hsep
  apply primeGapLiminf_le_of_unbounded_pairs 154
  intro N
  obtain ⟨x, hcost, hx, hposx⟩ :=
    (hcheap.and_eventually ((eventually_ge_atTop ((max N i.x0 : ℕ) : ℝ)).and hpos)).exists
  have hx0 := (Nat.cast_le.mpr (le_max_right N i.x0)).trans hx
  have hlt : endpointCost i x < i.rH_mean x - i.D_mean x := by
    linarith only [hposx,hcost]
  rw [← i.hwindow_sum x hx0] at hlt
  by_contra hnone
  apply (not_le.mpr hlt)
  apply Finset.sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (i.hω_nonneg x hx0 n hn)
  apply score_le_charge _ _ _ (i.hD_majorant x hx0 n hn)
  rintro ⟨p,q,hnp,hpq⟩
  have hNn : max N i.x0 ≤ n := Nat.cast_le.mp (hx.trans (i.hwindow_ge x hx0 n hn))
  exact hnone ⟨p,q,(le_max_left _ _).trans (hNn.trans hnp),hpq⟩

/-- Equality at the threshold is insufficient for the strict positivity test. -/
theorem of_endpoint_liminf (i : Liu156AnalyticInputs)
    (hc : liminf (fun x => (endpointCost i x : EReal)) atTop < (margin : EReal)) :
    primeGapLiminf ≤ (154 : EReal) := by
  obtain ⟨c,hl,hr⟩ := EReal.exists_between_coe_real hc
  refine primeGapLiminf_le_154 i ⟨c, EReal.coe_lt_coe_iff.mp hr, ?_⟩
  exact (frequently_lt_of_liminf_lt (h := hl)).mono fun _ h =>
    (EReal.coe_lt_coe_iff.mp h).le

/-- Correct a square on the left prime by a free function that vanishes
whenever the right endpoint is prime. The sum tests only primality of n. -/
def onePrimeCost (i : Liu156AnalyticInputs) (A η : ℝ → ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ i.window x, i.ω x n * (if n.Prime then (A x n + η x n)^2 else 0)

theorem onePrime_suffices (i : Liu156AnalyticInputs) (A η : ℝ → ℕ → ℝ)
    (hA : ∀ x : ℝ, (i.x0 : ℝ) ≤ x → ∀ n ∈ i.window x, i.H x n ≤ (A x n)^2)
    (hη : ∀ x : ℝ, (i.x0 : ℝ) ≤ x → ∀ n ∈ i.window x, (n+156).Prime → η x n = 0)
    (hc : ∃ c : ℝ, c < margin ∧ ∃ᶠ x in atTop, onePrimeCost i A η x ≤ c) :
    primeGapLiminf ≤ (154 : EReal) := by
  classical
  obtain ⟨c,hc,hfreq⟩ := hc
  refine primeGapLiminf_le_154 i ⟨c,hc,?_⟩
  apply (hfreq.and_eventually (eventually_ge_atTop (i.x0 : ℝ))).mono
  rintro x ⟨hcost,hx⟩
  refine le_trans ?_ hcost
  apply Finset.sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (i.hω_nonneg x hx n hn)
  unfold charge
  split
  next he =>
    rw [ite_eq_left he.1, hη x hx n hn he.2.1, add_zero]
    apply max_le (sq_nonneg _)
    linarith only [hA x hx n hn, (max_le_iff.mp (i.hD_majorant x hx n hn)).2]
  next =>
    split
    · exact sq_nonneg _
    · exact le_rfl

#print axioms only_endpoints
#print axioms primeGapLiminf_le_154
#print axioms of_endpoint_liminf
#print axioms onePrime_suffices
end
end TwinPrimes.H1Record154
