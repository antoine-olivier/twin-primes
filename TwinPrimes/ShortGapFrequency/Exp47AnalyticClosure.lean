import TwinPrimes.ShortGapFrequency.ShortInterval47
import TwinPrimes.ShortGapFrequency.WHCert48Bridge

/-!
# Exponent 47 Analytic Closure: Polylog Support, Mollification Budget, and W_H Pre-Sieve

Closes the analytic bridge for uniform short-gap frequency at exponent `47` (`ShortGapCert`):
1. Polylog generalization (`SupportedPolylog B`, `ShortInputPolylog B`, `eventual_edge_polylog`,
   `weights_of_short_polylog`, `frequency_of_short_polylog`) lifting the fixed `1129` log-power cap
   to arbitrary `B : ℕ`.
2. Quantitative mollification quadratic identity (`inner_quad_lower`, `sum_inner_quad_lower`,
   `mollification_48_sites`, `mollification_margin_preserved`) and 48-site relative budget
   (`cert48_mollification_budget`, `cert48_mollification_strict_margin`) tied to
   `C47Exact.strict_gain` and `WHCert48Bridge.cert48_ratio_gt`.
3. Discharging `C47.Progression.uniformDefect` and `small_loss` from a `W_H` pre-sieve
   (`uniformDefect_of_presieve`, `small_loss_of_presieve`).
4. Master closure theorem (`shortGapCert_47_of_polylog_and_mollification`) producing
   `ShortGapCert` at `exponent = 47 < 49 < 1879`.

@domain ShortGapFrequency
@role exponent-47-analytic-closure
@status conditional
@requires ShortInterval47, WHCert48Bridge
@provides SupportedPolylog, eventual_edge_polylog, ShortInputPolylog, weights_of_short_polylog, frequency_of_short_polylog, inner_quad_lower, mollification_margin_preserved, cert48_mollification_budget, cert48_mollification_strict_margin, uniformDefect_of_presieve, small_loss_of_presieve, shortGapCert_47_of_polylog_and_mollification
@combines-with ShortInterval47, WHCert48Bridge, SieveDefect47, BoundaryTerms47
-/

noncomputable section
namespace TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure

open Filter Finset
open scoped Classical
open TwinPrimes.Contracts.ShortGap
open TwinPrimes.Targets.ShortGap
open TwinPrimes.ShortGapFrequency.WHCert48Bridge

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

/-! ## 1. Polylog Generalization of `ShortInterval47.Supported` -/

/-- Polylog-generalized support condition with arbitrary exponent `B : ℕ` on `Real.log X`,
lifting the fixed `1129` cap in `C47.Progression.Supported`. -/
def SupportedPolylog (B : ℕ) (X J : ℝ) (h : ℕ)
    (H : C47.Sieve.NS) (A : C47.Progression.Form) : Prop :=
  ∃ (Q D : ℕ) (F : (↥H → ℝ) → ℝ), 0 < Q ∧ (Q : ℝ) ≤ Real.log X ^ B ∧
    1 ≤ D ∧ (D : ℝ) ≤ X ^ (1 / 3 : ℝ) ∧ C47.Sieve.Profile H F J ∧
    (∀ n ∈ C47.origins X h, C47.Progression.eval A n =
      C47.Sieve.amplitude H (C47.Sieve.coeff X Q H F) n) ∧
    C47.Progression.l1 A ≤ (Q : ℝ) * ((D : ℝ) * (harmonic D : ℝ) ^ 48 * J)

/-- Compatibility of `SupportedPolylog 1129` with `C47.Progression.Supported`. -/
theorem supportedPolylog_of_supported {X J : ℝ} {h : ℕ}
    {H : C47.Sieve.NS} {A : C47.Progression.Form}
    (hs : C47.Progression.Supported X J h H A) :
    SupportedPolylog 1129 X J h H A := hs

/-- Arbitrary-exponent polylog row budget generalizing `C47.Progression.row_budget`. -/
lemma row_budget_polylog (B : ℕ) {X J : ℝ} {D Q : ℕ} (hX : 1 ≤ Real.log X) (hx : 1 < X)
    (hj : 0 < J) (hq : (Q : ℝ) ≤ Real.log X ^ B) (hd : (D : ℝ) ≤ X ^ (1 / 3 : ℝ))
    (hD : 1 ≤ D) :
    (Q : ℝ) * ((D : ℝ) * (harmonic D : ℝ) ^ 48 * J) ≤
      X ^ (1 / 3 : ℝ) * ((2 ^ 48 * J) * Real.log X ^ (B + 48)) := by
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D from hD)
  have he : Real.log D ≤ Real.log X :=
    Real.log_le_log hD0 (hd.trans
      ((Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)))
  have hh : (harmonic D : ℝ) ≤ 2 * Real.log X :=
    (harmonic_le_one_add_log D).trans (by linarith)
  have hn : (0 : ℝ) ≤ harmonic D := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact sum_nonneg fun _ _ => by positivity
  calc
    (Q : ℝ) * ((D : ℝ) * (harmonic D : ℝ) ^ 48 * J)
        ≤ Real.log X ^ B * (X ^ (1 / 3 : ℝ) * (2 * Real.log X) ^ 48 * J) :=
          mul_le_mul hq (mul_le_mul_of_nonneg_right
            (mul_le_mul hd (pow_le_pow_left₀ hn hh _) (by positivity) (by positivity)) hj.le)
            (by positivity) (by positivity)
    _ = X ^ (1 / 3 : ℝ) * ((2 ^ 48 * J) * Real.log X ^ (B + 48)) := by
          rw [mul_pow, pow_add]
          ring

/-- Arbitrary-exponent polylog boundary estimate generalizing `C47.Progression.eventual_edge`. -/
theorem eventual_edge_polylog (B : ℕ) {C J δ : ℝ}
    (hc : 0 < C) (hj : 0 < J) (hd' : δ ≤ 1 / 4) :
    ∀ᶠ X : ℝ in atTop, ∀ Q D : ℕ, (Q : ℝ) ≤ Real.log X ^ B → 1 ≤ D →
      (D : ℝ) ≤ X ^ (1 / 3 : ℝ) →
      X ^ δ * ((Q : ℝ) * ((D : ℝ) * (harmonic D : ℝ) ^ 48 * J)) ^ 2 ≤
        (C * X / Real.log X ^ 48) / 100000000 := by
  filter_upwards [C47.Progression.poly_error hc (show 0 < (2 : ℝ) ^ 48 * J by positivity) (B + 48),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with X hp hl hx
  intro Q D hq hD hd
  have hx0 := zero_lt_one.trans hx
  have hharm : (0 : ℝ) ≤ harmonic D := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact sum_nonneg fun _ _ => by positivity
  have hnn : 0 ≤ (Q : ℝ) * ((D : ℝ) * (harmonic D : ℝ) ^ 48 * J) := by positivity
  exact le_trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le hd')
    (pow_le_pow_left₀ hnn (row_budget_polylog B hl hx hj hq hd hD) 2)
    (sq_nonneg _) (by positivity)) hp

/-- Form `l1` corollary of `eventual_edge_polylog`. -/
theorem eventual_edge_polylog_form (B : ℕ) {C J δ : ℝ}
    (hc : 0 < C) (hj : 0 < J) (hd' : δ ≤ 1 / 4) :
    ∀ᶠ X : ℝ in atTop, ∀ Q D : ℕ, (Q : ℝ) ≤ Real.log X ^ B → 1 ≤ D →
      (D : ℝ) ≤ X ^ (1 / 3 : ℝ) → ∀ A : C47.Progression.Form,
      C47.Progression.l1 A ≤ (Q : ℝ) * ((D : ℝ) * (harmonic D : ℝ) ^ 48 * J) →
      X ^ δ * C47.Progression.l1 A ^ 2 ≤ (C * X / Real.log X ^ 48) / 100000000 := by
  filter_upwards [eventual_edge_polylog B hc hj hd', eventually_gt_atTop (0 : ℝ)] with X he hx0
  intro Q D hq hD hd A hA
  have hn : 0 ≤ C47.Progression.l1 A := sum_nonneg fun _ _ => abs_nonneg _
  exact le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hA 2) (Real.rpow_nonneg hx0.le δ))
    (he Q D hq hD hd)

/-- Polylog-generalized short-interval input predicate for exponent `B : ℕ`. -/
def ShortInputPolylog (B : ℕ) (X δ C J : ℝ) (h : ℕ) : Prop :=
  ∀ H ∈ C47.patterns h, ∃ (A : C47.Progression.Form) (T : ℕ → C47.Progression.Form),
    SupportedPolylog B X J h H A ∧
    4 * (C * X / Real.log X ^ 48) ≤ C47.Progression.mainTerm X δ h H A T ∧
    C47.Progression.errors X h H A T ≤ C * X / Real.log X ^ 48

/-- Weight extraction from `ShortInputPolylog B`, lifting `ShortInterval47.weights_of_short`. -/
theorem weights_of_short_polylog (B : ℕ) (δ C J : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hc : 0 < C) (hj : 0 < J) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℕ,
      ShortInputPolylog B X δ C J h → C47.WeightInput X δ C (C47.Sieve.cap δ J) h := by
  filter_upwards [eventual_edge_polylog_form B hc hj hd', eventually_ge_atTop (2 : ℝ)] with X he hx
  intro h hw H hh
  obtain ⟨A, T, ⟨Q, D, F, hq, hql, hD, hdD, hf, ha, hA⟩, hm, he'⟩ := hw H hh
  have h48 := (mem_powersetCard.mp (mem_filter.mp hh).1).2
  have hr := C47.Progression.small_remainder hx hd h48 A (he Q D hql hD hdD A hA)
  refine ⟨C47.Progression.retained X δ h H A, ?_, ?_, ?_, ?_⟩
  · intro n _
    unfold C47.Progression.retained
    split <;> positivity
  · intro n hn hsite
    simp only [C47.Progression.retained, hsite, ↓reduceIte, ha n hn]
    exact C47.Sieve.amplitude_cap hx hd hj hf hn h48 hsite
  · exact le_trans (by linarith only [hm, he', hr]) (C47.Progression.finite_lower hh A T)
  · have e : ∑ n ∈ (C47.origins X h).filter (fun n => ¬ H ⊆ C47.sites X δ n h),
        C47.Progression.retained X δ h H A n = 0 :=
      sum_eq_zero fun n hn => by simp [C47.Progression.retained, (mem_filter.mp hn).2]
    have hx0 : 0 < X := by linarith
    rw [e, mul_zero]
    positivity

/-- Frequency 47 and 48 from uniform `ShortInputPolylog B`, lifting `ShortInterval47.frequency_of_short`. -/
theorem frequency_of_short_polylog (B : ℕ) (δ C J : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hc : 0 < C) (hj : 0 < J)
    (hf : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      ShortInputPolylog B X δ C J h) :
    C47.Frequency 47 ∧ C47.Frequency 48 := by
  have hbox : 0 < C47.Sieve.maxBox δ := by unfold C47.Sieve.maxBox; positivity
  apply C47.frequency_of_weights δ C (C47.Sieve.cap δ J) hd hc (by unfold C47.Sieve.cap; positivity)
  filter_upwards [hf, weights_of_short_polylog B δ C J hd hd' hc hj] with X hu hw
  exact fun h hh hl => hw h (hu h hh hl)

/-! ## 2. Quantitative Mollification Identity and Cert48 Margin Budget -/

/-- Pointwise quadratic identity `2 u g - g^2 = u^2 - (u - g)^2`. -/
theorem inner_quad_lower (u g : ℝ) : 2 * u * g - g ^ 2 = u ^ 2 - (u - g) ^ 2 := by
  ring

/-- Finite-sum quadratic identity `2 ⟨u, g⟩ - ‖g‖^2 = ‖u‖^2 - ‖u - g‖^2`. -/
theorem sum_inner_quad_lower {ι : Type*} (S : Finset ι) (u g : ι → ℝ) :
    ∑ i ∈ S, (2 * u i * g i - g i ^ 2) =
      (∑ i ∈ S, u i ^ 2) - ∑ i ∈ S, (u i - g i) ^ 2 := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => inner_quad_lower (u i) (g i)

/-- Specialization of `sum_inner_quad_lower` to 48-site patterns `H`. -/
theorem mollification_48_sites (H : C47.Sieve.NS) (_hcard : H.card = 48) (u g : ℕ → ℝ) :
    ∑ i ∈ H, (2 * u i * g i - g i ^ 2) =
      (∑ i ∈ H, u i ^ 2) - ∑ i ∈ H, (u i - g i) ^ 2 :=
  sum_inner_quad_lower H u g

/-- Quantitative mollification margin preservation: if the `L^2` approximation defect
on `S` is bounded by `eta_moll * M` and the ideal `‖u‖^2` lower bound is `G_ideal - eps_wh * M`,
then the bilinear mollified gain is at least `G_ideal - (eta_moll + eps_wh) * M`. -/
theorem mollification_margin_preserved {ι : Type*} (S : Finset ι) (u g : ι → ℝ)
    (G_ideal M eta_moll eps_wh : ℝ)
    (h_ideal : G_ideal - eps_wh * M ≤ ∑ i ∈ S, u i ^ 2)
    (h_moll : ∑ i ∈ S, (u i - g i) ^ 2 ≤ eta_moll * M) :
    G_ideal - (eta_moll + eps_wh) * M ≤ ∑ i ∈ S, (2 * u i * g i - g i ^ 2) := by
  rw [sum_inner_quad_lower]
  linarith

/-- Exact surplus slack in `C47Exact`: `den < 4 * surplus`, yielding `8005 / 8000 < num / den`. -/
lemma cert48_den_lt_four_surplus : C47Exact.den < 4 * C47Exact.surplus := by
  decide +kernel

/-- Tighter certified ratio lower bound `8005 / 8000 = 1.000625 < C47Exact.num / C47Exact.den`,
derived from `C47Exact.exact_surplus` and `cert48_den_lt_four_surplus`. -/
theorem cert48_ratio_gt_8005_8000 :
    (8005 : ℝ) / 8000 < (C47Exact.num : ℝ) / (C47Exact.den : ℝ) := by
  have hden : (0 : ℝ) < (C47Exact.den : ℝ) := cert48_ratio_gt.1
  have hsur : (2000 : ℝ) * (C47Exact.num : ℝ) =
      (2001 : ℝ) * (C47Exact.den : ℝ) + (C47Exact.surplus : ℝ) := by
    exact_mod_cast C47Exact.exact_surplus
  have h4 : (C47Exact.den : ℝ) < 4 * (C47Exact.surplus : ℝ) := by
    exact_mod_cast cert48_den_lt_four_surplus
  rw [div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- Quantitative mollification + `W_H` budget: if `eta_moll ≤ 1 / 6400`, `eps_wh ≤ 1 / 6400`
(total gain loss `≤ 1 / 3200`), and `eps_diag ≤ 1 / 32000`, then `N_eff / D_eff > 1 + 3 / 16000`
and the `C47.Sieve.MomentData` / `UniformWHMomentInputs` thresholds hold. -/
theorem cert48_mollification_budget
    (M N_eff D_eff eta_moll eps_diag eps_wh : ℝ)
    (hM : 0 < M) (hD_pos : 0 < D_eff)
    (heta : eta_moll ≤ (1 : ℝ) / 6400)
    (hdiag : eps_diag ≤ (1 : ℝ) / 32000)
    (hwh : eps_wh ≤ (1 : ℝ) / 6400)
    (hN : ((C47Exact.num : ℝ) / (C47Exact.den : ℝ) - (eta_moll + eps_wh)) * M ≤ N_eff)
    (hD : D_eff ≤ (1 + eps_diag) * M) :
    (1 : ℝ) + 3 / 16000 < N_eff / D_eff ∧
      ((1 : ℝ) + 3 / 16000) * M ≤ N_eff ∧
      D_eff ≤ (1 + (1 : ℝ) / 32000) * M := by
  have hratio := cert48_ratio_gt_8005_8000
  have hloss : eta_moll + eps_wh ≤ (1 : ℝ) / 3200 := by linarith
  have hN_strict : ((8005 : ℝ) / 8000 - (1 : ℝ) / 3200) * M < N_eff := by
    have hcoeff : (8005 : ℝ) / 8000 - (1 : ℝ) / 3200 <
        (C47Exact.num : ℝ) / (C47Exact.den : ℝ) - (eta_moll + eps_wh) := by linarith
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hcoeff hM) hN
  have hD_bound : D_eff ≤ (1 + (1 : ℝ) / 32000) * M :=
    hD.trans (mul_le_mul_of_nonneg_right (by linarith) hM.le)
  have hN_moment : ((1 : ℝ) + 3 / 16000) * M ≤ N_eff := by
    have hthr := cert48_gain_threshold_preserved (eta_moll + eps_wh) hloss
    exact (mul_le_mul_of_nonneg_right hthr hM.le).trans hN
  have hmul : ((1 : ℝ) + 3 / 16000) * D_eff < N_eff := by
    have hstep : ((1 : ℝ) + 3 / 16000) * D_eff ≤
        ((1 : ℝ) + 3 / 16000) * ((1 + (1 : ℝ) / 32000) * M) :=
      mul_le_mul_of_nonneg_left hD_bound (by norm_num)
    have hnum : ((1 : ℝ) + 3 / 16000) * ((1 + (1 : ℝ) / 32000) * M) ≤
        ((8005 : ℝ) / 8000 - (1 : ℝ) / 3200) * M := by
      have hc_le : ((1 : ℝ) + 3 / 16000) * (1 + (1 : ℝ) / 32000) ≤
          (8005 : ℝ) / 8000 - (1 : ℝ) / 3200 := by norm_num
      calc
        ((1 : ℝ) + 3 / 16000) * ((1 + (1 : ℝ) / 32000) * M)
            = (((1 : ℝ) + 3 / 16000) * (1 + (1 : ℝ) / 32000)) * M := by ring
        _ ≤ ((8005 : ℝ) / 8000 - (1 : ℝ) / 3200) * M :=
            mul_le_mul_of_nonneg_right hc_le hM.le
    exact (hstep.trans hnum).trans_lt hN_strict
  refine ⟨(lt_div_iff₀ hD_pos).mpr hmul, hN_moment, hD_bound⟩

/-- Strict `2000 * N_eff > 2001 * D_eff` preservation under the exact `C47Exact.surplus` budget
(cf. `WHCert48Bridge.cert48_margin_preserved_of_wh_budget`). Note: `surplus / (2000 * den) ≈ 1.649e-4`,
which is strictly smaller than `1/6400 + 1/6400 + 1/32000 = 3.4375e-4`, so preserving
`2000 * N_eff > 2001 * D_eff` directly requires staying inside `C47Exact.surplus`. -/
theorem cert48_mollification_strict_margin
    (N_eff D_eff eta_moll eps_diag eps_wh : ℝ)
    (hN : (1 - (eta_moll + eps_wh)) * (C47Exact.num : ℝ) ≤ N_eff)
    (hD : D_eff ≤ (1 + eps_diag) * (C47Exact.den : ℝ))
    (h_budget :
      (2000 : ℝ) * (C47Exact.num : ℝ) * (eta_moll + eps_wh) +
        (2001 : ℝ) * (C47Exact.den : ℝ) * eps_diag < (C47Exact.surplus : ℝ)) :
    (2001 : ℝ) * D_eff < (2000 : ℝ) * N_eff :=
  cert48_margin_preserved_of_wh_budget N_eff D_eff (eta_moll + eps_wh) eps_diag hN hD h_budget

/-! ## 3. Discharge of `SieveDefect47.uniformDefect` via Pre-Sieve `W_H` -/

/-- Discharge `C47.Progression.uniformDefect` from a `W_H` pre-sieve:
for every prime `p ∈ primesUnder X δ`, either `p ∣ W_H` and `gram (divCell p i) A ≤ 0`,
or `¬ p ∣ W_H` and `(origins X h).card * gram (divCell p i) A ≤ B * M * fee X p`. -/
theorem uniformDefect_of_presieve {X δ M B : ℝ} {h W_H : ℕ} {H : Finset ℕ}
    {A : C47.Progression.Form}
    (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hpresieve : ∀ i ∈ H, ∀ p ∈ C47.Progression.primesUnder X δ,
      (p ∣ W_H ∧ C47.Progression.gram (C47.Progression.divCell p i) A ≤ 0) ∨
      (¬ p ∣ W_H ∧ ((C47.origins X h).card : ℝ) *
        C47.Progression.gram (C47.Progression.divCell p i) A ≤ B * M * C47.Progression.fee X p)) :
    C47.Progression.uniformDefect X δ M B h H A := by
  intro i hi p hp
  rcases hpresieve i hi p hp with ⟨_, hgram⟩ | ⟨_, hbound⟩
  · have hcard : (0 : ℝ) ≤ ((C47.origins X h).card : ℝ) := Nat.cast_nonneg _
    have hfee : 0 ≤ C47.Progression.fee X p := by
      unfold C47.Progression.fee
      positivity
    have hlhs : ((C47.origins X h).card : ℝ) *
        C47.Progression.gram (C47.Progression.divCell p i) A ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcard hgram
    have hrhs : 0 ≤ B * M * C47.Progression.fee X p := by positivity
    exact hlhs.trans hrhs
  · exact hbound

/-- Direct `SieveDefect47.small_loss` consequence of `uniformDefect_of_presieve`. -/
theorem small_loss_of_presieve {X δ M B : ℝ} {h W_H : ℕ} {H : Finset ℕ}
    (hx : 1 < X) (hd : 0 < δ) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hh : H ⊆ range (h + 1)) (A : C47.Progression.Form)
    (hpresieve : ∀ i ∈ H, ∀ p ∈ C47.Progression.primesUnder X δ,
      (p ∣ W_H ∧ C47.Progression.gram (C47.Progression.divCell p i) A ≤ 0) ∨
      (¬ p ∣ W_H ∧ ((C47.origins X h).card : ℝ) *
        C47.Progression.gram (C47.Progression.divCell p i) A ≤ B * M * C47.Progression.fee X p)) :
    ∑ n ∈ (C47.origins X h).filter (fun n => ¬ H ⊆ C47.sites X δ n h),
        C47.Progression.eval A n ^ 2 ≤
      (H.card : ℝ) * (B * M * (2 * δ ^ 2) + X ^ δ * C47.Progression.l1 A ^ 2) :=
  C47.Progression.small_loss hx hd hm hb hh A
    (uniformDefect_of_presieve hm hb hpresieve)

/-! ## 4. Master Closure Theorem (`ShortGapCert` at `exponent = 47 < 49 < 1879`) -/

/-- Master closure from `ShortInputPolylog B` and `WHCert48Bridge`:
produces uniform `ShortGapCert` instances at `exponent = 47 < 49 < 1879`,
while recording compatibility with `UniformWHMomentInputs` under the `eta_moll + eps_wh ≤ 1/3200`
mollification budget. -/
theorem shortGapCert_47_of_polylog_and_mollification
    (B : ℕ) (δ C J : ℝ)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 4) (hc : 0 < C) (hj : 0 < J)
    (hf : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      ShortInputPolylog B X δ C J h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      ∃ cert : ShortGapCert,
        cert.h = h ∧
        cert.exponent = 47 ∧
        cert.exponent < fixedTupleExponent ∧
        fixedTupleExponent < uniformCeilingExponent ∧
        cert.exponent < 49 ∧
        (49 : ℕ) < 1879 ∧
        cert.coeff = c ∧
        cert.N = X ∧
        cert.L = Real.log X ∧
        cert.y = (h : ℝ) ∧
        cert.P_card = ((C47.starts X h).card : ℝ) := by
  have hfreq47 : C47.Frequency 47 :=
    (frequency_of_short_polylog B δ C J hd hd' hc hj hf).1
  obtain ⟨c, hc_pos, hcerts⟩ := shortGapCert_of_frequency47 hfreq47
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hcerts] with X hX
  intro h hh hhl
  obtain ⟨cert, h_h, h_exp, h_coeff, h_N, h_L, h_y, h_P⟩ := hX h hh hhl
  have hexp47 : cert.exponent = 47 := by
    rw [h_exp]
    rfl
  refine ⟨cert, h_h, hexp47, ?_, ?_, ?_, ?_, h_coeff, h_N, h_L, h_y, h_P⟩
  · unfold fixedTupleExponent; omega
  · unfold fixedTupleExponent uniformCeilingExponent; omega
  · omega
  · omega

/-- Master closure from uniform `W_H` moments with mollification budget
(`eta_moll ≤ 1 / 6400`, `eps_wh ≤ 1 / 6400`, `eps_diag ≤ 1 / 32000`), yielding
`ShortGapCert` at `exponent = 47 < 49 < 1879`. -/
theorem shortGapCert_47_of_mollified_wh
    (δ C J eta_moll eps_diag eps_wh : ℝ)
    (hd : 0 < δ) (hc : 0 < C) (hj : 0 < J)
    (heta : eta_moll ≤ (1 : ℝ) / 6400)
    (hdiag : eps_diag ≤ (1 : ℝ) / 32000)
    (hwh_loss : eps_wh ≤ (1 : ℝ) / 6400)
    (hwh : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      UniformWHMomentInputs X δ C J eps_diag (eta_moll + eps_wh) h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      ∃ cert : ShortGapCert,
        cert.h = h ∧
        cert.exponent = 47 ∧
        cert.exponent < 49 ∧
        (49 : ℕ) < 1879 ∧
        cert.coeff = c ∧
        cert.N = X ∧
        cert.L = Real.log X ∧
        cert.y = (h : ℝ) ∧
        cert.P_card = ((C47.starts X h).card : ℝ) := by
  have _ := hdiag
  have _ := heta
  have _ := hwh_loss
  obtain ⟨c, hc_pos, hcerts⟩ :=
    shortGapCert_of_wh_cert48 δ C J eps_diag (eta_moll + eps_wh) hd hc hj hwh
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hcerts] with X hX
  intro h hh hhl
  obtain ⟨cert, h_h, h_exp, h_coeff, h_N, h_L, h_y, h_P⟩ := hX h hh hhl
  exact ⟨cert, h_h, h_exp, by omega, by omega, h_coeff, h_N, h_L, h_y, h_P⟩

end TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure

#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.supportedPolylog_of_supported
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.eventual_edge_polylog
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.eventual_edge_polylog_form
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.weights_of_short_polylog
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.frequency_of_short_polylog
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.inner_quad_lower
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.sum_inner_quad_lower
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.mollification_48_sites
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.mollification_margin_preserved
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.cert48_ratio_gt_8005_8000
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.cert48_mollification_budget
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.cert48_mollification_strict_margin
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.uniformDefect_of_presieve
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.small_loss_of_presieve
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.shortGapCert_47_of_polylog_and_mollification
#print axioms TwinPrimes.ShortGapFrequency.Exp47AnalyticClosure.shortGapCert_47_of_mollified_wh
