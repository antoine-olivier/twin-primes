import TwinPrimes.ParityBarriers.MobiusSelbergThreshold
import TwinPrimes.ParityBarriers.MinimaxErasureModulus
import TwinPrimes.ParityBarriers.Rank5PushCert
import TwinPrimes.ParityBarriers.B7DilationCeiling
import TwinPrimes.ParityBarriers.FqTMonodromyGuard
import TwinPrimes.ParityBarriers.GowersUkBinaryBarrier
import TwinPrimes.DispersionBounds.Kl3CrtCompletionBarrier

/-!
# Unified Five-Regime Parity-Barrier Closure & `𝔽_q[T]` Non-Vacuity Guard

Bundles the five certified parity-barrier regimes into a single theorem
(`five_regime_parity_closure`) and proves non-vacuity and escape via the
Sawin–Shusterman `𝔽_q[T]` monodromy parity trace (`five_regime_non_vacuous_by_fqT_guard`):

- **Regime 1 (Algebraic / Sieve Truncation)**:
  Selberg `Λ²` and restriction-local `π`-dependent quadratic divisor forms (supported on
  block-unions `S₁ ∪ S₂` and depending on `π` only through `π|_{S₁ ∪ S₂}`) vanish
  identically on `μ_{Π_K}(⊥, ·)` below `ϑ < 1 - x_max` (`MobiusSelbergThreshold`), while
  `Rank5PushCert` provides the exact rational gap `5/8 < 79/125` (`7/1000`) and the
  52-term algebraic cancellation `pi5_le_theta_cancel` on `{x₄ < 1 - θ}` (the four
  continuous integral lower bounds linking the rank-5 gadget to `θ_*^(5) > 79/125` are
  external premises in `Rank5PushCert`).
- **Regime 2 (Minimax Continuity Modulus for Prime Erasure)**:
  In the critical band `1 - x_{i₀} ≤ θ < 1`, the exact minimax prime-erasure gap under
  `ε`-accurate admissible divisor products is `min 1 ((2^(K - 1) - 1) * ε)`
  (`MinimaxErasureModulus`).
- **Regime 3 (Rational `(M, B)` B7 Dilation Ceiling for CM-1-CORE)**:
  Any scaled CM-1-CORE weight `w = W/M` and bounded observable `F = G/B` satisfy
  `|∑ W G - M ∑ G| ≤ M · B · R_c(X, z)` and the corresponding filter-survival bound
  (`B7DilationCeiling`).
- **Regime 4 (Gowers `U^K` Uniformity Binary Shift-2 Barrier)**:
  For every `K ≥ 2` and `M_uk ≥ 16`, there exists a `{-1, +1}`-valued function on
  `ZMod (4 * M_uk)` with `gowersPow K f < 4 * 2^K / M_uk` and `binaryCorrTwo f > 1/4`
  (`GowersUkBinaryBarrier`).
- **Regime 5 (CRT-Factored Bilinear `Kl_3` Balanced-Scale Completion Barrier)**:
  For distinct primes `r ≠ s` at the balanced scale `|M_set| * |N_set| = r * s`
  (non-vacuously satisfiable iff `r, s ≥ 3`), the simplified single Cauchy–Schwarz
  completion upper bound (after dropping negative fiber terms) stalls at leading ratio
  `q / (M * N) = 1` (`Kl3CrtCompletionBarrier`).
- **Non-Vacuity Guard (`FqTMonodromyGuard`)**:
  `globalParityTrace π = (-1)^{|Quotient π|}` escapes Regime 1 (`(-1)^K · K! ≠ 0`) and
  separates the Regime 2 witness pair `(diracTop, witnessPr₂ t)` (extremal in the critical
  band `1 - x_{i₀} ≤ θ < 1`) by `2 * t` (strictly positive whenever `t > 0`, i.e. `ε > 0`),
  while Regime 3 is witnessed sharp at `(M, B) = (2, 3)` and rejects `|W - M| = M + 1`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace TwinPrimes.ParityBarriers.FiveRegimeParityClosure

open scoped BigOperators
open TwinPrimes.ParityBarriers.MobiusDegreeObstruction
open TwinPrimes.ParityBarriers.MobiusSelbergThreshold
open TwinPrimes.ParityBarriers.Rank5PushCert
open TwinPrimes.ParityBarriers.FqTMonodromyGuard
open TwinPrimes.ParityBarriers.GowersUkBinaryBarrier
open TwinPrimes.DispersionBounds.Kl3CrtCompletionBarrier

noncomputable section

/-- **Unified Five-Regime Parity-Barrier Closure (Regimes 1–5)**:
Cleanly bundles:
1. **Regime 1**: Restriction-local Selberg `Λ²` LCM-truncated vanishing below `1 - x_max`
   on `Π_K`, together with the exact rational gap `5/8 < 79/125` (`7/1000`) and 52-term
   algebraic cancellation (`pi5_le_theta_cancel`) on `{x₄ < 1 - θ}` from `Rank5PushCert`
   (continuous integral lower bounds in `Rank5PushCert` are external premises).
2. **Regime 2**: Exact minimax continuity modulus
   `sSup (achievableGaps xR θR ε) = min 1 ((2^(K - 1) - 1) * ε)` for `K ≥ 2`,
   `1 - xR i₀ ≤ θR < 1`, `ε ≥ 0`.
3. **Regime 3**: Rational `(M, B)` B7 dilation ceiling
   `|∑ W G - M ∑ G| ≤ M · B · R_c(X, z)` and filter survival for `IsCM1CoreScaled X z M W`.
4. **Regime 4**: Gowers `U^K` uniformity does not control binary shift-2 correlation
   (`uk_uniformity_does_not_control_binary_shift_two`).
5. **Regime 5**: CRT-factored bilinear `Kl_3` balanced-scale completion barrier
   (`balanced_scale_completion_barrier`, non-vacuously satisfiable iff `r, s ≥ 3`). -/
theorem five_regime_parity_closure
    {K : ℕ} (hK : 2 ≤ K)
    -- Regime 1 parameters
    {R : Type*} [CommRing R]
    (xQ : Fin K → ℚ) (x_max ϑ : ℚ)
    (hxQ_sum : ∑ i : Fin K, xQ i = 1)
    (hxQ_max : ∀ i : Fin K, xQ i ≤ x_max)
    (hϑ : ϑ < 1 - x_max)
    (Wsel : Finset (Fin K) → Finset (Fin K) → Setoid (Fin K) → R)
    (Gsel : ∀ S₁ S₂ : Finset (Fin K), Setoid {a : Fin K // a ∈ S₁ ∪ S₂} → R)
    (hW_lcm : ∀ S₁ S₂ π, ϑ < ∑ i ∈ S₁ ∪ S₂, xQ i → Wsel S₁ S₂ π = 0)
    (hW_supp : ∀ S₁ S₂ π, ¬ isBlockUnion π (S₁ ∪ S₂) → Wsel S₁ S₂ π = 0)
    (hW_dep : ∀ S₁ S₂ π, isBlockUnion π (S₁ ∪ S₂) →
      Wsel S₁ S₂ π = Gsel S₁ S₂ (restrictU (S₁ ∪ S₂) π))
    -- Regime 2 parameters
    (xR : Fin K → ℝ) (i₀ : Fin K) (θR ε : ℝ)
    (hxR_pos : ∀ i, 0 < xR i) (hxR_sum : ∑ i : Fin K, xR i = 1)
    (hθR_lo : 1 - xR i₀ ≤ θR) (hθR_hi : θR < 1) (hε : 0 ≤ ε)
    -- Regime 3 parameters
    (X z M B E : Nat) (W G : Nat → Int)
    (hW : B7DilationCeiling.IsCM1CoreScaled X z M W)
    (hB : 0 < B)
    (hG : ∀ n ∈ List.range' 1 X, (G n).natAbs ≤ B) :
    -- Regime 1 conclusion
    ((∑ π : Setoid (Fin K),
        (mobiusBot π : R) *
          (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K), Wsel S₁ S₂ π) = 0) ∧
     ((5 : ℝ) / 8 < (79 : ℝ) / 125 ∧ (79 : ℝ) / 125 - (5 : ℝ) / 8 = (7 : ℝ) / 1000) ∧
     (∀ (θ x₀ x₁ x₂ x₃ x₄ : ℝ),
        x₀ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → x₃ ≤ x₄ →
        x₀ + x₁ + x₂ + x₃ + x₄ = 1 → x₄ < 1 - θ →
        ∀ sub : List ℕ, divWeight x₀ x₁ x₂ x₃ x₄ sub ≤ θ → pi5DivCoeff sub = 0)) ∧
    -- Regime 2 conclusion
    (sSup (MinimaxErasureModulus.achievableGaps xR θR ε) =
      min 1 (((2 ^ (K - 1) - 1 : ℕ) : ℝ) * ε)) ∧
    -- Regime 3 conclusion
    ((B7DilationCeiling.sumInt (fun n => W n * G n) (List.range' 1 X)
        - (M : Int) * B7DilationCeiling.sumInt G (List.range' 1 X)).natAbs
        ≤ M * B * B7DilationCeiling.R_c X z ∧
     (M * B * B7DilationCeiling.R_c X z + E <
        M * (B7DilationCeiling.sumInt G (List.range' 1 X)).natAbs →
      E < (B7DilationCeiling.sumInt (fun n => W n * G n) (List.range' 1 X)).natAbs)) ∧
    -- Regime 4 conclusion (Gowers U^K binary shift-2 barrier)
    (∀ (M_uk : ℕ) [NeZero M_uk], 16 ≤ M_uk →
      ∃ f : ZMod (4 * M_uk) → ℤ,
        IsSignValued f ∧
        gowersPow K f < 4 * (2 : ℚ) ^ K / (M_uk : ℚ) ∧
        (1 : ℚ) / 4 < binaryCorrTwo f) ∧
    -- Regime 5 conclusion (CRT-factored bilinear Kl_3 balanced-scale completion barrier)
    (∀ (r s : ℕ) [Fact r.Prime] [Fact s.Prime], r ≠ s →
      ∀ (M_set N_set : Finset (ZMod (r * s))ˣ),
        M_set.card * N_set.card = r * s →
        ∀ (α β : (ZMod (r * s))ˣ → ℂ),
          (∀ m ∈ M_set, ‖α m‖ ≤ 1) →
          (∀ n ∈ N_set, ‖β n‖ ≤ 1) →
          ∀ (a : (ZMod (r * s))ˣ),
            ((r * s : ℝ) / ((M_set.card : ℝ) * (N_set.card : ℝ)) = 1) ∧
            ‖bilinearKl3 r s M_set N_set α β a‖ ^ 2 ≤
              ((M_set.card : ℝ) * (N_set.card : ℝ)) ^ 2 *
                (1 + kappa r * kappa s / (M_set.card : ℝ))) := by
  refine ⟨⟨?_, pascadi_five_eighths_lt_rank5_push, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact selberg_lcm_vanishes_below_threshold xQ x_max ϑ hxQ_sum hxQ_max hϑ
      Wsel Gsel hW_lcm hW_supp hW_dep
  · intro θ x₀ x₁ x₂ x₃ x₄ h01 h12 h23 h34 hsum hx4 sub hle
    exact pi5_le_theta_cancel h01 h12 h23 h34 hsum hx4 sub hle
  · exact MinimaxErasureModulus.minimax_erasure_modulus_sSup hK xR i₀ θR ε
      hxR_pos hxR_sum hθR_lo hθR_hi hε
  · exact B7DilationCeiling.b7_cm1_core_ceiling_scaled X z M B W G hW hB hG
  · intro h_lb
    exact B7DilationCeiling.b7_filter_survival_scaled X z M B E W G hW hB hG h_lb
  · intro M_uk _ hM_uk
    exact uk_uniformity_does_not_control_binary_shift_two K M_uk hK hM_uk
  · intro r s _ _ hrs M_set N_set hbal α β hα hβ a
    exact balanced_scale_completion_barrier r s hrs M_set N_set hbal α β hα hβ a

/-- **Non-Vacuity Guard (via `𝔽_q[T]` Sawin–Shusterman Monodromy Trace)**:
Proves that Regimes 1–3 of the unified closure are non-vacuous:
1. **Regime 1 escape**: `globalParityTrace` has non-zero Möbius sum `(-1)^K · K! ≠ 0` on `Π_K`.
2. **Regime 2 witness separation**: on the admissible probability-distribution pair
   `(diracTop, witnessPr₂ t)` with `t = min 1 ((2^(K - 1) - 1) * ε)` (which agrees within
   `ε` on every admissible divisor product `L` with union mass `≤ θ`, and is extremal in
   the critical band `1 - xR i₀ ≤ θ < 1`), `globalParityTrace` achieves exact separation
   `2 * t` (strictly positive whenever `ε > 0`).
3. **Regime 3 sharpness & boundary sensitivity**: exact attainment at `(M, B) = (2, 3)`
   (including the observable bound `|gWitnessScaled n| ≤ 3`) and strict ceiling violation
   when `|W - M| = M + 1`. -/
theorem five_regime_non_vacuous_by_fqT_guard
    {K : ℕ} (hK : 2 ≤ K)
    (xR : Fin K → ℝ) (θR ε : ℝ)
    (hxR_nonneg : ∀ i, 0 ≤ xR i) (hxR_sum : ∑ i : Fin K, xR i = 1)
    (hθR_hi : θR < 1) (hε : 0 ≤ ε) :
    let t : ℝ := min 1 (((2 ^ (K - 1) - 1 : ℕ) : ℝ) * ε)
    -- (1) Regime 1 strictly escaped by globalParityTrace
    (∑ π : Setoid (Fin K), mobiusBot π * globalParityTrace π ≠ 0) ∧
    -- (2) Regime 2 extremal pair indistinguishable to ε on admissible products,
    --     yet separated by 2 * t under globalParityTrace
    (MinimaxErasureModulus.IsProbDist (@MinimaxErasureModulus.diracTop K) ∧
     MinimaxErasureModulus.IsProbDist (@MinimaxErasureModulus.witnessPr₂ K t) ∧
     (∀ L : List (Finset (Fin K)), ∑ i ∈ MinimaxErasureModulus.unionList L, xR i ≤ θR →
       |MinimaxErasureModulus.expect (@MinimaxErasureModulus.diracTop K)
          (MinimaxErasureModulus.rowProduct L) -
        MinimaxErasureModulus.expect (@MinimaxErasureModulus.witnessPr₂ K t)
          (MinimaxErasureModulus.rowProduct L)| ≤ ε) ∧
     |MinimaxErasureModulus.expect (@MinimaxErasureModulus.diracTop K)
        (fun π => (globalParityTrace π : ℝ)) -
      MinimaxErasureModulus.expect (@MinimaxErasureModulus.witnessPr₂ K t)
        (fun π => (globalParityTrace π : ℝ))| = 2 * t) ∧
    -- (3) Regime 3 non-trivial sharp witness (M = 2, B = 3) and corrupted witness rejection
    ((B7DilationCeiling.IsCM1CoreScaled 20 3 2 B7DilationCeiling.wWitnessScaled ∧
      (∀ n ∈ List.range' 1 20, (B7DilationCeiling.gWitnessScaled n).natAbs ≤ 3) ∧
      (B7DilationCeiling.sumInt
          (fun n => B7DilationCeiling.wWitnessScaled n * B7DilationCeiling.gWitnessScaled n)
          (List.range' 1 20)
        - (2 : Int) * B7DilationCeiling.sumInt B7DilationCeiling.gWitnessScaled
          (List.range' 1 20)).natAbs = 2 * 3 * B7DilationCeiling.R_c 20 3) ∧
     (¬ B7DilationCeiling.IsCM1CoreScaled 20 3 2 (B7DilationCeiling.wCorrupted 2) ∧
      2 * 3 * B7DilationCeiling.R_c 20 3 <
        (B7DilationCeiling.sumInt
            (fun n => B7DilationCeiling.wCorrupted 2 n * B7DilationCeiling.gWitnessScaled n)
            (List.range' 1 20)
          - (2 : Int) * B7DilationCeiling.sumInt B7DilationCeiling.gWitnessScaled
            (List.range' 1 20)).natAbs)) := by
  intro t
  have hwit := MinimaxErasureModulus.erasure_modulus_witness hK xR θR ε hxR_nonneg hxR_sum hθR_hi hε
  have hN_nonneg : (0 : ℝ) ≤ ((2 ^ (K - 1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := le_min zero_le_one (mul_nonneg hN_nonneg hε)
  have hsharp := B7DilationCeiling.b7_witness_sharp_scaled
  have hcorr := B7DilationCeiling.b7_corrupted_witness_violates_ceiling
  exact ⟨globalParityTrace_escapes_mobius K,
    ⟨hwit.1, hwit.2.1, hwit.2.2.1, globalParityTrace_separates_minimax hK t ht0⟩,
    ⟨⟨hsharp.1, hsharp.2.1, hsharp.2.2⟩, ⟨hcorr.2.1, hcorr.2.2⟩⟩⟩

#print axioms five_regime_parity_closure
#print axioms five_regime_non_vacuous_by_fqT_guard

end

end TwinPrimes.ParityBarriers.FiveRegimeParityClosure
