import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# CRT-Factored Bilinear `Kl_3` Completion Barrier

Formalizes a three-part algebraic/analytic completion-barrier certificate:
1. `kl3_crt`: CRT twisted multiplicativity of the normalized hyper-Kloosterman sum `Kl_3(t; r * s)`
   for coprime `r, s`.
2. `kl3Corr_eq`: Exact prime-modulus second-moment identity
   `C_p(n₁, n₂) = p * 1_{n₁ = n₂} - κ_p` with `κ_p = 1 + p⁻¹ + p⁻²`.
3. `bilinearKl3_completion_barrier` & `balanced_scale_completion_barrier`:
   Single Cauchy–Schwarz completion over `(ZMod (r * s))ˣ` (after dropping negative fiber terms)
   yields `‖B(α, β; a, r, s)‖² ≤ ‖α‖₂² ‖β‖₂² (r * s + κ_r κ_s |N_set|)`,
   which stalls at `q / (M * N) = 1` at the balanced scale `M * N = q`
   (non-vacuously satisfiable iff `r, s ≥ 3`, e.g. `|M_set| = r`, `|N_set| = s`).

@domain DispersionBounds
@role kl3-crt-completion-barrier
@status proved
@requires none
@provides addChar, kl3, kappa, kl3Corr, bilinearKl3, kl3_crt, kl3Corr_eq,
          bilinearKl3_completion_barrier, balanced_scale_completion_barrier
@combines-with none
-/

namespace TwinPrimes.DispersionBounds.Kl3CrtCompletionBarrier

open scoped BigOperators
open Complex

/-! ## Section 1: Additive Character on `ZMod q` -/

/-- Standard additive character `e_q(x) = exp(2πi · x.val / q)` on `ZMod q`. -/
noncomputable def addChar (q : ℕ) (x : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (q : ℂ))

lemma addChar_zero (q : ℕ) : addChar q 0 = 1 := by
  simp [addChar]

lemma addChar_add (q : ℕ) [NeZero q] (x y : ZMod q) :
    addChar q (x + y) = addChar q x * addChar q y := by
  unfold addChar
  rw [← Complex.exp_add]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hdiv : q * ((x.val + y.val) / q) + (x + y).val = x.val + y.val := by
    rw [ZMod.val_add]
    exact Nat.div_add_mod (x.val + y.val) q
  have hdivC : (q : ℂ) * (((x.val + y.val) / q : ℕ) : ℂ) + ((x + y).val : ℂ) =
      (x.val : ℂ) + (y.val : ℂ) := by
    exact_mod_cast hdiv
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (q : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (q : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (q : ℂ) +
        (((x.val + y.val) / q : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc
      2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (q : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (q : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (q : ℂ) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            ((q : ℂ) * (((x.val + y.val) / q : ℕ) : ℂ) + ((x + y).val : ℂ)) / (q : ℂ) := by
          rw [← hdivC]
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (q : ℂ) +
            (((x.val + y.val) / q : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          field_simp [hq]
          ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma addChar_neg (q : ℕ) [NeZero q] (x : ZMod q) :
    addChar q (-x) = starRingEnd ℂ (addChar q x) := by
  have h1 : addChar q x * addChar q (-x) = 1 := by
    rw [← addChar_add, add_neg_cancel, addChar_zero]
  have hconj : starRingEnd ℂ (addChar q x) =
      Complex.exp (-(2 * Real.pi * Complex.I * (x.val : ℂ) / (q : ℂ))) := by
    unfold addChar
    rw [← Complex.exp_conj]
    congr 1
    rw [map_div₀, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast, Complex.conj_natCast]
    ring
  have h2 : addChar q x * starRingEnd ℂ (addChar q x) = 1 := by
    rw [hconj, addChar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

lemma addChar_ne_one (q : ℕ) [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    addChar q a ≠ 1 := by
  intro h
  unfold addChar at h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hdiv : ((a.val : ℂ) / (q : ℂ)) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc
      2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (q : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ) := by ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
  have hmul : (a.val : ℂ) = (n : ℂ) * (q : ℂ) := (div_eq_iff hq).mp hdiv
  have hint : (a.val : ℤ) = n * (q : ℤ) := by
    have hre := congr_arg Complex.re hmul
    simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
    exact_mod_cast hre
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
  have hlt : a.val < q := ZMod.val_lt a
  have hposZ : (0 : ℤ) < (a.val : ℤ) := by exact_mod_cast hpos
  have hltZ : (a.val : ℤ) < (q : ℤ) := by exact_mod_cast hlt
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcases : n ≤ 0 ∨ 1 ≤ n := by omega
  rcases hcases with hn0 | hn1 <;> nlinarith

lemma sum_addChar (q : ℕ) [NeZero q] (a : ZMod q) :
    ∑ x : ZMod q, addChar q (a * x) = if a = 0 then (q : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [addChar_zero, ZMod.card]
  · simp only [ha, ↓reduceIte]
    set S := ∑ x : ZMod q, addChar q (a * x)
    have hshift : S = addChar q a * S := by
      calc
        S = ∑ x : ZMod q, addChar q (a * (x + 1)) := by
          exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod q))
            (fun x => addChar q (a * x))).symm
        _ = ∑ x : ZMod q, (addChar q a * addChar q (a * x)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [mul_add, mul_one, add_comm, addChar_add]
        _ = addChar q a * S := by rw [← Finset.mul_sum]
    have hsub : (1 - addChar q a) * S = 0 := by
      linear_combination hshift
    have hne : (1 : ℂ) - addChar q a ≠ 0 := sub_ne_zero.mpr (addChar_ne_one q ha).symm
    exact (mul_eq_zero.mp hsub).resolve_left hne

lemma sum_addChar_units_prime (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ∑ x : (ZMod p)ˣ, addChar p (a * x.val) = (if a = 0 then (p : ℂ) else 0) - 1 := by
  have hbij : ∑ x : (ZMod p)ˣ, addChar p (a * x.val) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, addChar p (a * x) := by
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h
      exact Units.ext h
    · intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      exact ⟨Units.mk0 b hb0, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [hbij]
  have hsum := sum_addChar p a
  have hsplit : ∑ x : ZMod p, addChar p (a * x) =
      addChar p (a * 0) + ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, addChar p (a * x) :=
    (Finset.add_sum_erase Finset.univ (fun x => addChar p (a * x))
      (Finset.mem_univ (0 : ZMod p))).symm
  rw [mul_zero, addChar_zero] at hsplit
  linear_combination hsum - hsplit

/-! ## Section 2: CRT Splitting of `addChar` and `kl3` -/

lemma chineseRemainder_fst (r s : ℕ) (hcop : Nat.Coprime r s) (x : ZMod (r * s)) :
    (ZMod.chineseRemainder hcop x).1 = ZMod.castHom (dvd_mul_right r s) (ZMod r) x := by
  simp [ZMod.chineseRemainder]

lemma chineseRemainder_snd (r s : ℕ) (hcop : Nat.Coprime r s) (x : ZMod (r * s)) :
    (ZMod.chineseRemainder hcop x).2 = ZMod.castHom (dvd_mul_left s r) (ZMod s) x := by
  simp [ZMod.chineseRemainder]

lemma addChar_crt (r s : ℕ) [NeZero r] [NeZero s] (hcop : Nat.Coprime r s)
    (x : ZMod (r * s)) :
    addChar (r * s) x =
      addChar r ((ZMod.unitOfCoprime s hcop.symm)⁻¹.val *
          ZMod.castHom (dvd_mul_right r s) (ZMod r) x) *
      addChar s ((ZMod.unitOfCoprime r hcop)⁻¹.val *
          ZMod.castHom (dvd_mul_left s r) (ZMod s) x) := by
  set πr := ZMod.castHom (dvd_mul_right r s) (ZMod r)
  set πs := ZMod.castHom (dvd_mul_left s r) (ZMod s)
  set sInv := (ZMod.unitOfCoprime s hcop.symm)⁻¹
  set rInv := (ZMod.unitOfCoprime r hcop)⁻¹
  set u : ℕ := (sInv.val * πr x).val
  set v : ℕ := (rInv.val * πs x).val
  have hcrt : ((s * u + r * v : ℕ) : ZMod (r * s)) = x := by
    apply (ZMod.chineseRemainder hcop).injective
    ext
    · rw [chineseRemainder_fst, chineseRemainder_fst]
      change πr ((s * u + r * v : ℕ) : ZMod (r * s)) = πr x
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      have hr0 : (r : ZMod r) = 0 := ZMod.natCast_self r
      rw [hr0, zero_mul, add_zero]
      have hu : (u : ZMod r) = sInv.val * πr x := ZMod.natCast_zmod_val _
      rw [hu, ← mul_assoc]
      have hs : (s : ZMod r) * sInv.val = 1 := by
        change (ZMod.unitOfCoprime s hcop.symm).val * sInv.val = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hs, one_mul]
    · rw [chineseRemainder_snd, chineseRemainder_snd]
      change πs ((s * u + r * v : ℕ) : ZMod (r * s)) = πs x
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      have hs0 : (s : ZMod s) = 0 := ZMod.natCast_self s
      rw [hs0, zero_mul, zero_add]
      have hv : (v : ZMod s) = rInv.val * πs x := ZMod.natCast_zmod_val _
      rw [hv, ← mul_assoc]
      have hr : (r : ZMod s) * rInv.val = 1 := by
        change (ZMod.unitOfCoprime r hcop).val * rInv.val = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hr, one_mul]
  have hmod : (s * u + r * v) % (r * s) = x.val := by
    have hval := congr_arg ZMod.val hcrt
    rw [ZMod.val_natCast] at hval
    exact hval
  have hdiv : (r * s) * ((s * u + r * v) / (r * s)) + x.val = s * u + r * v := by
    rw [← hmod]
    exact Nat.div_add_mod (s * u + r * v) (r * s)
  have hdivC : ((r : ℂ) * (s : ℂ)) * (((s * u + r * v) / (r * s) : ℕ) : ℂ) + (x.val : ℂ) =
      (s : ℂ) * (u : ℂ) + (r : ℂ) * (v : ℂ) := by
    exact_mod_cast hdiv
  unfold addChar
  rw [← Complex.exp_add]
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hrs : ((r * s : ℕ) : ℂ) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hr hs
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) / (r : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) / (s : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / ((r * s : ℕ) : ℂ) +
        (((s * u + r * v) / (r * s) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [Nat.cast_mul]
    calc
      2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) / (r : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) / (s : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) * (u : ℂ) + (r : ℂ) * (v : ℂ)) /
              ((r : ℂ) * (s : ℂ)) := by
            field_simp [hr, hs]
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            (((r : ℂ) * (s : ℂ)) * (((s * u + r * v) / (r * s) : ℕ) : ℂ) + (x.val : ℂ)) /
            ((r : ℂ) * (s : ℂ)) := by
          rw [← hdivC]
      _ = 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / ((r : ℂ) * (s : ℂ)) +
            (((s * u + r * v) / (r * s) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          field_simp [hr, hs]
          ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Normalized hyper-Kloosterman sum `Kl_3(t; q)`. -/
noncomputable def kl3 (q : ℕ) [NeZero q] (t : ZMod q) : ℂ :=
  (1 / (q : ℂ)) * ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ,
    addChar q (x.val + y.val + t * (x⁻¹).val * (y⁻¹).val)

/-- Unit CRT equivalence `(ZMod (r * s))ˣ ≃* (ZMod r)ˣ × (ZMod s)ˣ`. -/
noncomputable def unitsCrtEquiv (r s : ℕ) (hcop : Nat.Coprime r s) :
    (ZMod (r * s))ˣ ≃* (ZMod r)ˣ × (ZMod s)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

lemma unitsCrtEquiv_fst_val (r s : ℕ) (hcop : Nat.Coprime r s) (x : (ZMod (r * s))ˣ) :
    ((unitsCrtEquiv r s hcop x).1 : ZMod r) =
      ZMod.castHom (dvd_mul_right r s) (ZMod r) x.val :=
  chineseRemainder_fst r s hcop x.val

lemma unitsCrtEquiv_snd_val (r s : ℕ) (hcop : Nat.Coprime r s) (x : (ZMod (r * s))ˣ) :
    ((unitsCrtEquiv r s hcop x).2 : ZMod s) =
      ZMod.castHom (dvd_mul_left s r) (ZMod s) x.val :=
  chineseRemainder_snd r s hcop x.val

/-- **Part 1 (CRT Twisted Multiplicativity of `Kl_3`)**:
For coprime `r, s ≥ 1` and any `t : ZMod (r * s)`,
`Kl_3(t; r * s) = Kl_3(t * s̄³; r) * Kl_3(t * r̄³; s)`. -/
theorem kl3_crt (r s : ℕ) [NeZero r] [NeZero s] (hcop : Nat.Coprime r s)
    (t : ZMod (r * s)) :
    kl3 (r * s) t =
      kl3 r (ZMod.castHom (dvd_mul_right r s) (ZMod r) t *
          ((ZMod.unitOfCoprime s hcop.symm)⁻¹.val) ^ 3) *
      kl3 s (ZMod.castHom (dvd_mul_left s r) (ZMod s) t *
          ((ZMod.unitOfCoprime r hcop)⁻¹.val) ^ 3) := by
  set πr := ZMod.castHom (dvd_mul_right r s) (ZMod r)
  set πs := ZMod.castHom (dvd_mul_left s r) (ZMod s)
  set sInv := (ZMod.unitOfCoprime s hcop.symm)⁻¹
  set rInv := (ZMod.unitOfCoprime r hcop)⁻¹
  set e := unitsCrtEquiv r s hcop
  unfold kl3
  have hterm : ∀ x y : (ZMod (r * s))ˣ,
      addChar (r * s) (x.val + y.val + t * (x⁻¹).val * (y⁻¹).val) =
        addChar r (sInv.val * ((e x).1.val + (e y).1.val +
            πr t * ((e x).1⁻¹).val * ((e y).1⁻¹).val)) *
        addChar s (rInv.val * ((e x).2.val + (e y).2.val +
            πs t * ((e x).2⁻¹).val * ((e y).2⁻¹).val)) := by
    intro x y
    rw [addChar_crt r s hcop]
    have hrx : πr x.val = (e x).1.val := (unitsCrtEquiv_fst_val r s hcop x).symm
    have hry : πr y.val = (e y).1.val := (unitsCrtEquiv_fst_val r s hcop y).symm
    have hrx' : πr (x⁻¹).val = ((e x).1⁻¹).val := by
      have h := unitsCrtEquiv_fst_val r s hcop x⁻¹
      rw [map_inv] at h
      exact h.symm
    have hry' : πr (y⁻¹).val = ((e y).1⁻¹).val := by
      have h := unitsCrtEquiv_fst_val r s hcop y⁻¹
      rw [map_inv] at h
      exact h.symm
    have hsx : πs x.val = (e x).2.val := (unitsCrtEquiv_snd_val r s hcop x).symm
    have hsy : πs y.val = (e y).2.val := (unitsCrtEquiv_snd_val r s hcop y).symm
    have hsx' : πs (x⁻¹).val = ((e x).2⁻¹).val := by
      have h := unitsCrtEquiv_snd_val r s hcop x⁻¹
      rw [map_inv] at h
      exact h.symm
    have hsy' : πs (y⁻¹).val = ((e y).2⁻¹).val := by
      have h := unitsCrtEquiv_snd_val r s hcop y⁻¹
      rw [map_inv] at h
      exact h.symm
    change addChar r (sInv.val * πr (x.val + y.val + t * (x⁻¹).val * (y⁻¹).val)) *
        addChar s (rInv.val * πs (x.val + y.val + t * (x⁻¹).val * (y⁻¹).val)) = _
    simp only [map_add, map_mul]
    rw [hrx, hry, hrx', hry', hsx, hsy, hsx', hsy']
  simp_rw [hterm]
  -- Reindex both outer sums via `e : (ZMod (r * s))ˣ ≃* (ZMod r)ˣ × (ZMod s)ˣ`
  have hreindex :
      ∑ x : (ZMod (r * s))ˣ, ∑ y : (ZMod (r * s))ˣ,
        addChar r (sInv.val * ((e x).1.val + (e y).1.val +
            πr t * ((e x).1⁻¹).val * ((e y).1⁻¹).val)) *
        addChar s (rInv.val * ((e x).2.val + (e y).2.val +
            πs t * ((e x).2⁻¹).val * ((e y).2⁻¹).val)) =
      (∑ u₁ : (ZMod r)ˣ, ∑ u₂ : (ZMod r)ˣ,
        addChar r (sInv.val * (u₁.val + u₂.val + πr t * (u₁⁻¹).val * (u₂⁻¹).val))) *
      (∑ v₁ : (ZMod s)ˣ, ∑ v₂ : (ZMod s)ˣ,
        addChar s (rInv.val * (v₁.val + v₂.val + πs t * (v₁⁻¹).val * (v₂⁻¹).val))) := by
    have h1 :
        ∑ x : (ZMod (r * s))ˣ, ∑ y : (ZMod (r * s))ˣ,
          addChar r (sInv.val * ((e x).1.val + (e y).1.val +
              πr t * ((e x).1⁻¹).val * ((e y).1⁻¹).val)) *
          addChar s (rInv.val * ((e x).2.val + (e y).2.val +
              πs t * ((e x).2⁻¹).val * ((e y).2⁻¹).val)) =
        ∑ p : (ZMod r)ˣ × (ZMod s)ˣ, ∑ q : (ZMod r)ˣ × (ZMod s)ˣ,
          addChar r (sInv.val * (p.1.val + q.1.val + πr t * (p.1⁻¹).val * (q.1⁻¹).val)) *
          addChar s (rInv.val * (p.2.val + q.2.val + πs t * (p.2⁻¹).val * (q.2⁻¹).val)) := by
      refine Fintype.sum_equiv e.toEquiv _ _ (fun x => ?_)
      exact Fintype.sum_equiv e.toEquiv _ _ (fun y => rfl)
    rw [h1, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  rw [hreindex]
  -- Shift `u₁ ↦ sInv⁻¹ * u₁`, `u₂ ↦ sInv⁻¹ * u₂` in the `r`-sum
  have hshift_r :
      ∑ u₁ : (ZMod r)ˣ, ∑ u₂ : (ZMod r)ˣ,
        addChar r (sInv.val * (u₁.val + u₂.val + πr t * (u₁⁻¹).val * (u₂⁻¹).val)) =
      ∑ u₁ : (ZMod r)ˣ, ∑ u₂ : (ZMod r)ˣ,
        addChar r (u₁.val + u₂.val + (πr t * sInv.val ^ 3) * (u₁⁻¹).val * (u₂⁻¹).val) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft sInv⁻¹)]
    refine Finset.sum_congr rfl (fun u₁ _ => ?_)
    rw [← Equiv.sum_comp (Equiv.mulLeft sInv⁻¹)]
    refine Finset.sum_congr rfl (fun u₂ _ => ?_)
    congr 1
    simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, Units.val_mul]
    have hmul : sInv.val * (sInv⁻¹).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      sInv.val * ((sInv⁻¹).val * u₁.val + (sInv⁻¹).val * u₂.val +
          πr t * ((u₁⁻¹).val * sInv.val) * ((u₂⁻¹).val * sInv.val))
          = (sInv.val * (sInv⁻¹).val) * u₁.val + (sInv.val * (sInv⁻¹).val) * u₂.val +
            (πr t * sInv.val ^ 3) * (u₁⁻¹).val * (u₂⁻¹).val := by ring
      _ = u₁.val + u₂.val + (πr t * sInv.val ^ 3) * (u₁⁻¹).val * (u₂⁻¹).val := by
        rw [hmul, one_mul, one_mul]
  -- Shift `v₁ ↦ rInv⁻¹ * v₁`, `v₂ ↦ rInv⁻¹ * v₂` in the `s`-sum
  have hshift_s :
      ∑ v₁ : (ZMod s)ˣ, ∑ v₂ : (ZMod s)ˣ,
        addChar s (rInv.val * (v₁.val + v₂.val + πs t * (v₁⁻¹).val * (v₂⁻¹).val)) =
      ∑ v₁ : (ZMod s)ˣ, ∑ v₂ : (ZMod s)ˣ,
        addChar s (v₁.val + v₂.val + (πs t * rInv.val ^ 3) * (v₁⁻¹).val * (v₂⁻¹).val) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft rInv⁻¹)]
    refine Finset.sum_congr rfl (fun v₁ _ => ?_)
    rw [← Equiv.sum_comp (Equiv.mulLeft rInv⁻¹)]
    refine Finset.sum_congr rfl (fun v₂ _ => ?_)
    congr 1
    simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, Units.val_mul]
    have hmul : rInv.val * (rInv⁻¹).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      rInv.val * ((rInv⁻¹).val * v₁.val + (rInv⁻¹).val * v₂.val +
          πs t * ((v₁⁻¹).val * rInv.val) * ((v₂⁻¹).val * rInv.val))
          = (rInv.val * (rInv⁻¹).val) * v₁.val + (rInv.val * (rInv⁻¹).val) * v₂.val +
            (πs t * rInv.val ^ 3) * (v₁⁻¹).val * (v₂⁻¹).val := by ring
      _ = v₁.val + v₂.val + (πs t * rInv.val ^ 3) * (v₁⁻¹).val * (v₂⁻¹).val := by
        rw [hmul, one_mul, one_mul]
  rw [hshift_r, hshift_s, Nat.cast_mul]
  ring

/-! ## Section 3: Exact Prime-Modulus Second-Moment Identity -/

/-- Prime correction constant `κ_p = 1 + p⁻¹ + p⁻²`. -/
noncomputable def kappa (p : ℕ) : ℝ :=
  1 + (p : ℝ)⁻¹ + ((p : ℝ) ^ 2)⁻¹

lemma kappa_pos (p : ℕ) [Fact p.Prime] : 0 < kappa p := by
  unfold kappa
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  positivity

/-- Prime-modulus correlation `C_p(n₁, n₂) = ∑_{u ∈ (ZMod p)ˣ} Kl_3(u n₁; p) conj(Kl_3(u n₂; p))`. -/
noncomputable def kl3Corr (p : ℕ) [NeZero p] (n₁ n₂ : (ZMod p)ˣ) : ℂ :=
  ∑ u : (ZMod p)ˣ, kl3 p (u.val * n₁.val) * starRingEnd ℂ (kl3 p (u.val * n₂.val))

lemma kl3_zero_prime (p : ℕ) [Fact p.Prime] :
    kl3 p 0 = (p : ℂ)⁻¹ := by
  unfold kl3
  simp only [zero_mul, add_zero]
  have hsum : ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ, addChar p (x.val + y.val) = 1 := by
    have hsplit : ∀ x y : (ZMod p)ˣ, addChar p (x.val + y.val) =
        addChar p (1 * x.val) * addChar p (1 * y.val) := by
      intro x y
      rw [one_mul, one_mul, addChar_add]
    simp_rw [hsplit]
    rw [← Finset.sum_mul_sum]
    have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
    rw [sum_addChar_units_prime p 1]
    simp [h1]
  rw [hsum, mul_one, one_div]

/-- **Part 2 (Exact Prime-Modulus Second-Moment Identity)**:
For any prime `p` and `n₁, n₂ ∈ (ZMod p)ˣ`,
`C_p(n₁, n₂) = p · 1_{n₁ = n₂} - κ_p`. -/
theorem kl3Corr_eq (p : ℕ) [Fact p.Prime] (n₁ n₂ : (ZMod p)ˣ) :
    kl3Corr p n₁ n₂ = (if n₁ = n₂ then (p : ℂ) else 0) - (kappa p : ℂ) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- First compute the complete sum over all `t : ZMod p`
  have hfull :
      ∑ t : ZMod p, kl3 p (t * n₁.val) * starRingEnd ℂ (kl3 p (t * n₂.val)) =
        (if n₁ = n₂ then (p : ℂ) else 0) - 1 - (p : ℂ)⁻¹ := by
    -- Expand `kl3` and exchange sums
    have hexpand : ∀ t : ZMod p,
        kl3 p (t * n₁.val) * starRingEnd ℂ (kl3 p (t * n₂.val)) =
          ((p : ℂ) ^ 2)⁻¹ *
            ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ, ∑ x₂ : (ZMod p)ˣ, ∑ y₂ : (ZMod p)ˣ,
              addChar p (x₁.val + y₁.val - x₂.val - y₂.val) *
              addChar p ((n₁.val * (x₁⁻¹).val * (y₁⁻¹).val -
                          n₂.val * (x₂⁻¹).val * (y₂⁻¹).val) * t) := by
      intro t
      unfold kl3
      rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
      simp_rw [map_sum, ← addChar_neg]
      have hprod :
          (∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
              addChar p (x₁.val + y₁.val + t * n₁.val * (x₁⁻¹).val * (y₁⁻¹).val)) *
          (∑ x₂ : (ZMod p)ˣ, ∑ y₂ : (ZMod p)ˣ,
              addChar p (-(x₂.val + y₂.val + t * n₂.val * (x₂⁻¹).val * (y₂⁻¹).val))) =
          ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ, ∑ x₂ : (ZMod p)ˣ, ∑ y₂ : (ZMod p)ˣ,
            addChar p (x₁.val + y₁.val - x₂.val - y₂.val) *
            addChar p ((n₁.val * (x₁⁻¹).val * (y₁⁻¹).val -
                        n₂.val * (x₂⁻¹).val * (y₂⁻¹).val) * t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x₂ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y₂ _ => ?_)
        rw [← addChar_add, ← addChar_add]
        congr 1
        ring
      calc
        1 / (p : ℂ) * (∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
            addChar p (x₁.val + y₁.val + t * n₁.val * (x₁⁻¹).val * (y₁⁻¹).val)) *
          (1 / (p : ℂ) * ∑ x₂ : (ZMod p)ˣ, ∑ y₂ : (ZMod p)ˣ,
            addChar p (-(x₂.val + y₂.val + t * n₂.val * (x₂⁻¹).val * (y₂⁻¹).val)))
            = ((p : ℂ) ^ 2)⁻¹ *
              ((∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
                  addChar p (x₁.val + y₁.val + t * n₁.val * (x₁⁻¹).val * (y₁⁻¹).val)) *
               (∑ x₂ : (ZMod p)ˣ, ∑ y₂ : (ZMod p)ˣ,
                  addChar p (-(x₂.val + y₂.val + t * n₂.val * (x₂⁻¹).val * (y₂⁻¹).val)))) := by
              ring
        _ = _ := by rw [hprod]
    simp_rw [hexpand, ← Finset.mul_sum]
    -- Swap `∑ t` inside the 4 unit sums
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (t : ZMod p) (y₁ : (ZMod p)ˣ) => _)]
    simp_rw [← Finset.mul_sum, sum_addChar]
    -- Collapse `y₂` using the condition `n₁ x₁⁻¹ y₁⁻¹ = n₂ x₂⁻¹ y₂⁻¹`, i.e., `y₂ = c * x₁ * x₂⁻¹ * y₁`
    set c : (ZMod p)ˣ := n₂ * n₁⁻¹
    have hcollapse : ∀ x₁ y₁ x₂ : (ZMod p)ˣ,
        ∑ y₂ : (ZMod p)ˣ,
          addChar p (x₁.val + y₁.val - x₂.val - y₂.val) *
            (if n₁.val * (x₁⁻¹).val * (y₁⁻¹).val - n₂.val * (x₂⁻¹).val * (y₂⁻¹).val = 0
             then (p : ℂ) else 0) =
        (p : ℂ) * addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val) := by
      intro x₁ y₁ x₂
      have hiff : ∀ y₂ : (ZMod p)ˣ,
          (n₁.val * (x₁⁻¹).val * (y₁⁻¹).val - n₂.val * (x₂⁻¹).val * (y₂⁻¹).val = 0) ↔
            y₂ = c * x₁ * x₂⁻¹ * y₁ := by
        intro y₂
        rw [sub_eq_zero]
        constructor
        · intro h
          have hu : n₁ * x₁⁻¹ * y₁⁻¹ = n₂ * x₂⁻¹ * y₂⁻¹ := by
            apply Units.ext
            rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul]
            exact h
          have hu' : y₂ = n₂ * x₂⁻¹ * (n₁ * x₁⁻¹ * y₁⁻¹)⁻¹ := by
            calc
              y₂ = (y₂⁻¹)⁻¹ := (inv_inv y₂).symm
              _ = ((n₂ * x₂⁻¹)⁻¹ * (n₁ * x₁⁻¹ * y₁⁻¹))⁻¹ := by
                congr 1
                rw [hu, inv_mul_cancel_left]
              _ = (n₁ * x₁⁻¹ * y₁⁻¹)⁻¹ * (n₂ * x₂⁻¹) := by rw [mul_inv_rev, inv_inv]
              _ = n₂ * x₂⁻¹ * (n₁ * x₁⁻¹ * y₁⁻¹)⁻¹ := by rw [mul_comm]
          rw [hu']
          simp only [c, mul_inv_rev, inv_inv]
          ac_rfl
        · intro h
          subst h
          have hu : n₁ * x₁⁻¹ * y₁⁻¹ = n₂ * x₂⁻¹ * (c * x₁ * x₂⁻¹ * y₁)⁻¹ := by
            simp only [c, mul_inv_rev, inv_inv]
            calc
              n₁ * x₁⁻¹ * y₁⁻¹
                  = (n₂ * n₂⁻¹) * (x₂⁻¹ * x₂) * (n₁ * x₁⁻¹ * y₁⁻¹) := by
                    rw [mul_inv_cancel, inv_mul_cancel, one_mul, one_mul]
              _ = n₂ * x₂⁻¹ * (y₁⁻¹ * (x₂ * (x₁⁻¹ * (n₁ * n₂⁻¹)))) := by ac_rfl
          have hval := congr_arg Units.val hu
          rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul] at hval
          exact hval
      simp_rw [hiff]
      rw [Finset.sum_eq_single (c * x₁ * x₂⁻¹ * y₁)]
      · simp only [↓reduceIte]
        rw [mul_comm]
      · intro b _ hb
        simp only [hb, ↓reduceIte, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hcollapse, ← Finset.mul_sum]
    -- Factor out `(p : ℂ)` and cancel against `((p : ℂ)^2)⁻¹`
    have hpref : ((p : ℂ) ^ 2)⁻¹ * ((p : ℂ) *
        ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ, ∑ x₂ : (ZMod p)ˣ,
          addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val)) =
      (p : ℂ)⁻¹ *
        ∑ x₂ : (ZMod p)ˣ, ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
          addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val) := by
      have hcomm :
          ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ, ∑ x₂ : (ZMod p)ˣ,
            addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val) =
          ∑ x₂ : (ZMod p)ˣ, ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
            addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val) := by
        calc
          ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ, ∑ x₂ : (ZMod p)ˣ,
              addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val)
              = ∑ x₁ : (ZMod p)ˣ, ∑ x₂ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
                  addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ x₂ : (ZMod p)ˣ, ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
                addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val) :=
                Finset.sum_comm
      rw [hcomm, sq, mul_inv, mul_assoc, inv_mul_cancel_left₀ hp]
    rw [hpref]
    -- Substitute `x₁ = u * x₂` for fixed `x₂`
    have hsub_u :
        ∑ x₂ : (ZMod p)ˣ, ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
          addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val) =
        ∑ u : (ZMod p)ˣ,
          (∑ x₂ : (ZMod p)ˣ, addChar p ((u.val - 1) * x₂.val)) *
          (∑ y₁ : (ZMod p)ˣ, addChar p ((1 - (c * u).val) * y₁.val)) := by
      have hinner : ∀ x₂ : (ZMod p)ˣ,
          ∑ x₁ : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
            addChar p (x₁.val + y₁.val - x₂.val - (c * x₁ * x₂⁻¹ * y₁).val) =
          ∑ u : (ZMod p)ˣ, ∑ y₁ : (ZMod p)ˣ,
            addChar p ((u.val - 1) * x₂.val) * addChar p ((1 - (c * u).val) * y₁.val) := by
        intro x₂
        rw [← Equiv.sum_comp (Equiv.mulRight x₂)]
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun y₁ _ => ?_))
        rw [← addChar_add]
        congr 1
        simp only [Equiv.coe_mulRight]
        have hcancel : c * (u * x₂) * x₂⁻¹ * y₁ = c * u * y₁ := by group
        rw [hcancel]
        simp only [Units.val_mul]
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_mul_sum]
    rw [hsub_u]
    simp_rw [sum_addChar_units_prime]
    -- Evaluate `∑ u, ((if u - 1 = 0 then p else 0) - 1) * ((if 1 - c*u = 0 then p else 0) - 1)`
    have hcond1 : ∀ u : (ZMod p)ˣ, (u.val - 1 = 0) ↔ u = 1 := by
      intro u
      rw [sub_eq_zero]
      exact ⟨fun h => Units.ext h, fun h => by rw [h, Units.val_one]⟩
    have hcond2 : ∀ u : (ZMod p)ˣ, (1 - (c * u).val = 0) ↔ u = c⁻¹ := by
      intro u
      rw [sub_eq_zero, eq_comm]
      constructor
      · intro h
        have hcu : c * u = 1 := Units.ext h
        calc u = c⁻¹ * (c * u) := (inv_mul_cancel_left c u).symm
          _ = c⁻¹ := by rw [hcu, mul_one]
      · intro h
        rw [h, mul_inv_cancel, Units.val_one]
    simp_rw [hcond1, hcond2]
    have hexp_u :
        ∑ u : (ZMod p)ˣ,
          ((if u = 1 then (p : ℂ) else 0) - 1) * ((if u = c⁻¹ then (p : ℂ) else 0) - 1) =
        (if (1 : (ZMod p)ˣ) = c⁻¹ then (p : ℂ) ^ 2 else 0) -
          (p : ℂ) - (p : ℂ) + ((p : ℂ) - 1) := by
      have hterm_u : ∀ u : (ZMod p)ˣ,
          ((if u = 1 then (p : ℂ) else 0) - 1) * ((if u = c⁻¹ then (p : ℂ) else 0) - 1) =
          (if u = 1 ∧ u = c⁻¹ then (p : ℂ) ^ 2 else 0) -
            (if u = 1 then (p : ℂ) else 0) -
            (if u = c⁻¹ then (p : ℂ) else 0) + 1 := by
        intro u
        by_cases h1 : u = 1
        · subst h1
          by_cases h2 : (1 : (ZMod p)ˣ) = c⁻¹ <;> simp [h2] <;> ring
        · by_cases h2 : u = c⁻¹
          · subst h2
            simp [h1]
            ring
          · simp [h1, h2]
      simp_rw [hterm_u, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ u : (ZMod p)ˣ, (if u = 1 then (p : ℂ) else 0) = (p : ℂ) := by
        simp
      have h2 : ∑ u : (ZMod p)ˣ, (if u = c⁻¹ then (p : ℂ) else 0) = (p : ℂ) := by
        simp
      have h3 : ∑ u : (ZMod p)ˣ, (if u = 1 ∧ u = c⁻¹ then (p : ℂ) ^ 2 else 0) =
          if (1 : (ZMod p)ˣ) = c⁻¹ then (p : ℂ) ^ 2 else 0 := by
        rw [Finset.sum_eq_single (1 : (ZMod p)ˣ)]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have h4 : ∑ _u : (ZMod p)ˣ, (1 : ℂ) = (p : ℂ) - 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
          rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
        rw [hcard, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
      rw [h1, h2, h3, h4]
    rw [hexp_u]
    have hc_eq : ((1 : (ZMod p)ˣ) = c⁻¹) ↔ n₁ = n₂ := by
      simp only [c, mul_inv_rev, inv_inv]
      constructor
      · intro h
        have h1 : n₂ = n₁ := by
          calc n₂ = n₂ * 1 := (mul_one n₂).symm
            _ = n₂ * (n₁ * n₂⁻¹) := by rw [← h]
            _ = (n₂ * n₂⁻¹) * n₁ := by ac_rfl
            _ = n₁ := by rw [mul_inv_cancel, one_mul]
        exact h1.symm
      · intro h
        subst h
        simp
    simp only [hc_eq]
    split_ifs <;> field_simp [hp] <;> ring
  -- Now relate `kl3Corr` (sum over units) to the complete sum over `ZMod p` by subtracting `t = 0`
  have hbij : kl3Corr p n₁ n₂ =
      ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        kl3 p (t * n₁.val) * starRingEnd ℂ (kl3 p (t * n₂.val)) := by
    unfold kl3Corr
    refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro b hb
      exact ⟨Units.mk0 b (Finset.mem_erase.mp hb).1, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  have hsplit : ∑ t : ZMod p, kl3 p (t * n₁.val) * starRingEnd ℂ (kl3 p (t * n₂.val)) =
      kl3 p (0 * n₁.val) * starRingEnd ℂ (kl3 p (0 * n₂.val)) + kl3Corr p n₁ n₂ := by
    rw [hbij]
    exact (Finset.add_sum_erase Finset.univ
      (fun t => kl3 p (t * n₁.val) * starRingEnd ℂ (kl3 p (t * n₂.val)))
      (Finset.mem_univ (0 : ZMod p))).symm
  have hzero : kl3 p (0 * n₁.val) * starRingEnd ℂ (kl3 p (0 * n₂.val)) = ((p : ℂ) ^ 2)⁻¹ := by
    rw [zero_mul, zero_mul, kl3_zero_prime, map_inv₀, Complex.conj_natCast]
    ring
  rw [hzero] at hsplit
  have hkappa : (kappa p : ℂ) = 1 + (p : ℂ)⁻¹ + ((p : ℂ) ^ 2)⁻¹ := by
    unfold kappa
    push_cast
    ring
  rw [hkappa]
  linear_combination hfull - hsplit

/-! ## Section 4: Bilinear Form & Single Cauchy–Schwarz Completion Barrier -/

/-- Bilinear `Kl_3` form `B(α, β; a, r, s) = ∑_{m ∈ M_set} ∑_{n ∈ N_set} α(m) β(n) Kl_3(a m n; r s)`. -/
noncomputable def bilinearKl3 (r s : ℕ) [NeZero r] [NeZero s] (M_set N_set : Finset (ZMod (r * s))ˣ)
    (α β : (ZMod (r * s))ˣ → ℂ) (a : (ZMod (r * s))ˣ) : ℂ :=
  ∑ m ∈ M_set, ∑ n ∈ N_set, α m * β n * kl3 (r * s) (a.val * m.val * n.val)

/-- Helper: Cauchy–Schwarz for complex finset sums `‖∑ f i * g i‖² ≤ (∑ ‖f i‖²) (∑ ‖g i‖²)`. -/
lemma norm_sum_mul_sq_le {ι : Type*} (S : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ S, f i * g i‖ ^ 2 ≤ (∑ i ∈ S, ‖f i‖ ^ 2) * (∑ i ∈ S, ‖g i‖ ^ 2) := by
  have htri : ‖∑ i ∈ S, f i * g i‖ ≤ ∑ i ∈ S, ‖f i‖ * ‖g i‖ := by
    calc ‖∑ i ∈ S, f i * g i‖ ≤ ∑ i ∈ S, ‖f i * g i‖ := norm_sum_le _ _
      _ = ∑ i ∈ S, ‖f i‖ * ‖g i‖ := Finset.sum_congr rfl (fun i _ => norm_mul _ _)
  calc ‖∑ i ∈ S, f i * g i‖ ^ 2
      ≤ (∑ i ∈ S, ‖f i‖ * ‖g i‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ i ∈ S, ‖f i‖ ^ 2) * (∑ i ∈ S, ‖g i‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖f i‖) (fun i => ‖g i‖)

/-- Helper: `‖∑ i ∈ S, f i‖² ≤ S.card * ∑ i ∈ S, ‖f i‖²`. -/
lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
  have h := norm_sum_mul_sq_le S (fun _ => (1 : ℂ)) f
  simpa using h

/-- Helper: `‖z‖²` as the real part of `z * conj z`. -/
lemma norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Helper: `∑_{n₁, n₂ ∈ S} β(n₁) conj(β(n₂))` has real part `‖∑_{n ∈ S} β(n)‖²`. -/
lemma re_sum_mul_conj {ι : Type*} (S : Finset ι) (β : ι → ℂ) :
    (∑ n₁ ∈ S, ∑ n₂ ∈ S, β n₁ * starRingEnd ℂ (β n₂)).re = ‖∑ n ∈ S, β n‖ ^ 2 := by
  rw [norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul_sum]

/-- Helper: CRT splitting of the complete `m`-correlation, eliminating all `a`-dependence. -/
lemma kl3_complete_corr_split
    (r s : ℕ) [NeZero r] [NeZero s] (hcop : Nat.Coprime r s)
    (a n₁ n₂ : (ZMod (r * s))ˣ) :
    ∑ m : (ZMod (r * s))ˣ,
      kl3 (r * s) (a.val * m.val * n₁.val) *
      starRingEnd ℂ (kl3 (r * s) (a.val * m.val * n₂.val)) =
    kl3Corr r (unitsCrtEquiv r s hcop n₁).1 (unitsCrtEquiv r s hcop n₂).1 *
    kl3Corr s (unitsCrtEquiv r s hcop n₁).2 (unitsCrtEquiv r s hcop n₂).2 := by
  let e := unitsCrtEquiv r s hcop
  let sInv := (ZMod.unitOfCoprime s hcop.symm)⁻¹
  let rInv := (ZMod.unitOfCoprime r hcop)⁻¹
  let ar : (ZMod r)ˣ := (e a).1 * sInv ^ 3
  let as_ : (ZMod s)ˣ := (e a).2 * rInv ^ 3
  have hkl : ∀ m n : (ZMod (r * s))ˣ,
      kl3 (r * s) (a.val * m.val * n.val) =
        kl3 r ((ar * (e m).1).val * (e n).1.val) *
        kl3 s ((as_ * (e m).2).val * (e n).2.val) := by
    intro m n
    rw [kl3_crt r s hcop]
    congr 1
    · congr 1
      simp only [map_mul, ar, Units.val_mul, Units.val_pow_eq_pow_val,
        ← unitsCrtEquiv_fst_val r s hcop]
      ring
    · congr 1
      simp only [map_mul, as_, Units.val_mul, Units.val_pow_eq_pow_val,
        ← unitsCrtEquiv_snd_val r s hcop]
      ring
  simp_rw [hkl, map_mul]
  have hrearr : ∀ m : (ZMod (r * s))ˣ,
      kl3 r ((ar * (e m).1).val * (e n₁).1.val) * kl3 s ((as_ * (e m).2).val * (e n₁).2.val) *
        (starRingEnd ℂ (kl3 r ((ar * (e m).1).val * (e n₂).1.val)) *
         starRingEnd ℂ (kl3 s ((as_ * (e m).2).val * (e n₂).2.val))) =
      (kl3 r ((ar * (e m).1).val * (e n₁).1.val) *
        starRingEnd ℂ (kl3 r ((ar * (e m).1).val * (e n₂).1.val))) *
      (kl3 s ((as_ * (e m).2).val * (e n₁).2.val) *
        starRingEnd ℂ (kl3 s ((as_ * (e m).2).val * (e n₂).2.val))) := by
    intro m; ring
  simp_rw [hrearr]
  have hsum_e :
      ∑ m : (ZMod (r * s))ˣ,
        (kl3 r ((ar * (e m).1).val * (e n₁).1.val) *
          starRingEnd ℂ (kl3 r ((ar * (e m).1).val * (e n₂).1.val))) *
        (kl3 s ((as_ * (e m).2).val * (e n₁).2.val) *
          starRingEnd ℂ (kl3 s ((as_ * (e m).2).val * (e n₂).2.val))) =
      ∑ p : (ZMod r)ˣ × (ZMod s)ˣ,
        (kl3 r ((ar * p.1).val * (e n₁).1.val) *
          starRingEnd ℂ (kl3 r ((ar * p.1).val * (e n₂).1.val))) *
        (kl3 s ((as_ * p.2).val * (e n₁).2.val) *
          starRingEnd ℂ (kl3 s ((as_ * p.2).val * (e n₂).2.val))) :=
    Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
  rw [hsum_e, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have h1 :
      ∑ u : (ZMod r)ˣ,
        kl3 r ((ar * u).val * (e n₁).1.val) * starRingEnd ℂ (kl3 r ((ar * u).val * (e n₂).1.val)) =
      kl3Corr r (e n₁).1 (e n₂).1 :=
    Fintype.sum_equiv (Equiv.mulLeft ar) _ _ (fun _ => rfl)
  have h2 :
      ∑ v : (ZMod s)ˣ,
        kl3 s ((as_ * v).val * (e n₁).2.val) * starRingEnd ℂ (kl3 s ((as_ * v).val * (e n₂).2.val)) =
      kl3Corr s (e n₁).2 (e n₂).2 :=
    Fintype.sum_equiv (Equiv.mulLeft as_) _ _ (fun _ => rfl)
  rw [h1, h2]

/-- **Part 3 (Bilinear `Kl_3` Cauchy–Schwarz + CRT Completion Barrier)**:
For distinct primes `r ≠ s`, arbitrary finite subsets `M_set, N_set ⊆ (ZMod (r * s))ˣ`,
arbitrary complex weights `α, β`, and any unit `a ∈ (ZMod (r * s))ˣ`,
`‖B(α, β; a, r, s)‖² ≤ ‖α‖₂² · ‖β‖₂² · (r * s + κ_r κ_s |N_set|)`. -/
theorem bilinearKl3_completion_barrier
    (r s : ℕ) [Fact r.Prime] [Fact s.Prime] (hrs : r ≠ s)
    (M_set N_set : Finset (ZMod (r * s))ˣ)
    (α β : (ZMod (r * s))ˣ → ℂ) (a : (ZMod (r * s))ˣ) :
    ‖bilinearKl3 r s M_set N_set α β a‖ ^ 2 ≤
      (∑ m ∈ M_set, ‖α m‖ ^ 2) * (∑ n ∈ N_set, ‖β n‖ ^ 2) *
        ((r * s : ℝ) + kappa r * kappa s * (N_set.card : ℝ)) := by
  have hcop : Nat.Coprime r s :=
    (Nat.coprime_primes (Fact.out : r.Prime) (Fact.out : s.Prime)).mpr hrs
  let e := unitsCrtEquiv r s hcop
  -- Step 1: Cauchy–Schwarz in `m ∈ M_set`
  have hcs :
      ‖bilinearKl3 r s M_set N_set α β a‖ ^ 2 ≤
        (∑ m ∈ M_set, ‖α m‖ ^ 2) *
          (∑ m ∈ M_set, ‖∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)‖ ^ 2) := by
    have hrew : bilinearKl3 r s M_set N_set α β a =
        ∑ m ∈ M_set, α m * (∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)) := by
      unfold bilinearKl3
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => by ring)
    rw [hrew]
    exact norm_sum_mul_sq_le M_set α
      (fun m => ∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val))
  -- Step 2: Complete the `m`-sum to all of `(ZMod (r * s))ˣ`
  have hcomp :
      ∑ m ∈ M_set, ‖∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)‖ ^ 2 ≤
      ∑ m : (ZMod (r * s))ˣ, ‖∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)‖ ^ 2 := by
    exact Finset.sum_le_univ_sum_of_nonneg (fun m => sq_nonneg _)
  -- Step 3: Expand the completed sum via CRT factorization + prime correlation identity
  have hcomplete_bound :
      ∑ m : (ZMod (r * s))ˣ, ‖∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)‖ ^ 2 ≤
        (∑ n ∈ N_set, ‖β n‖ ^ 2) * ((r * s : ℝ) + kappa r * kappa s * (N_set.card : ℝ)) := by
    have hre_eq :
        ∑ m : (ZMod (r * s))ˣ, ‖∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)‖ ^ 2 =
        (∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
          β n₁ * starRingEnd ℂ (β n₂) *
            (kl3Corr r (e n₁).1 (e n₂).1 * kl3Corr s (e n₁).2 (e n₂).2)).re := by
      simp_rw [norm_sq_eq_re_mul_conj]
      rw [← Complex.re_sum]
      congr 1
      have hexp_m : ∀ m : (ZMod (r * s))ˣ,
          (∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)) *
          starRingEnd ℂ (∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)) =
          ∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
            β n₁ * starRingEnd ℂ (β n₂) *
              (kl3 (r * s) (a.val * m.val * n₁.val) *
               starRingEnd ℂ (kl3 (r * s) (a.val * m.val * n₂.val))) := by
        intro m
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun n₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n₂ _ => ?_)
        rw [map_mul]
        ring
      simp_rw [hexp_m]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n₂ _ => ?_)
      rw [← Finset.mul_sum, kl3_complete_corr_split r s hcop a n₁ n₂]
    rw [hre_eq]
    -- Substitute `kl3Corr_eq` for `r` and `s`
    simp_rw [kl3Corr_eq]
    have hsplit_term : ∀ n₁ n₂ : (ZMod (r * s))ˣ,
        β n₁ * starRingEnd ℂ (β n₂) *
          (((if (e n₁).1 = (e n₂).1 then (r : ℂ) else 0) - (kappa r : ℂ)) *
           ((if (e n₁).2 = (e n₂).2 then (s : ℂ) else 0) - (kappa s : ℂ))) =
        ((r * s : ℝ) : ℂ) * (if n₁ = n₂ then β n₁ * starRingEnd ℂ (β n₂) else 0) +
        ((kappa r * kappa s : ℝ) : ℂ) * (β n₁ * starRingEnd ℂ (β n₂)) -
        ((r * kappa s : ℝ) : ℂ) *
          (if (e n₁).1 = (e n₂).1 then β n₁ * starRingEnd ℂ (β n₂) else 0) -
        ((s * kappa r : ℝ) : ℂ) *
          (if (e n₁).2 = (e n₂).2 then β n₁ * starRingEnd ℂ (β n₂) else 0) := by
      intro n₁ n₂
      have heq_iff : ((e n₁).1 = (e n₂).1 ∧ (e n₁).2 = (e n₂).2) ↔ n₁ = n₂ := by
        rw [← Prod.ext_iff, e.injective.eq_iff]
      by_cases h1 : (e n₁).1 = (e n₂).1 <;> by_cases h2 : (e n₁).2 = (e n₂).2
      · have h12 : n₁ = n₂ := heq_iff.mp ⟨h1, h2⟩
        subst h12; simp; ring
      · have h12 : n₁ ≠ n₂ := fun h => h2 (heq_iff.mpr h).2
        simp [h1, h2, h12]; ring
      · have h12 : n₁ ≠ n₂ := fun h => h1 (heq_iff.mpr h).1
        simp [h1, h2, h12]; ring
      · have h12 : n₁ ≠ n₂ := fun h => h1 (heq_iff.mpr h).1
        simp [h1, h2, h12]; ring
    simp_rw [hsplit_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    -- Term 1: diagonal `r * s * ∑ ‖β n‖²`
    have ht1 :
        (∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
          if n₁ = n₂ then β n₁ * starRingEnd ℂ (β n₂) else 0).re =
        ∑ n ∈ N_set, ‖β n‖ ^ 2 := by
      have hdiag : ∀ n₁ ∈ N_set,
          (∑ n₂ ∈ N_set, if n₁ = n₂ then β n₁ * starRingEnd ℂ (β n₂) else 0) =
          β n₁ * starRingEnd ℂ (β n₁) := by
        intro n₁ hn₁
        rw [Finset.sum_eq_single n₁]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd hn₁ h
      rw [Finset.sum_congr rfl hdiag, Complex.re_sum]
      exact Finset.sum_congr rfl (fun n _ => (norm_sq_eq_re_mul_conj _).symm)
    -- Term 2: `‖∑ β n‖²`
    have ht2 :
        (∑ n₁ ∈ N_set, β n₁ * ∑ n₂ ∈ N_set, starRingEnd ℂ (β n₂)).re =
        ‖∑ n ∈ N_set, β n‖ ^ 2 := by
      rw [← Finset.sum_mul, ← map_sum, norm_sq_eq_re_mul_conj]
    -- Term 3: non-negative fiber variance mod `r`
    have ht3 :
        0 ≤ (∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
          if (e n₁).1 = (e n₂).1 then β n₁ * starRingEnd ℂ (β n₂) else 0).re := by
      have hfib :
          ∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
            (if (e n₁).1 = (e n₂).1 then β n₁ * starRingEnd ℂ (β n₂) else 0) =
          ∑ b : (ZMod r)ˣ,
            ∑ n₁ ∈ N_set.filter (fun n => (e n).1 = b),
            ∑ n₂ ∈ N_set.filter (fun n => (e n).1 = b),
              β n₁ * starRingEnd ℂ (β n₂) := by
        have hstep : ∀ b : (ZMod r)ˣ,
            ∑ n₁ ∈ N_set.filter (fun n => (e n).1 = b),
            ∑ n₂ ∈ N_set.filter (fun n => (e n).1 = b),
              β n₁ * starRingEnd ℂ (β n₂) =
            ∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
              if (e n₁).1 = b ∧ (e n₂).1 = b then β n₁ * starRingEnd ℂ (β n₂) else 0 := by
          intro b
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun n₁ _ => ?_)
          rw [Finset.sum_filter]
          by_cases h1 : (e n₁).1 = b
          · simp [h1]
          · simp [h1]
        simp_rw [hstep]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n₁ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n₂ _ => ?_)
        rw [Finset.sum_eq_single (e n₁).1]
        · simp [eq_comm]
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hfib, Complex.re_sum]
      refine Finset.sum_nonneg (fun b _ => ?_)
      rw [re_sum_mul_conj]
      exact sq_nonneg _
    -- Term 4: non-negative fiber variance mod `s`
    have ht4 :
        0 ≤ (∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
          if (e n₁).2 = (e n₂).2 then β n₁ * starRingEnd ℂ (β n₂) else 0).re := by
      have hfib :
          ∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
            (if (e n₁).2 = (e n₂).2 then β n₁ * starRingEnd ℂ (β n₂) else 0) =
          ∑ c : (ZMod s)ˣ,
            ∑ n₁ ∈ N_set.filter (fun n => (e n).2 = c),
            ∑ n₂ ∈ N_set.filter (fun n => (e n).2 = c),
              β n₁ * starRingEnd ℂ (β n₂) := by
        have hstep : ∀ c : (ZMod s)ˣ,
            ∑ n₁ ∈ N_set.filter (fun n => (e n).2 = c),
            ∑ n₂ ∈ N_set.filter (fun n => (e n).2 = c),
              β n₁ * starRingEnd ℂ (β n₂) =
            ∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
              if (e n₁).2 = c ∧ (e n₂).2 = c then β n₁ * starRingEnd ℂ (β n₂) else 0 := by
          intro c
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun n₁ _ => ?_)
          rw [Finset.sum_filter]
          by_cases h1 : (e n₁).2 = c
          · simp [h1]
          · simp [h1]
        simp_rw [hstep]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n₁ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n₂ _ => ?_)
        rw [Finset.sum_eq_single (e n₁).2]
        · simp [eq_comm]
        · intro c _ hc
          simp [Ne.symm hc]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hfib, Complex.re_sum]
      refine Finset.sum_nonneg (fun c _ => ?_)
      rw [re_sum_mul_conj]
      exact sq_nonneg _
    rw [ht1, ht2]
    have hkr : 0 ≤ kappa r := le_of_lt (kappa_pos r)
    have hks : 0 ≤ kappa s := le_of_lt (kappa_pos s)
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hcs_beta : ‖∑ n ∈ N_set, β n‖ ^ 2 ≤ (N_set.card : ℝ) * ∑ n ∈ N_set, ‖β n‖ ^ 2 :=
      norm_sum_sq_le_card_mul_sum_norm_sq N_set β
    have hterm3_nonneg : 0 ≤ (r : ℝ) * kappa s *
        (∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
          if (e n₁).1 = (e n₂).1 then β n₁ * starRingEnd ℂ (β n₂) else 0).re := by
      positivity
    have hterm4_nonneg : 0 ≤ (s : ℝ) * kappa r *
        (∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
          if (e n₁).2 = (e n₂).2 then β n₁ * starRingEnd ℂ (β n₂) else 0).re := by
      positivity
    have hterm2_le : kappa r * kappa s * ‖∑ n ∈ N_set, β n‖ ^ 2 ≤
        kappa r * kappa s * ((N_set.card : ℝ) * ∑ n ∈ N_set, ‖β n‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_left hcs_beta (mul_nonneg hkr hks)
    linarith
  -- Combine Steps 1, 2, 4
  have halpha_nonneg : 0 ≤ ∑ m ∈ M_set, ‖α m‖ ^ 2 :=
    Finset.sum_nonneg (fun m _ => sq_nonneg _)
  calc
    ‖bilinearKl3 r s M_set N_set α β a‖ ^ 2
        ≤ (∑ m ∈ M_set, ‖α m‖ ^ 2) *
            (∑ m ∈ M_set, ‖∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)‖ ^ 2) := hcs
    _ ≤ (∑ m ∈ M_set, ‖α m‖ ^ 2) *
          (∑ m : (ZMod (r * s))ˣ, ‖∑ n ∈ N_set, β n * kl3 (r * s) (a.val * m.val * n.val)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcomp halpha_nonneg
    _ ≤ (∑ m ∈ M_set, ‖α m‖ ^ 2) *
          ((∑ n ∈ N_set, ‖β n‖ ^ 2) * ((r * s : ℝ) + kappa r * kappa s * (N_set.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hcomplete_bound halpha_nonneg
    _ = (∑ m ∈ M_set, ‖α m‖ ^ 2) * (∑ n ∈ N_set, ‖β n‖ ^ 2) *
          ((r * s : ℝ) + kappa r * kappa s * (N_set.card : ℝ)) := by ring

/-- **Balanced-Scale Completion Barrier Corollary**:
For 1-bounded weights (`‖α m‖ ≤ 1`, `‖β n‖ ≤ 1`) at the balanced scale `M * N = q = r * s`
(non-vacuously satisfiable iff `r, s ≥ 3`, e.g. `|M_set| = r`, `|N_set| = s`), this simplified
single Cauchy–Schwarz completion bound (after dropping negative fiber terms) yields leading
ratio `q / (M * N) = 1`, giving zero saving over the trivial bound `M * N`. -/
theorem balanced_scale_completion_barrier
    (r s : ℕ) [Fact r.Prime] [Fact s.Prime] (hrs : r ≠ s)
    (M_set N_set : Finset (ZMod (r * s))ˣ)
    (hbal : M_set.card * N_set.card = r * s)
    (α β : (ZMod (r * s))ˣ → ℂ)
    (hα : ∀ m ∈ M_set, ‖α m‖ ≤ 1)
    (hβ : ∀ n ∈ N_set, ‖β n‖ ≤ 1)
    (a : (ZMod (r * s))ˣ) :
    ((r * s : ℝ) / ((M_set.card : ℝ) * (N_set.card : ℝ)) = 1) ∧
    ‖bilinearKl3 r s M_set N_set α β a‖ ^ 2 ≤
      ((M_set.card : ℝ) * (N_set.card : ℝ)) ^ 2 *
        (1 + kappa r * kappa s / (M_set.card : ℝ)) := by
  have hr_pos : 0 < r := (Fact.out : r.Prime).pos
  have hs_pos : 0 < s := (Fact.out : s.Prime).pos
  have hMN_pos : 0 < M_set.card * N_set.card := by
    rw [hbal]; exact Nat.mul_pos hr_pos hs_pos
  have hM_pos : (0 : ℝ) < (M_set.card : ℝ) := by
    exact_mod_cast (Nat.pos_of_mul_pos_right hMN_pos)
  have hN_pos : (0 : ℝ) < (N_set.card : ℝ) := by
    exact_mod_cast (Nat.pos_of_mul_pos_left hMN_pos)
  have hbalR : (M_set.card : ℝ) * (N_set.card : ℝ) = (r * s : ℝ) := by
    exact_mod_cast hbal
  refine ⟨?_, ?_⟩
  · rw [← hbalR, div_self (mul_ne_zero (ne_of_gt hM_pos) (ne_of_gt hN_pos))]
  · have hα_sum : ∑ m ∈ M_set, ‖α m‖ ^ 2 ≤ (M_set.card : ℝ) := by
      calc ∑ m ∈ M_set, ‖α m‖ ^ 2
          ≤ ∑ _m ∈ M_set, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            have h1 := hα m hm
            nlinarith [norm_nonneg (α m)]
        _ = (M_set.card : ℝ) := by simp
    have hβ_sum : ∑ n ∈ N_set, ‖β n‖ ^ 2 ≤ (N_set.card : ℝ) := by
      calc ∑ n ∈ N_set, ‖β n‖ ^ 2
          ≤ ∑ _n ∈ N_set, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have h1 := hβ n hn
            nlinarith [norm_nonneg (β n)]
        _ = (N_set.card : ℝ) := by simp
    have hmain := bilinearKl3_completion_barrier r s hrs M_set N_set α β a
    have hfactor_nonneg : 0 ≤ (r * s : ℝ) + kappa r * kappa s * (N_set.card : ℝ) := by
      have hkr := le_of_lt (kappa_pos r)
      have hks := le_of_lt (kappa_pos s)
      positivity
    have hα_nonneg : 0 ≤ ∑ m ∈ M_set, ‖α m‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hβ_nonneg : 0 ≤ ∑ n ∈ N_set, ‖β n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hprod_le : (∑ m ∈ M_set, ‖α m‖ ^ 2) * (∑ n ∈ N_set, ‖β n‖ ^ 2) ≤
        (M_set.card : ℝ) * (N_set.card : ℝ) :=
      mul_le_mul hα_sum hβ_sum hβ_nonneg (le_of_lt hM_pos)
    calc
      ‖bilinearKl3 r s M_set N_set α β a‖ ^ 2
          ≤ (∑ m ∈ M_set, ‖α m‖ ^ 2) * (∑ n ∈ N_set, ‖β n‖ ^ 2) *
              ((r * s : ℝ) + kappa r * kappa s * (N_set.card : ℝ)) := hmain
      _ ≤ (M_set.card : ℝ) * (N_set.card : ℝ) *
            ((r * s : ℝ) + kappa r * kappa s * (N_set.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod_le hfactor_nonneg
      _ = ((M_set.card : ℝ) * (N_set.card : ℝ)) ^ 2 *
            (1 + kappa r * kappa s / (M_set.card : ℝ)) := by
          rw [← hbalR]
          field_simp [ne_of_gt hM_pos]

#print axioms kl3_crt
#print axioms kl3Corr_eq
#print axioms bilinearKl3_completion_barrier
#print axioms balanced_scale_completion_barrier

end TwinPrimes.DispersionBounds.Kl3CrtCompletionBarrier
