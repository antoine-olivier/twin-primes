import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Asymptotic `liminf` / `Tendsto` Bridge for Section 16 Steps 4–5

Formalization of the asymptotic positivity bridge from Jihao Liu (`liuxiv:2612.0029v6`,
Section 16, Steps 4–5, pp. 206–207):
1. `eventually_sub_pos_of_lower_gt_tendsto`: if `∀ ε > 0, ∀ᶠ x in atTop, L - ε < f x`,
   `Tendsto g atTop (nhds U)`, and `U < L`, then `∀ᶠ x in atTop, 0 < f x - g x`.
2. `eventually_gt_of_EReal_liminf_ge`: `(L : EReal) ≤ Filter.liminf (fun x => (f x : EReal)) atTop`
   implies `∀ ε > 0, ∀ᶠ x in atTop, L - ε < f x`.
3. `exists_large_pos_of_liminf_gt_tendsto`: deduces arbitrarily large `x ≥ N` with
   `0 < f x - g x`.

Scope: pure `Filter.liminf` / `Filter.Tendsto` real-analysis bridge; sieve main terms
and remainder bounds are external.

@domain H1Record156
@role sieve-asymptotic-bridge
@status proved
@requires none
@provides eventually_sub_pos_of_lower_gt_tendsto, eventually_gt_of_EReal_liminf_ge, exists_large_pos_of_liminf_gt_tendsto
@combines-with H1Record156
-/

namespace TwinPrimes.H1Record156
set_option autoImplicit false

/-- If `f` eventually exceeds `L - ε` for every `ε > 0`, `g x → U` as `x → ∞`, and `U < L`,
then eventually `0 < f x - g x`. -/
theorem eventually_sub_pos_of_lower_gt_tendsto
    (f g : ℝ → ℝ) (L U : ℝ)
    (hf : ∀ ε > 0, ∀ᶠ x in Filter.atTop, L - ε < f x)
    (hg : Filter.Tendsto g Filter.atTop (nhds U))
    (hLU : U < L) :
    ∀ᶠ x in Filter.atTop, 0 < f x - g x := by
  obtain ⟨c, hUc, hcL⟩ := exists_between hLU
  have hfc := hf (L - c) (sub_pos.mpr hcL)
  rw [sub_sub_cancel] at hfc
  exact (hfc.and (hg.eventually (Iio_mem_nhds hUc))).mono fun _ h =>
    sub_pos.mpr (h.2.trans h.1)

/-- An `EReal` `liminf` lower bound `(L : EReal) ≤ liminf f atTop` yields
`∀ ε > 0, ∀ᶠ x in atTop, L - ε < f x`. -/
theorem eventually_gt_of_EReal_liminf_ge
    (f : ℝ → ℝ) (L : ℝ)
    (h : (L : EReal) ≤ Filter.liminf (fun x => (f x : EReal)) Filter.atTop) :
    ∀ ε > 0, ∀ᶠ x in Filter.atTop, L - ε < f x := by
  intro ε hε
  have hlt := (EReal.coe_lt_coe_iff.mpr (sub_lt_self L hε)).trans_le h
  exact (Filter.eventually_lt_of_lt_liminf hlt).mono fun _ hx => EReal.coe_lt_coe_iff.mp hx

/-- Combining `EReal` `liminf ≥ L` for `f`, `Tendsto g atTop (nhds U)`, and `U < L`
produces arbitrarily large `x ≥ N` with `0 < f x - g x`. -/
theorem exists_large_pos_of_liminf_gt_tendsto
    (f g : ℝ → ℝ) (L U : ℝ)
    (hf : (L : EReal) ≤ Filter.liminf (fun x => (f x : EReal)) Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop (nhds U))
    (hLU : U < L) (N : ℕ) :
    ∃ x : ℝ, (N : ℝ) ≤ x ∧ 0 < f x - g x := by
  exact ((Filter.eventually_ge_atTop (N : ℝ)).and
    (eventually_sub_pos_of_lower_gt_tendsto f g L U
      (eventually_gt_of_EReal_liminf_ge f L hf) hg hLU)).exists

#print axioms exists_large_pos_of_liminf_gt_tendsto

end TwinPrimes.H1Record156
