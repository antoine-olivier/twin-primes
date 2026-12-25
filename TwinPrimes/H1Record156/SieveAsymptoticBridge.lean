import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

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
  have hε : 0 < (L - U) / 2 := by linarith
  have hU : U < U + (L - U) / 2 := by linarith
  have hf_ev : ∀ᶠ x in Filter.atTop, L - (L - U) / 2 < f x := hf ((L - U) / 2) hε
  have hg_ev : ∀ᶠ x in Filter.atTop, g x < U + (L - U) / 2 :=
    hg.eventually (Iio_mem_nhds hU)
  filter_upwards [hf_ev, hg_ev] with x hfx hgx
  linarith

/-- An `EReal` `liminf` lower bound `(L : EReal) ≤ liminf f atTop` yields
`∀ ε > 0, ∀ᶠ x in atTop, L - ε < f x`. -/
theorem eventually_gt_of_EReal_liminf_ge
    (f : ℝ → ℝ) (L : ℝ)
    (h : (L : EReal) ≤ Filter.liminf (fun x => (f x : EReal)) Filter.atTop) :
    ∀ ε > 0, ∀ᶠ x in Filter.atTop, L - ε < f x := by
  intro ε hε
  have hL : L - ε < L := by linarith
  have hlt0 : ((L - ε : ℝ) : EReal) < (L : EReal) := EReal.coe_lt_coe_iff.mpr hL
  have hlt : ((L - ε : ℝ) : EReal) < Filter.liminf (fun x => (f x : EReal)) Filter.atTop :=
    lt_of_lt_of_le hlt0 h
  have hev : ∀ᶠ x in Filter.atTop, ((L - ε : ℝ) : EReal) < (f x : EReal) :=
    Filter.eventually_lt_of_lt_liminf hlt
  filter_upwards [hev] with x hx
  exact EReal.coe_lt_coe_iff.mp hx

/-- Combining `EReal` `liminf ≥ L` for `f`, `Tendsto g atTop (nhds U)`, and `U < L`
produces arbitrarily large `x ≥ N` with `0 < f x - g x`. -/
theorem exists_large_pos_of_liminf_gt_tendsto
    (f g : ℝ → ℝ) (L U : ℝ)
    (hf : (L : EReal) ≤ Filter.liminf (fun x => (f x : EReal)) Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop (nhds U))
    (hLU : U < L) (N : ℕ) :
    ∃ x : ℝ, (N : ℝ) ≤ x ∧ 0 < f x - g x := by
  have hpos : ∀ᶠ x in Filter.atTop, 0 < f x - g x :=
    eventually_sub_pos_of_lower_gt_tendsto f g L U
      (eventually_gt_of_EReal_liminf_ge f L hf) hg hLU
  have hlarge : ∀ᶠ x in Filter.atTop, (N : ℝ) ≤ x := Filter.eventually_ge_atTop (N : ℝ)
  exact (hlarge.and hpos).exists

#print axioms exists_large_pos_of_liminf_gt_tendsto

end TwinPrimes.H1Record156
