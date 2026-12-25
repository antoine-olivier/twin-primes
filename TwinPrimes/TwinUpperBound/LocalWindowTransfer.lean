import TwinPrimes.TwinUpperBound.DyadicWindowing

/-!
@domain: TwinUpperBound
@role: theorem
@status: conditional-on:WindowEstimate,Evaluations
@requires: TwinPrimes.TwinUpperBound.DyadicWindowing
@provides: T, Terms, ordinary, coefficient, WindowEstimate, Evaluations, round_j3, bound, coefficient_le, local_from_window, count_eventually, count_limsup_le, count_limsup_lt
@combines-with: DyadicWindowing, SingularSeriesEndpoints, EnhancedBetaBound, SignedWindowIdentity

Conservative combination for the actual twin-prime counts of DyadicWindowing.lean.
The analytic inequality and all evaluations are assumptions on ONE choice
of window constants. No assertion here verifies the sieve or quadrature. -/

open Filter
noncomputable section
namespace TwinPrimes.TwinUpperBound.LocalWindowTransfer
open DyadicWindowing

def T : ℝ := 100000000000000

/-- U is the full upper sieve term. P stops at .258 and is unweighted.
DP is the already halved extension to .259555. The G entries are raw
ordinary savings, whereas all J entries include their weights. -/
structure Terms where
  U : ℝ
  P : ℝ
  DP : ℝ
  C : ℝ
  e : ℝ
  G2 : ℝ
  G3 : ℝ
  G4 : ℝ
  G2' : ℝ
  G3' : ℝ
  G4' : ℝ
  J1 : ℝ
  J3 : ℝ
  J5ord : ℝ
  J5rec : ℝ

def ordinary (a : Terms) : ℝ :=
  a.G2 + a.G3 + a.G4 + (a.G2' + a.G3' + a.G4') / 2

def coefficient (a : Terms) : ℝ :=
  a.U - a.P / 2 - a.DP + a.C * a.e - ordinary a - a.J1 - a.J3 -
    (a.J5ord + a.J5rec)

/-- Analytic input only. The threshold may depend on the slack. -/
def WindowEstimate (S : ℝ) (a : Terms) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    localCount x ≤ (coefficient a + ε) * (mainTerm S x / 2)

/-- Separate numerical inputs. The six ordinary entries come from
reviews/kernel.md. Keep the old product price, with no sector or insert
term. The weighted J3 covers only the restricted interval below .19. -/
structure Evaluations (a : Terms) : Prop where
  upper : a.U ≤ 10 / 3 * (1 + 9267332999010 / T)
  prime : 96485891318413 / T ≤ a.P
  extension : 319608540172 / T ≤ a.DP
  price : a.C ≤ 325455144846000 / T
  mass_nonneg : 0 ≤ a.e
  mass : a.e ≤ 2746730186936 / T
  g2 : 1362556085928 / T ≤ a.G2
  g3 : 1507917792424 / T ≤ a.G3
  g4 : 211218165438 / T ≤ a.G4
  g2' : 141665456182 / T ≤ a.G2'
  g3' : 2983904035211 / T ≤ a.G3'
  g4' : 1721128720999 / T ≤ a.G4'
  j1 : 857479977935 / T ≤ a.J1
  j3 : 558483516990 / T ≤ a.J3
  fifth_ord : 737853564612 / T ≤ a.J5ord
  fifth_rec : 56225138951 / T ≤ a.J5rec

/-- Optional derivation of the rounded weighted J3 input from the two
restricted cell sums and the common lower multiplier in checks/ledger.py. -/
theorem round_j3 {j : ℝ}
    (h : 101230678358996 / T * (366224437212 / T + 370939003725 / T / 2) ≤ j) :
    558483516990 / T ≤ j := by
  exact le_trans (by norm_num [T]) h

theorem ordinary_lower {a : Terms} (h : Evaluations a) :
    5505041149986 / T ≤ ordinary a := by
  have u := add_le_add (add_le_add h.g2 h.g3) h.g4
  have p := add_le_add (add_le_add h.g2' h.g3') h.g4'
  refine le_trans ?_ (add_le_add u (div_le_div_of_nonneg_right p (by norm_num : (0 : ℝ) ≤ 2)))
  norm_num [T]

def bound : ℝ :=
  10 / 3 * (1 + 9267332999010 / T) - 96485891318413 / T / 2 -
  319608540172 / T + (325455144846000 / T) * (2746730186936 / T) -
  5505041149986 / T - 857479977935 / T - 558483516990 / T -
  (737853564612 / T + 56225138951 / T)

theorem coefficient_le {a : Terms} (h : Evaluations a) : coefficient a ≤ bound := by
  have prod : a.C * a.e ≤ (325455144846000 / T) * (2746730186936 / T) :=
    mul_le_mul h.price h.mass h.mass_nonneg (by norm_num [T])
  unfold coefficient bound
  linarith only [h.upper, h.prime, h.extension, prod, ordinary_lower h,
    h.j1, h.j3, h.fifth_ord, h.fifth_rec]

theorem exact_bound :
    bound = 5941615884198791225674723 / 1875000000000000000000000 := by
  norm_num [bound, T]

theorem bound_lt : bound < 3.168862 := by
  rw [exact_bound]
  norm_num

theorem local_from_window {S : ℝ} {a : Terms}
    (hw : WindowEstimate S a) (he : Evaluations a) : LocalUpper S bound := by
  intro d hd
  have h := hw (d - coefficient a) (sub_pos.mpr ((coefficient_le he).trans_lt hd))
  rwa [add_sub_cancel] at h

/-- An eventual bound for the actual count, independent of limsup conventions. -/
theorem count_eventually {S : ℝ} {a : Terms} (hS : 0 < S)
    (hw : WindowEstimate S a) (he : Evaluations a) :
    ∀ᶠ x in atTop, count x / mainTerm S x < 3.168862 :=
  global_eventually hS (by rw [exact_bound]; norm_num)
    (local_from_window hw he) _ bound_lt

theorem count_limsup_le {S : ℝ} {a : Terms} (hS : 0 < S)
    (hw : WindowEstimate S a) (he : Evaluations a) :
    limsup (fun x => count x / mainTerm S x) atTop ≤ bound :=
  global_limsup hS (by rw [exact_bound]; norm_num) (local_from_window hw he)

theorem count_limsup_lt {S : ℝ} {a : Terms} (hS : 0 < S)
    (hw : WindowEstimate S a) (he : Evaluations a) :
    limsup (fun x => count x / mainTerm S x) atTop < 3.168862 :=
  (count_limsup_le hS hw he).trans_lt bound_lt

#print axioms round_j3
#print axioms count_eventually
#print axioms count_limsup_le
#print axioms count_limsup_lt
end TwinPrimes.TwinUpperBound.LocalWindowTransfer
