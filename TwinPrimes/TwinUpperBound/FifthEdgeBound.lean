import TwinPrimes.TwinUpperBound.FixedCutoffBridge

/-!
@domain: TwinUpperBound
@role: theorem
@status: conditional-on:Hyp
@requires: TwinPrimes.TwinUpperBound.FixedCutoffBridge
@provides: fifth, edges, fifth_bound, edges_bound, edges_standard
@combines-with: FixedCutoffBridge, ThirdMarkRecovery

Conditional variants using the same fixed signed estimates.
The fifth-mark integral is replaced in full. The last two integers
apply to the ordinary signed subtraction only. -/
open Filter
noncomputable section
namespace TwinPrimes.TwinUpperBound.FifthEdgeBound
open DyadicWindowing FixedCutoffBridge
open SingularSeriesEndpoints (singularSeries standardCount)
open LocalWindowTransfer (T)

def fifth : Choice := { fine with fifth := 885109243273 }
def edges : Choice := { fifth with
  extraA := 249840864 + 219310500 + 602370649
  extraB := 548152232 + 3724561944 + 7594006387 + 590290276 + 2062536464 }

theorem fifth_bound :
    0 ≤ c fifth ∧ c fifth ≤ 189821978830433146070654111504 / (6 * T^2) ∧
    189821978830433146070654111504 / (6 * T^2) < 3.163700 := by
  norm_num [c, u, v, w, fifth, fine, EnhancedBetaBound.referencePrice, T]

theorem edges_bound :
    3.163616 < c edges ∧ c edges ≤ 189816980053034446070654111504 / (6 * T^2) ∧
    189816980053034446070654111504 / (6 * T^2) < 3.163617 := by
  norm_num [c, u, v, w, edges, fifth, fine, EnhancedBetaBound.referencePrice, T]

theorem edges_standard (h : Hyp edges) :
    (limsup (fun x => standardCount x / mainTerm singularSeries x) atTop
      ≤ 189816980053034446070654111504 / (6 * T^2)) ∧
    (limsup (fun x => count x / mainTerm singularSeries x) atTop < 3.163617) ∧
    (∀ᶠ x in atTop, standardCount x / mainTerm singularSeries x < 3.163617) := by
  have hc : 0 ≤ c edges := le_trans (by norm_num) edges_bound.1.le
  have hz := edges_bound.2.1.trans_lt edges_bound.2.2
  obtain ⟨hl, hm, he⟩ := transfer h hc hz
  exact ⟨hl.trans edges_bound.2.1, hm.trans_lt hz, he⟩

#print axioms fifth_bound
#print axioms edges_bound
#print axioms edges_standard
end TwinPrimes.TwinUpperBound.FifthEdgeBound
