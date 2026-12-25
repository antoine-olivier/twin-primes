import TwinPrimes.TwinUpperBound.FifthEdgeBound

/-!
@domain: TwinUpperBound
@role: theorem
@status: conditional-on:Hyp
@requires: TwinPrimes.TwinUpperBound.FifthEdgeBound
@provides: revised, routed, recovered, finer, revised_lt, routed_lt, recovered_bound, recovered_standard, admissible_strong, cutoff_payment, finer_bound, finer_standard
@combines-with: FifthEdgeBound, TwinUpper316

Conditional signed transfer after enlarging the third reservation,
replacing the fourth-mark comparison and recovering discarded triples.
No numerical integral or prime distribution input is postulated as an axiom. -/

open Filter
noncomputable section
namespace TwinPrimes.TwinUpperBound.ThirdMarkRecovery
open DyadicWindowing FixedCutoffBridge FifthEdgeBound
open SingularSeriesEndpoints (singularSeries standardCount)
open LocalWindowTransfer (T)

/-- Coefficients in inverse units 1/T. Cancel the previous entries
before inserting the integrated ninth table. The two tails are raw. -/
def revised (a b : ℝ) : Choice := { edges with
  extraA := edges.extraA - (101230678358996 / T) * 366224437212 +
    (38181305476382 + a) / 100
  extraB := edges.extraB - (101230678358996 / T) * 370939003725 +
    (38815651736160 + b) / 100 }

def routed (a b : ℝ) : Choice := { revised a b with
  fourthA := 202211955891
  fourthB := 184149927307 }

def recovered : Choice := routed 444543686897 (855170968269 + 753445263374)

theorem revised_lt :
    0 ≤ c (revised 0 0) ∧ c (revised 0 0) < 3.163443 := by
  norm_num [c, u, v, w, revised, edges, fifth, fine, EnhancedBetaBound.referencePrice, T]

theorem routed_lt :
    0 ≤ c (routed 0 0) ∧ c (routed 0 0) < 3.163239 := by
  norm_num [c, u, v, w, routed, revised, edges, fifth, fine, EnhancedBetaBound.referencePrice, T]

theorem recovered_bound :
    3.163113 < c recovered ∧ c recovered ≤ 189786792140003863070654111504 / (6*T^2) ∧
    189786792140003863070654111504 / (6*T^2) < 3.163114 := by
  norm_num [c, u, v, w, recovered, routed, revised, edges, fifth, fine, EnhancedBetaBound.referencePrice, T]

theorem recovered_standard (h : Hyp recovered) :
    (limsup (fun x => standardCount x / mainTerm singularSeries x) atTop
      ≤ 189786792140003863070654111504 / (6*T^2)) ∧
    (limsup (fun x => count x / mainTerm singularSeries x) atTop
      ≤ 189786792140003863070654111504 / (6*T^2)) ∧
    (∀ᶠ x in atTop, standardCount x / mainTerm singularSeries x < 3.163114) := by
  have hc : 0 ≤ c recovered := le_trans (by norm_num) recovered_bound.1.le
  obtain ⟨hl, hm, he⟩ := transfer h hc (recovered_bound.2.1.trans_lt recovered_bound.2.2)
  exact ⟨hl.trans recovered_bound.2.1, hm.trans recovered_bound.2.1, he⟩

/-- On a T4 box with y equal to the last mark and w the sum of all
four marks, this certifies the extra domain condition for Gstrong. -/
theorem admissible_strong {y w H : ℝ} (hd : w < H) (hh : 2*H ≤ 1 + (w-y)) :
    2 + y/(H-w) ≤ (1-w)/(H-w) := by
  have hp := sub_pos.mpr hd
  field_simp
  linarith

/-- The excluded strip has zero former contribution. At the smaller
cutoff the lower density is L/d, and the switched charge is integrated
against the fourth mark. This checks the signed payment and endpoints. -/
theorem cutoff_payment {L C d z zmax lower cost : ℝ} (hd : 0 < d)
    (hz : 0 < z) (hu : z ≤ zmax) (hr : d ≤ 2*z)
    (hl : 61 / 1000 ≤ L) (hc : C ≤ 1850 / 1000)
    (hlo : L/d ≤ lower) (hcost : cost ≤ C * (2/d - 1/z)) :
    (61 / 1000 - 1850 / 1000 * (2 - d/zmax))/d ≤ lower - cost := by
  have hm := hz.trans_le hu
  have hpos : 0 ≤ 2/d - 1/z := sub_nonneg.mpr (by field_simp; linarith)
  have he : (61 / 1000 - 1850 / 1000 * (2 - d/zmax))/d =
      61 / 1000 / d - 1850 / 1000 * (2/d - 1/zmax) := by field_simp
  rw [he]
  refine sub_le_sub ((div_le_div_of_nonneg_right hl hd.le).trans hlo) (hcost.trans ?_)
  exact mul_le_mul hc (sub_le_sub_left (one_div_le_one_div_of_le hz hu) _)
    hpos (by norm_num)

def finer : Choice := routed 520267954444 (1008214201013 + 894291995118)

theorem finer_bound :
    3.163090 < c finer ∧ c finer ≤ 189785456124505117070654111504 / (6*T^2) ∧
    189785456124505117070654111504 / (6*T^2) < 3.163091 := by
  norm_num [c, u, v, w, finer, routed, revised, edges, fifth, fine, EnhancedBetaBound.referencePrice, T]

theorem finer_standard (h : Hyp finer) :
    (limsup (fun x => standardCount x / mainTerm singularSeries x) atTop
      ≤ 189785456124505117070654111504 / (6*T^2)) ∧
    (limsup (fun x => count x / mainTerm singularSeries x) atTop
      ≤ 189785456124505117070654111504 / (6*T^2)) ∧
    (∀ᶠ x in atTop, standardCount x / mainTerm singularSeries x < 3.163091) := by
  have hc : 0 ≤ c finer := le_trans (by norm_num) finer_bound.1.le
  obtain ⟨hl, hm, he⟩ := transfer h hc (finer_bound.2.1.trans_lt finer_bound.2.2)
  exact ⟨hl.trans finer_bound.2.1, hm.trans finer_bound.2.1, he⟩

#print axioms finer_bound
#print axioms finer_standard
#print axioms revised_lt
#print axioms routed_lt
#print axioms recovered_bound
#print axioms recovered_standard
#print axioms admissible_strong
#print axioms cutoff_payment
end TwinPrimes.TwinUpperBound.ThirdMarkRecovery
