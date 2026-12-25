import TwinPrimes.ShortGapFrequency.CellModel

/-!
# Valid Row Volume Counting and Harmonic Cap

Bounds the cardinality of bounded-volume tuple rows (`valid_card`) and
computes the harmonic-power row budget.

@domain ShortGapFrequency
@role row-volume-count
@status proved
@requires CellModel
@provides vector, volume, valid, vol_sum, valid_card
@combines-with ShortInterval47, CellModel
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open C47.Sieve

def vector {H : NS} (d : Choice H) (i : ↥H) := size (d i.val i.property)
def volume {H : NS} (d : Choice H) := ∏ i : ↥H, vector d i

lemma in_pool {X : ℝ} {h : ℕ} {H : NS} {d : Choice H} (hd : d ∈ rowPool X h H)
    (i : ↥H) : Primes (d i.val i.property) := by
  obtain ⟨n,_,hn⟩ := mem_biUnion.mp hd
  exact fun p hp => Nat.prime_of_mem_primeFactors
    (mem_powerset.mp (mem_pi.mp hn i.val i.property) hp)

lemma vol_pos {X : ℝ} {h : ℕ} {H : NS} {d : Choice H} (hd : d ∈ rowPool X h H) :
    0 < volume d := prod_pos fun i _ => size_pos (in_pool hd i)

lemma vector_inj (X : ℝ) (h : ℕ) (H : NS) :
    Set.InjOn (vector (H:=H)) ↑(rowPool X h H) := by
  intro d hd e he hde
  funext i hi
  exact size_inj (in_pool hd ⟨i,hi⟩) (in_pool he ⟨i,hi⟩) (congrFun hde ⟨i,hi⟩)

lemma vector_le {X : ℝ} {h : ℕ} {H : NS} {d : Choice H} (hd : d ∈ rowPool X h H)
    (i : ↥H) : vector d i ≤ volume d :=
  Nat.le_of_dvd (vol_pos hd) (dvd_prod_of_mem _ (mem_univ i))

def valid (X : ℝ) (h : ℕ) (H : NS) (D : ℕ) :=
  (rowPool X h H).filter fun d => volume d ≤ D

lemma vol_sum (X : ℝ) (h : ℕ) (H : NS) (D : ℕ) (hc : H.card = 48) :
    ∑ d ∈ valid X h H D, ((volume d):ℝ)⁻¹ ≤ (harmonic D:ℝ)^48 := by
  let s : ↥H → Finset ℕ := fun _ => Icc 1 D
  let W (f : ↥H → ℕ) : ℝ := ∏ i, (f i:ℝ)⁻¹
  have he : (∑ f ∈ Fintype.piFinset s, W f) = (harmonic D:ℝ)^48 := by
    have e := Finset.prod_univ_sum s (fun (_ : ↥H) (n : ℕ) => (n:ℝ)⁻¹)
    unfold W
    rw [← e]
    simp only [s,prod_const,card_univ,Fintype.card_coe,hc,harmonic_eq_sum_Icc]
    push_cast; rfl
  have hs : (valid X h H D).image vector ⊆ Fintype.piFinset s := by
    refine image_subset_iff.mpr fun d hd => Fintype.mem_piFinset.mpr fun i => ?_
    obtain ⟨hp,hv⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨size_pos (in_pool hp i),(vector_le hp i).trans hv⟩
  rw [← he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun f _ _ =>
    prod_nonneg fun i _ => by positivity))
  have hi : Set.InjOn (vector (H:=H)) ↑(valid X h H D) :=
    (vector_inj X h H).mono (fun _ ht => (mem_filter.mp ht).1)
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun d _ => by simp [volume, W, Finset.prod_inv_distrib])

theorem valid_card (X : ℝ) (h : ℕ) (H : NS) (D : ℕ) (hc : H.card = 48) :
    ((valid X h H D).card:ℝ) ≤ D * (harmonic D:ℝ)^48 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (vol_sum X h H D hc) (Nat.cast_nonneg _))
  rw [mul_sum]
  have e : ((valid X h H D).card:ℝ) = ∑ _d ∈ valid X h H D, (1:ℝ) := by simp
  rw [e]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hv⟩ := mem_filter.mp hd
  rw [← div_eq_mul_inv]
  exact (one_le_div (by exact_mod_cast vol_pos hp)).mpr (Nat.cast_le.mpr hv)

theorem supported_realization {X J : ℝ} (hx : 2 ≤ X) (hj : 0 < J)
    (h D : ℕ) {Q : ℕ} (hq : 0 < Q) (H : NS) (hc : H.card = 48)
    (F : (↥H → ℝ) → ℝ) (hf : Profile H F J)
    (support : ∀ d ∈ rowPool X h H, D < volume d → F (coords X H d) = 0) :
    ∃ A : Form, (∀ n ∈ origins X h, eval A n = amplitude H (coeff X Q H F) n) ∧
      l1 A ≤ (Q:ℝ) * ((D:ℝ) * (harmonic D:ℝ)^48 * J) := by
  obtain ⟨A,ha,hl⟩ := realize hx h hq H F
  refine ⟨A,ha,?_⟩
  rw [hl,sum_product]
  have e : (Q:ℝ) * ((D:ℝ) * (harmonic D:ℝ)^48 * J) =
      ∑ _b ∈ range Q, (D:ℝ) * (harmonic D:ℝ)^48 * J := by simp
  rw [e]
  refine sum_le_sum fun b _ => ?_
  have h0 (d : Choice H) (hd : d ∈ rowPool X h H) (hn : d ∉ valid X h H D) :
      |coeff X Q H F b d| = 0 := by
    have hu : D < volume d := lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨hd,hh⟩))
    simp [coeff,support d hd hu]
  rw [← sum_subset (show valid X h H D ⊆ rowPool X h H from filter_subset _ _) h0]
  have hu := sum_le_sum (fun d (_ : d ∈ valid X h H D) => coeff_bound (X:=X) (Q:=Q) hj hf b d)
  rw [sum_const,nsmul_eq_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (valid_card X h H D hc) hj.le)
end C47.Progression

#print axioms C47.Progression.valid_card
#print axioms C47.Progression.supported_realization
