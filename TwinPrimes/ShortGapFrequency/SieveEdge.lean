import TwinPrimes.ShortGapFrequency.SievePenalty

/-!
# Sieve Edge Collision Packing

Packs colliding shift pairs `(z.1, z.2)` in `ordered H` (`pack`, `unpack`) to bound prime-collision penalties over 49-tuples.

@domain ShortGapFrequency
@role sieve-edge-collision-packing
@status proved
@requires SievePenalty
@provides ordered, edge, ord_mem, collision, pair_max, pack, unpack, packed
@combines-with SievePairs, SievePenalty, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

def ordered (H : NS) := (H ×ˢ H).filter (fun z => z.1 < z.2)
def edge (z : ℕ × ℕ) := z.2 - z.1
lemma ord_mem {H : NS} {z : ℕ × ℕ} : z ∈ ordered H ↔ z.1 ∈ H ∧ z.2 ∈ H ∧ z.1 < z.2 := by
  simp [ordered, and_assoc]

lemma collision (H : NS) (p : ℕ) (h : ¬good H p) :
    ∃ z ∈ ordered H, p ∣ edge z := by
  unfold good Set.InjOn at h
  push Not at h
  obtain ⟨x,hx,y,hy,he,hn⟩ := h
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact ⟨(x,y),ord_mem.mpr ⟨hx,hy,hl⟩,(Nat.modEq_iff_dvd' hl.le).mp he⟩
  · exact ⟨(y,x),ord_mem.mpr ⟨hy,hx,hl⟩,(Nat.modEq_iff_dvd' hl.le).mp he.symm⟩

lemma pair_max (Y : ℕ) (H : NS) (hc : H.card = 49) :
    ∃ z ∈ ordered H, cost Y H ≤ spike (primesTo Y) (edge z) ^ power := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < H.card by omega)
  have no : (ordered H).Nonempty := by
    rcases lt_or_gt_of_ne hne with e | e
    · exact ⟨(x,y),ord_mem.mpr ⟨hx,hy,e⟩⟩
    · exact ⟨(y,x),ord_mem.mpr ⟨hy,hx,e⟩⟩
  let f (z : ℕ × ℕ) := spike (primesTo Y) (edge z)
  obtain ⟨z,hz,hmax⟩ := exists_max_image (ordered H) f no
  have hf (u) : 1 ≤ f u := spike_ge _ (pt_prime Y) _
  have hp : penalty Y H ≤ ∏ u ∈ ordered H, f u := by
    unfold f spike
    rw [Finset.prod_comm]
    unfold penalty
    apply Finset.prod_le_prod
    · intro p h
      split
      · exact zero_le_one
      · exact zero_le_one.trans (inv_ge (pt_prime Y p h))
    intro p h
    let b (u : ℕ × ℕ) := if p ∣ edge u then invFac p else 1
    have hu (u) (_ : u ∈ ordered H) : 1 ≤ b u := by
      unfold b
      split; exact inv_ge (pt_prime Y p h); exact le_rfl
    split_ifs with hg
    · exact prod_ge _ _ hu
    · obtain ⟨v,hv,hd⟩ := collision H p hg
      exact (show invFac p = b v by simp [b,hd]).trans_le (prod_one_term _ _ hu hv)
  have hn : (ordered H).card ≤ 2401 :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_product,hc])
  have he : penalty Y H ≤ f z ^ 2401 := by
    refine hp.trans ((prod_le_prod (fun u _ => zero_le_one.trans (hf u)) hmax).trans ?_)
    rw [prod_const]
    exact pow_le_pow_right₀ (hf z) hn
  refine ⟨z,hz,?_⟩
  rw [cost,power,pow_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans (penalty_ge Y H)) he _

def pack (H : NS) (z : ℕ × ℕ) : NS × ℕ × ℕ :=
  ((H.erase z.1).erase z.2, z.1, edge z)
def unpack (u : NS × ℕ × ℕ) := insert u.2.1 (insert (u.2.1+u.2.2) u.1)
lemma packed {H : NS} {z : ℕ × ℕ} (hz : z ∈ ordered H) : unpack (pack H z) = H := by
  obtain ⟨hx,hy,he⟩ := ord_mem.mp hz
  simp only [unpack,pack,edge,Nat.add_sub_of_le he.le]
  rw [insert_erase (mem_erase.mpr ⟨he.ne',hy⟩),insert_erase hx]

lemma pack_range (h : ℕ) {H : NS} (hh : H ∈ all49 h) {z : ℕ × ℕ}
    (hz : z ∈ ordered H) :
    pack H z ∈ ((range (h+1)).powersetCard 47) ×ˢ (range (h+1) ×ˢ Icc 1 h) := by
  obtain ⟨hx,hy,he⟩ := ord_mem.mp hz
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
  have ht := mem_range.mp (hs hy)
  refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
    mem_product.mpr ⟨hs hx,mem_Icc.mpr (by simp only [pack, edge]; omega)⟩⟩
  · exact (erase_subset _ _).trans ((erase_subset _ _).trans hs)
  · change ((H.erase z.1).erase z.2).card = 47
    rw [card_erase_of_mem (mem_erase.mpr ⟨he.ne',hy⟩),card_erase_of_mem hx,hc]

end C47.Sieve

#print axioms C47.Sieve.pair_max
#print axioms C47.Sieve.packed
#print axioms C47.Sieve.pack_range
