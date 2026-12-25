import Std

/-!
# Three-colour combinatorial inversion and strict support drop

Finite inclusion–exclusion identity `injective F = total3 F - merged F + 2 * oneBlock F`
on `{0, 1, 2}^3`, envelope propagation (`estimate`, `allSame`, `fourSame`, `twoSame`),
and strict occupancy drop under cancellation (`strictDrop`).

Scope: finite integer algebra; analytic colour-sum estimates are separate.

@domain BoundedGapSieve
@role three-colour-combinatorial-inversion
@status proved
@requires none
@provides sumThree, total3, merged, oneBlock, injective, recover, Within, estimate
@combines-with BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.AngularInverse

def sumThree (g : Nat → Int) : Int := g 0 + g 1 + g 2

def total3 (F : Nat → Nat → Nat → Int) : Int :=
  sumThree (fun i => sumThree (fun j => sumThree (fun k => F i j k)))

def merged (F : Nat → Nat → Nat → Int) : Int :=
  sumThree (fun i => sumThree (fun j => F i i j + F i j i + F j i i))

def oneBlock (F : Nat → Nat → Nat → Int) : Int :=
  sumThree (fun i => F i i i)

def injective (F : Nat → Nat → Nat → Int) : Int :=
  F 0 1 2 + F 0 2 1 + F 1 0 2 + F 1 2 0 + F 2 0 1 + F 2 1 0

theorem recover (F : Nat → Nat → Nat → Int) :
    injective F = total3 F - merged F + 2 * oneBlock F := by
  simp only [injective, total3, merged, oneBlock, sumThree]
  omega

def Within (m v : Int) : Prop := -m ≤ v ∧ v ≤ m

theorem estimate (F : Nat → Nat → Nat → Int) (B : Int)
    (h₁ : Within (27 * B) (total3 F)) (h₂ : Within (27 * B) (merged F))
    (h₃ : Within (3 * B) (oneBlock F)) :
    Within (60 * B) (injective F) := by
  rw [recover]
  unfold Within at *
  omega

theorem allSame (B x : Int) (h : Within (60 * B) (6 * x)) :
    Within (10 * B) x := by
  unfold Within at *
  omega

theorem fourSame (B x u v : Int)
    (h : Within (60 * B) (4 * x + u + v))
    (hu : Within (10 * B) u) (hv : Within (10 * B) v) :
    Within (20 * B) x := by
  unfold Within at *
  omega

theorem twoSame (B x u v w z : Int)
    (h : Within (60 * B) (2 * x + u + v + w + z))
    (hu : Within (20 * B) u) (hv : Within (20 * B) v)
    (hw : Within (20 * B) w) (hz : Within (20 * B) z) :
    Within (70 * B) x := by
  unfold Within at *
  omega

def occupied (x : Int) : Nat := if x = 0 then 0 else 1

theorem strictDrop (u d : Int) (hu : u > 0) (hd : d > 0) :
    occupied (u - d) < occupied u + occupied d := by
  unfold occupied
  split <;> split <;> split <;> omega

#print axioms recover
#print axioms estimate
#print axioms allSame
#print axioms fourSame
#print axioms twoSame
#print axioms strictDrop

end TwinPrimes.BoundedGapSieve.AngularInverse
