import Std

/-!
# Matrix parity tensor rigidity

Pure matrix rigidity step from the `h1-2` parity campaign: any bilinear excess table
`E : Nat → Nat → F` whose first row, first column, and all linear test projections obey
one-variable alternating rigidity is forced to be the rank-one alternating tensor
`E i j = alt (alt (E 0 0) i) j`.

Scope: pure algebraic step; one-variable uniqueness on admissible sequences is taken as an
explicit hypothesis.

@domain ParityBarriers
@role matrix-parity-tensor-rigidity
@status proved
@requires none
@provides alt, tensor
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.BlockRigidity

variable {F T : Type} [Zero F] [Neg F]

def alt (a : F) (n : Nat) : F := if n % 2 = 0 then a else -a

theorem tensor (E : Nat → Nat → F) (test : T → (Nat → F) → F)
    (allowed : (Nat → F) → Prop)
    (negZero : -(0 : F) = 0)
    (one : ∀ b : Nat → F, allowed b → (∀ t, test t b = 0) →
      ∀ k, b k = alt (b 0) k)
    (rowOk : ∀ i, allowed (E i))
    (colOk : allowed (fun i => E i 0))
    (mixOk : ∀ t, allowed (fun i => test t (E i)))
    (row : ∀ t, test t (E 0) = 0)
    (col : ∀ t, test t (fun i => E i 0) = 0)
    (mix : ∀ t s, test s (fun i => test t (E i)) = 0) :
    ∀ i j, E i j = alt (alt (E 0 0) i) j := by
  have vanish (i : Nat) (t : T) : test t (E i) = 0 := by
    have e : test t (E i) = alt (test t (E 0)) i :=
      one (fun k => test t (E k)) (mixOk t) (mix t) i
    rw [e, row t]
    simp [alt, negZero]
  intro i j
  have first : E i 0 = alt (E 0 0) i := one _ colOk col i
  exact (one _ (rowOk i) (vanish i) j).trans (congrArg (fun x => alt x j) first)

#print axioms tensor

end TwinPrimes.ParityBarriers.BlockRigidity
