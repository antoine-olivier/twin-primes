import Std

/-!
# Residue obstruction for signed `{7, -5}` reflection trees

Integer invariant from the `h1-2` campaign: every integer generated from `7` by the
reflection `u ↦ 2 - u` and the two scaling branches `u ↦ 7*u`, `u ↦ (-5)*u` satisfies
`u % 5 ∈ {0, 2}` or `u % 7 ∈ {0, 2}`, and therefore never reaches residue `1 (mod 210)`.

Scope: exact inductive residue invariant; external sumset estimates are separate.

@domain ParityBarriers
@role signed-reflection-tree-obstruction
@status proved
@requires none
@provides flip, signed, branches, pathRestriction, pathGap, witness_451771111_mod210, witness_451771111_unreachable
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.SignedTrees

def flip (u : Int) : Int := 2 - u
def signed (z : Int) : Int := 1 + 6 * z

theorem branches (z : Int) :
    7 * signed z = signed (7 * z + 1) ∧
    flip (7 * flip (signed z)) = signed (7 * z - 1) ∧
    (-5) * signed z = signed ((-5) * z - 1) ∧
    flip ((-5) * flip (signed z)) = signed ((-5) * z + 1) := by
  unfold signed flip
  omega

inductive Chain : Int → Prop
  | start : Chain 7
  | refl {u : Int} : Chain u → Chain (flip u)
  | left {u : Int} : Chain u → Chain (7 * u)
  | right {u : Int} : Chain u → Chain ((-5) * u)

theorem pathRestriction {u : Int} (hu : Chain u) :
    (u % 5 = 0 ∨ u % 5 = 2) ∨ (u % 7 = 0 ∨ u % 7 = 2) := by
  induction hu with
  | start => decide
  | refl _ ih => unfold flip; omega
  | left _ ih => omega
  | right _ ih => omega

theorem pathGap {u : Int} (hu : Chain u) : u % 210 ≠ 1 := by
  have := pathRestriction hu
  omega

theorem witness_451771111_mod210 : (451771111 : Int) % 210 = 1 := by decide

theorem witness_451771111_unreachable : ¬ Chain 451771111 := by
  intro h
  exact pathGap h witness_451771111_mod210

#print axioms branches
#print axioms pathRestriction
#print axioms pathGap
#print axioms witness_451771111_unreachable

end TwinPrimes.ParityBarriers.SignedTrees
