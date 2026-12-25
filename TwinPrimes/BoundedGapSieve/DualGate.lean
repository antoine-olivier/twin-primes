import TwinPrimes.BoundedGapSieve.ConeSubdivision

/-!
# Certified dual gate threshold and witness

Exact depth-33 cone subdivision certificate (`dualUpper`) and matching 32-step
boundary word (`dualWitness`) for the linear form `x*(3 + 6k + 4l) - 2y*(1 + k + l)`
evaluated at the simplex vertices `(0, 1)`, `(0, 1/2)`, `(1/2, 1/2)`.

Scope: discrete integer cone certificate; passage to the closed real convex hull is external.

@domain BoundedGapSieve
@role dual-gate-cone-certificate
@status proved
@requires ConeSubdivision
@provides Upper, Match, dualUpper, dualWitness
@combines-with ConeSubdivision, BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.DualGate

open TwinPrimes.BoundedGapSieve.ConeSubdivision

def Upper (x y : Int) : Prop := Valid (7 * x - 4 * y) (5 * x - 3 * y) (8 * x - 4 * y)
def Match (x y : Int) : Prop := Touch (7 * x - 4 * y) (5 * x - 3 * y) (8 * x - 4 * y)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dualUpper : Upper 981802129 1717075081 := by
  unfold Upper
  apply safeSound (n := 33)
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dualWitness : Match 46839187025 81917118001 := by
  unfold Match
  apply testSound (w := [
    false, false, false, false, false, true, false, true,
    false, true, true, false, true, true, true, false,
    true, true, false, false, true, false, true, true,
    true, true, true, true, true, false, true, false])
  decide

#print axioms dualUpper
#print axioms dualWitness

end TwinPrimes.BoundedGapSieve.DualGate
