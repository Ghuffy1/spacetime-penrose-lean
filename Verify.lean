import Penrose
import Horizon
import Sharpness

/-!
# Public statements and transitive axiom dependencies

After `lake build`, run `lake env lean Verify.lean` from the repository root.
-/

#check @JSPPenrose.spacetime_penrose
#print axioms JSPPenrose.spacetime_penrose

#check @JSPPenrose.spacetime_penrose_global_sign
#print axioms JSPPenrose.spacetime_penrose_global_sign

#check @JSPPenrose.spacetime_penrose_with_horizon
#print axioms JSPPenrose.spacetime_penrose_with_horizon

#check @JSPPenrose.spacetime_penrose_marginal
#print axioms JSPPenrose.spacetime_penrose_marginal

#check @JSPPenrose.spacetime_penrose_sharp
#print axioms JSPPenrose.spacetime_penrose_sharp

#check @JSPPenrose.spacetime_penrose_disconnected
#print axioms JSPPenrose.spacetime_penrose_disconnected
