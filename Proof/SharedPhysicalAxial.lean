module

public import JSPPenrose.CoupledNormSquareDerivative

@[expose] public section
noncomputable section

def JSPPenrose.CoupledWarp.normSquareAxialCoefficient (lapse : ℝ → ℝ) (height normSq : ℝ) : ℝ :=
  4 / ((1 + lapse height ^ 2 * normSq) * JSPPenrose.CoupledWarp.normSquareResponse lapse height normSq)

end
