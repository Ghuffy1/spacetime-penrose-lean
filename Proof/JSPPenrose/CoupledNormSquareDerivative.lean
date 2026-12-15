module

public import JSPPenrose.CoupledScalarFlux
public import WeakPenrose.CoupledNormSquareDerivative

/-! Both sides of the boundary and interior argument use the same declarations
for the physical flux and the implicit height. Keep one copy of those
declarations when the two development libraries are imported together. -/
