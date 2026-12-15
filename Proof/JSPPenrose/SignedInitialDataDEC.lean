module

public import JSPPenrose.ConstantTraceConstraints

/-!
The signed tensor used for the collar attachment preserves the actual
energy density and momentum norm. Every quantitative dominant-energy
margin is therefore preserved.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem signed_energy (data : SmoothInitialData M) (sign : HorizonSign) (point : M) :
    (data.affineSecondFundamental (-sign.factor) 0).intrinsicEnergyDensity point =
      data.intrinsicEnergyDensity point := by
  rw [affineSecondFundamental_energy, intrinsicEnergyDensity]
  cases sign <;> simp only [HorizonSign.factor] <;> ring

theorem signed_momentum_norm_square (data : SmoothInitialData M) (sign : HorizonSign) (point : M) :
    (data.affineSecondFundamental (-sign.factor) 0).intrinsicMomentumNormSq point =
      data.intrinsicMomentumNormSq point := by
  rw [affineSecondFundamental_momentumNormSq]
  cases sign <;> norm_num [HorizonSign.factor]

theorem signed_energy_margin (data : SmoothInitialData M) (sign : HorizonSign) (point : M) :
    (data.affineSecondFundamental (-sign.factor) 0).intrinsicEnergyDensity point -
        Real.sqrt ((data.affineSecondFundamental (-sign.factor) 0).intrinsicMomentumNormSq point) =
      data.intrinsicEnergyDensity point - Real.sqrt (data.intrinsicMomentumNormSq point) := by
  rw [signed_energy, signed_momentum_norm_square]

end

end JSPPenrose.SmoothInitialData
