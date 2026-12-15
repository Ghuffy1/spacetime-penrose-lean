module

public import JSPPenrose.SmoothEnclosingSurface
public import JSPPenrose.MassArea

/-!
The minimum over the broader surface class is bounded above by the earlier
minimum. Consequently, a sharp inequality and rigidity theorem for the earlier
minimum imply the corresponding assertions for the broader class.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

theorem penroseAreaRadius_mono {first second : ℝ} (harea : first ≤ second) :
    penroseAreaRadius first ≤ penroseAreaRadius second := by
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right harea (by positivity)

theorem penroseAreaRadius_injective_nonneg {first second : ℝ}
    (hfirst : 0 ≤ first) (hsecond : 0 ≤ second)
    (hequal : penroseAreaRadius first = penroseAreaRadius second) : first = second := by
  have hconstant : 0 < (16 : ℝ) * Real.pi := by positivity
  have hquotient : first / (16 * Real.pi) = second / (16 * Real.pi) :=
    (Real.sqrt_inj (div_nonneg hfirst hconstant.le) (div_nonneg hsecond hconstant.le)).mp hequal
  exact (div_left_inj₀ hconstant.ne').mp hquotient

namespace SmoothInitialData

open Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem smooth_penrose_of_previous_bound (data : SmoothInitialData M) (mass : ℝ)
    (hbound : penroseAreaRadius data.minimumEnclosingArea ≤ mass) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ mass :=
  (penroseAreaRadius_mono data.minimumSmoothEnclosingArea_le_previous).trans hbound

theorem previous_area_eq_of_smooth_equality (data : SmoothInitialData M) (mass : ℝ)
    (hbound : penroseAreaRadius data.minimumEnclosingArea ≤ mass)
    (hequality : mass = penroseAreaRadius data.minimumSmoothEnclosingArea) :
    data.minimumEnclosingArea = data.minimumSmoothEnclosingArea := by
  apply penroseAreaRadius_injective_nonneg data.minimumEnclosingArea_nonneg_of_geometry
    data.minimumSmoothEnclosingArea_nonneg
  exact le_antisymm (hequality ▸ hbound)
    (penroseAreaRadius_mono data.minimumSmoothEnclosingArea_le_previous)

theorem smooth_rigidity_of_previous_rigidity (data : SmoothInitialData M) (mass : ℝ)
    {rigidity : Prop} (hbound : penroseAreaRadius data.minimumEnclosingArea ≤ mass)
    (hrigidity : mass = penroseAreaRadius data.minimumEnclosingArea → rigidity)
    (hequality : mass = penroseAreaRadius data.minimumSmoothEnclosingArea) : rigidity := by
  apply hrigidity
  rw [data.previous_area_eq_of_smooth_equality mass hbound hequality]
  exact hequality

end SmoothInitialData

end

end JSPPenrose
