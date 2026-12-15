import JSPPenrose.EndRepairSupply
import JSPPenrose.ConstantNeighborhood

/-! Strict dominant energy on the whole manifold and trapped expansions for the original sign assignment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

open Bundle Manifold
variable {u : M → ℝ} {x : E}

open CoordinateInitialData
variable {p : M} {g k : TensorField}

variable {R : ℝ} {G K : Field}

variable {a : IntrinsicTensorField M} {v : E → ℝ}

variable {m A ε c : ℝ}
  (h : EndBand e R)
  (d : ChartRepair (e.metricInCoordinates data) (e.tensorInCoordinates data)
    m A R ε c G K v)

open FixedProfileJet.ExhaustionData

theorem EndBand.core_germ (hp : p ∉ e.outerTail (R/2)) :
    SameNear (h.joined d) data p ∧
    pastedFactor e R v =ᶠ[𝓝 p] fun _ => v 0 := by
  have hu := isOpen_interior.mem_nhds (h.inside hp)
  refine ⟨⟨?_,?_⟩,?_⟩
  · filter_upwards [hu] with y hy
    exact (h.joined_core d hy).1
  · filter_upwards [hu] with y hy
    exact (h.joined_core d hy).2.1
  · filter_upwards [hu] with y hy
    exact (h.joined_core d hy).2.2

theorem EndBand.strict (hs : ∀ p, 0 < constraintMargin data p) (p : M) :
    0 < constraintMargin (h.repaired d) p := by
  by_cases hp : p ∈ e.outerTail (R/2)
  · obtain ⟨z,hz,rfl⟩ := hp
    exact h.outer_strict d hz (hs _)
  obtain ⟨hg,hv⟩ := h.core_germ d hp
  exact constant_strict hg hv (h.factor_smooth d.constant d.smooth)
    (factor_pos d.bounds e R) (hs _)

theorem EndBand.trapped {z : BoundaryPoint M} {s : HorizonSign}
    (ht : data.boundaryUnitNormal.nullExpansion s z < 0) :
    (h.repaired d).boundaryUnitNormal.nullExpansion s z < 0 := by
  have hp : z.val ∉ e.outerTail (R/2) := interior_subset (h.compact (e.boundary_subset z.property))
  obtain ⟨hg,hv⟩ := h.core_germ d hp
  exact constant_trapped hg hv (h.factor_smooth d.constant d.smooth)
    (factor_pos d.bounds e R) ht

end JSPPenrose.RestCorrection
