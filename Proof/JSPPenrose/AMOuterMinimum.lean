import JSPPenrose.AMOuterSheet

/-! The local comparison for a binary limit of globally near-minimal scalar transitions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


namespace Minimum
variable [T2Space M]

local instance minMeasurable : MeasurableSpace M := borel M
local instance minBorel : BorelSpace M := ⟨rfl⟩

def speed (D : SmoothInitialData M) (f : M → ℝ) (x : M) : ℝ :=
  D.tangentNorm x (D.gradient f x)

def phase (D : SmoothInitialData M) (E : Set M) : Set M :=
  {x | ∀ U ∈ 𝓝 x, 0 < D.volume (U ∩ E)}

def surface (D : SmoothInitialData M) (E : Set M) : Set M :=
  phase D E ∩ phase D Eᶜ

def SmoothUnit (v : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ v ∧ ∀ x, v x ∈ Icc (0:ℝ) 1

def LocalL1 (D : SmoothInitialData M) (E : Set M) (f : ℕ → M → ℝ) : Prop :=
  ∀ K : Set M, IsCompact K →
    Tendsto (fun i => ∫ x in K, |f i x - E.indicator (fun _ => (1:ℝ)) x| ∂D.volume)
      atTop (𝓝 0)

def Compare (D : SmoothInitialData M) (f : M → ℝ) (ε : ℝ) : Prop :=
  ∀ (c : SmoothCoordinateChart M) (η v : M → ℝ),
    SmoothUnit η → HasCompactSupport η → tsupport η ⊆ c.chart.source →
    tsupport η ⊆ (𝓡∂ 3).interior M → SmoothUnit v →
    (∫ x, η x * speed D f x ∂D.volume) ≤
      (∫ x, η x * speed D v x ∂D.volume) +
      (∫ x, speed D η x * |v x - f x| ∂D.volume) + ε

def Optimal (D : SmoothInitialData M) (E : Set M) : Prop :=
  MeasurableSet E ∧ ∃ (f : ℕ → M → ℝ) (ε : ℕ → ℝ),
    (∀ i, SmoothUnit (f i)) ∧ LocalL1 D E f ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, Compare D (f i) (ε i)

end Minimum

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
