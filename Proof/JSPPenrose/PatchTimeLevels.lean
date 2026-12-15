import JSPPenrose.TimeExpansionGerm
import JSPPenrose.SupportCommonPatch

/-! Local isometries preserving the second tensor preserve regularity and the signed expansion of a level. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {G K : TensorField} {y : SpatialPoint} {s : ℝ}
variable {g P : CovariantTensor} {A B : SpatialIndex → CovariantTensor}

variable {K₀ : Set SpatialPoint} {l u scale : ℝ}

variable {D P₀ B₀ : TensorField}

variable {J Q : TensorField} {V : Set ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}


open SmoothCoordinateChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {g₀ : N → ℝ}
    {e : SmoothCoordinateChart N} {q : N}

theorem regular_of_time_covector (hy : y ∈ c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c.chart.symm y))
    (h : grad (f ∘ c.chart.symm) y ≠ 0) :
    mvfderiv (I:=𝓡∂ 3) f (c.chart.symm y) ≠ 0 := by
  intro hd
  apply h
  funext i
  rw [show grad (f ∘ c.chart.symm) y i = partialDerivative i (f ∘ c.chart.symm) y from rfl,
    ← c.coordinateVector_derivative i hy hf,hd]
  rfl

theorem CommonPatch.level_chart (P : CommonPatch data base) (s : ℝ)
    (hy : y ∈ (P.chart e).chart.target)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f ((P.chart e).chart.symm y))
    (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 g₀ (e.chart.symm y))
    (hfg : (f ∘ (P.chart e).chart.symm) =ᶠ[𝓝 y] (g₀ ∘ e.chart.symm)) :
    signedLevel data s f ((P.chart e).chart.symm y) =
      signedLevel base s g₀ (e.chart.symm y) ∧
    (mvfderiv (I:=𝓡∂ 3) f ((P.chart e).chart.symm y) ≠ 0 ↔
      mvfderiv (I:=𝓡∂ 3) g₀ (e.chart.symm y) ≠ 0) := by
  have hh : y ∈ e.chart.target := hy.1
  constructor
  · rw [signedLevel,signedLevel,← chartExpansion_intrinsic data s hy hf,
      ← chartExpansion_intrinsic base s hh hg,P.expansion hy]
    exact test_germ .rfl rfl hfg s
  have h : grad (f ∘ (P.chart e).chart.symm) y = grad (g₀ ∘ e.chart.symm) y :=
    funext fun i => partialDerivative_congr hfg i
  have hdf := hf.mdifferentiableAt (by norm_num)
  have hdg := hg.mdifferentiableAt (by norm_num)
  exact ⟨fun hr => regular_of_time_covector hh hdg (h ▸ level_covector hy hdf hr),
    fun hr => regular_of_time_covector hy hdf (h.symm ▸ level_covector hh hdg hr)⟩

theorem CommonPatch.level (P : CommonPatch data base) (s : ℝ)
    (hp : q ∈ P.map.target) (hq : q ∈ e.chart.source)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f (P.map.symm q))
    (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 g₀ q)
    (hfg : (f ∘ P.map.symm) =ᶠ[𝓝 q] g₀) :
    signedLevel data s f (P.map.symm q) = signedLevel base s g₀ q ∧
    (mvfderiv (I:=𝓡∂ 3) f (P.map.symm q) ≠ 0 ↔ mvfderiv (I:=𝓡∂ 3) g₀ q ≠ 0) := by
  have hy := e.chart.map_source hq
  have hy' := P.pull_target hy (by rwa [e.chart.left_inv hq])
  have h := P.level_chart (f := f) (g₀ := g₀) s hy'
    (by rwa [P.inverse,e.chart.left_inv hq]) (by rwa [e.chart.left_inv hq])
    (by
      have ht := (e.chart.continuousAt_symm hy).tendsto
      rw [e.chart.left_inv hq] at ht
      exact ht.eventually hfg)
  rwa [P.inverse,e.chart.left_inv hq] at h

end JSPPenrose.FixedProfileJet.ExhaustionData
