import JSPPenrose.ParametricBend

/-! The two vacuum constraints for a smooth parametrization with an orthogonal unit normal and positive induced metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart


variable {x : E} {Y : E → E} {m s r : ℝ}

variable {t : E → ℝ} {N : E → V}

theorem param_compatible (h : ExteriorPoint m (Y x)) (ht : ContDiffAt ℝ ∞ t x)
    (hy : ContDiffAt ℝ ∞ Y x) (ho : SliceBasis (paramFrame m t Y N) x) :
    SliceCompatible (paramFrame m t Y N) x := by
  refine ⟨ho,h.tangent_smooth ht hy,?_,param_torsion h ht hy N⟩
  intro i u v
  rw [lor_comm u]
  exact spin_skew _ _ _ _ _

theorem param_regular (h : ExteriorPoint m (Y x)) (hn : ContDiffAt ℝ ∞ N x)
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ t z ∧ ContDiffAt ℝ ∞ Y z ∧
      SliceBasis (paramFrame m t Y N) z) :
    RegularSlice (paramFrame m t Y N) x := by
  obtain ⟨ht,hy,_⟩ := hs.self_of_nhds
  refine ⟨?_,hn,fun i j => ?_⟩
  · filter_upwards [hs,hy.continuousAt.norm.eventually (Ioi_mem_nhds h.outside)] with z hz h₁
    exact param_compatible ⟨h.mass,h₁⟩ hz.1 hz.2.1 hz.2.2
  · exact (space_smooth (h.tangent_smooth ht hy j) i).add
      (spin_smooth (h.time_smooth hy) (h.space_smooth hy)
        (h.tangent_smooth ht hy i) (h.tangent_smooth ht hy j))

theorem param_vacuum (h : ExteriorPoint m (Y x)) (hn : ContDiffAt ℝ ∞ N x)
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ t z ∧ ContDiffAt ℝ ∞ Y z ∧
      SliceBasis (paramFrame m t Y N) z) :
    energyDensity (paramFrame m t Y N).metric (paramFrame m t Y N).form x = 0 ∧
    ∀ i, momentumDensity (paramFrame m t Y N).metric (paramFrame m t Y N).form x i = 0 :=
  (h.jet hs.self_of_nhds.2.1 t).vacuum (param_regular h hn hs) (schwarz_vacuum h.pos h.lo h.hi)

end JSPPenrose.RestCorrection
