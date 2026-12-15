import JSPPenrose.HorizonSignedJet

/-! Traces of the stationary equation and the metric in the original chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

open ContinuousLinearMap
variable {K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ}

def Traces (D : Patch S) (K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ) :=
  ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → ∀ v w,
    Tendsto (fun z => D.tensor z v w) (𝓝[D.side] y) (𝓝 (K y v w))

lemma lie_cont (hg : ContDiffAt ℝ ∞ D.G z) (hx : ContDiffAt ℝ ∞ D.X z)
    (v w : SpatialPoint) : ContinuousAt (fun y => lieDerivative D.G D.X y v w) z := by
  have h := (hg.clm_apply (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := w))
  have hd (u : SpatialPoint) : ContinuousAt (fun y => fderiv ℝ D.X y u) z :=
    (hx.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const
  exact ((((h.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply hx.continuousAt).add
    ((hg.continuousAt.clm_apply (hd v)).clm_apply continuousAt_const))).add
    ((hg.continuousAt.clm_apply continuousAt_const).clm_apply (hd w))

lemma stationary_limit (hK : D.Traces K) :
    ∀ᶠ z in 𝓝 D.p, D.A.t z = 0 → D.StationaryAt K z := by
  filter_upwards [D.g_reg,D.X_reg,D.u_reg,hK,eventually_eventually_nhds.mpr
    (stationary_near (D := D))] with z hg hx hu hk hs
  intro ht v w
  have : (𝓝[D.side] z).NeBot := frequently_iff_neBot.mp (D.A.approach ht)
  have h := (lie_cont hg hx v w).continuousWithinAt.tendsto (s := D.side)
  have he := h.add ((tendsto_const_nhds (x := (2:ℝ)) |>.mul
    hu.continuousAt.continuousWithinAt.tendsto).mul (hk ht v w))
  apply tendsto_nhds_unique_of_eventuallyEq he tendsto_const_nhds
  exact eventually_nhdsWithin_iff.mpr (hs.mono fun _ hy hh => hy hh v w)

lemma symmetric_limit (D : Patch S) :
    ∀ᶠ z in 𝓝 D.p, D.A.t z = 0 → ∀ v w, D.G z v w = D.G z w v := by
  filter_upwards [D.g_reg,eventually_eventually_nhds.mpr D.on_side] with z hg hs
  intro ht v w
  have h (a b : SpatialPoint) : ContinuousAt (fun y => D.G y a b) z :=
    (hg.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  apply tendsto_nhds_unique_of_frequently_eq (h v w).tendsto (h w v).tendsto
  apply ((D.A.approach ht).and_eventually hs).mono
  intro y hy
  have he := (hy.2 hy.1).1.2.2.2.2
  rw [he,he,S.g.metric.symm]

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
