import JSPPenrose.EndOriginalRealization

/-! Boundary traces of the lapse, the shift, the metric and the normal derivative on the original space. -/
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

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {A : X → Space}

variable {R : Potentials d} {c : X → SpatialPoint} {ψ : SpatialPoint → X}

def Matching (D : Patch S) (R : Potentials d) (i : M → X) (c : X → SpatialPoint)
    (y : SpatialPoint) : Prop :=
  D.u y = R.u (i (D.j y)) ∧ D.X y = diff c (i (D.j y)) (R.Y (i (D.j y))) ∧
  ∀ v, fderiv ℝ D.u y v = mvfderiv (I := 𝓡∂ 3) R.u (i (D.j y)) (axes c v (i (D.j y)))

lemma Placed.matching (H : D.Placed i x c) (O : Restriction S R i) :
    ∀ᶠ y in 𝓝[D.side] D.p, D.Matching R i c y := by
  filter_upwards [H.near_restricted O,H.limit.eventually H.valid,
    eventually_nhdsWithin_iff.mpr D.on_side,
    (eventually_eventually_nhds.mpr D.on_side).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with y ha hc hy hj ht
  have hz := hy.1
  refine ⟨hz.2.2.1.trans (O.lapse _),?_,?_⟩
  · change Coordinate c (i (D.j y)) at hc
    rw [← O.shift,← hz.2.2.2.1,ha,hc.axes_right]
  intro v
  have he : D.u =ᶠ[𝓝 y] S.u ∘ D.j := by
    filter_upwards [hj,D.A.t.continuous.continuousAt.eventually
      (lt_mem_nhds (show 0 < D.A.t y from ht))] with z hh hz'
    exact (hh hz').1.2.2.1
  rw [pulled_deriv hz (S.smooth _) he,← ha,← O.transport R.u R.lapse,
    show R.u ∘ i = S.u from (funext O.lapse).symm]

theorem Placed.face_values (H : D.Placed i x c) (O : Restriction S R i)
    (hψ : D.FaceMap c i ψ) : ∀ᶠ z in 𝓝 D.p, D.A.t z = 0 →
      D.u z = R.u (ψ z) ∧ D.X z = diff c (ψ z) (R.Y (ψ z)) ∧
      ∀ v, fderiv ℝ D.u z v = mvfderiv (I := 𝓡∂ 3) R.u (ψ z) (axes c v (ψ z)) := by
  have ha := eventually_nhdsWithin_iff.mp (H.matching O)
  filter_upwards [hψ,eventually_eventually_nhds.mpr ha,D.u_reg,D.X_reg] with z hz hj hu hX ht
  obtain ⟨hc,he⟩ := hz ht
  have : (𝓝[D.side] z).NeBot := frequently_iff_neBot.mp (D.A.approach ht)
  have hh := eventually_nhdsWithin_iff.mpr hj
  refine ⟨tendsto_nhds_unique_of_eventuallyEq hu.continuousAt.continuousWithinAt.tendsto
    (R.lapse.continuous.continuousAt.tendsto.comp he) (hh.mono fun _ h => h.1),?_,?_⟩
  · have hv : ContinuousAt (fun y => diff c y (R.Y y)) (ψ z) :=
      (hc.reg.mvfderiv (R.shift _) (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq hX.continuousAt.continuousWithinAt.tendsto
      (hv.tendsto.comp he) (hh.mono fun _ h => h.2.1)
  intro v
  have hv : ContinuousAt (fun y => mvfderiv (I := 𝓡∂ 3) R.u y (axes c v y)) (ψ z) :=
    ((R.lapse _).mvfderiv (hc.axes_reg v) (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuousAt
  have hd := (hu.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply
    (continuousAt_const (y := v))
  exact tendsto_nhds_unique_of_eventuallyEq hd.continuousWithinAt.tendsto
    (hv.tendsto.comp he) (hh.mono fun _ h => h.2.2 v)

theorem Placed.restricted_metric (H : D.Placed i x c) (O : Restriction S R i)
    (hψ : D.FaceMap c i ψ) : ∀ᶠ z in 𝓝 D.p, D.A.t z = 0 → ∀ v w,
      D.G z v w = d.metric.inner (ψ z) (axes c v (ψ z)) (axes c w (ψ z)) := by
  have ha := eventually_nhdsWithin_iff.mp (H.near_restricted O)
  filter_upwards [hψ,eventually_eventually_nhds.mpr ha,D.g_reg,
    eventually_eventually_nhds.mpr D.on_side] with z hz hj hg hs ht
  obtain ⟨hc,he⟩ := hz ht
  intro v w
  have : (𝓝[D.side] z).NeBot := frequently_iff_neBot.mp (D.A.approach ht)
  have h : ContinuousAt (fun y => D.G y v w) z :=
    (hg.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  apply tendsto_nhds_unique_of_eventuallyEq h.continuousWithinAt.tendsto
    (((hc.tensor_cont d v w).1.tendsto).comp he)
  filter_upwards [eventually_nhdsWithin_iff.mpr hj,eventually_nhdsWithin_iff.mpr hs]
    with y hy hh
  rw [hh.1.2.2.2.2,O.first,hy,hy]
  rfl

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
