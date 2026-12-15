import JSPPenrose.SeamJetEntries

/-! Continuity of scalar curvature and the full tensor contractions at nondegenerate metric jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
namespace JSPPenrose.CollarCoordinates
open Matrix Filter Set Metric
open scoped Matrix.Norms.Elementwise
open scoped Topology ContDiff


variable {X : Type*} [TopologicalSpace X] {x : X}
    {g T : X → CovariantTensor}
    {F H : X → SpatialIndex → CovariantTensor}
    {A : X → SpatialIndex → SpatialIndex → CovariantTensor}


theorem seamRicci (hi : ContinuousAt (fun t => (g t)⁻¹) x)
    (hf : ContinuousAt F x) (ha : ContinuousAt A x) (i j : SpatialIndex) :
    ContinuousAt (fun t => metricRicciJet (g t) (F t) (A t) i j) x := by
  have hleft : ContinuousAt (fun t => ∑ k,
      (metricChristoffelDerivativeJet (g t) (F t) (A t) k k i j -
       metricChristoffelDerivativeJet (g t) (F t) (A t) j k i k)) x := by
    refine seamJetSum (fun k => ?_)
    exact (seamChristoffelChange hi hf ha k k i j).sub
      (seamChristoffelChange hi hf ha j k i k)
  have hright : ContinuousAt (fun t => ∑ k, ∑ l,
      (metricChristoffelJet (g t) (F t) k k l * metricChristoffelJet (g t) (F t) l i j -
       metricChristoffelJet (g t) (F t) k j l * metricChristoffelJet (g t) (F t) l i k)) x := by
    refine seamJetSum (fun k => ?_)
    refine seamJetSum (fun l => ?_)
    exact ((seamChristoffel hi hf k k l).mul (seamChristoffel hi hf l i j)).sub
      ((seamChristoffel hi hf k j l).mul (seamChristoffel hi hf l i k))
  exact hleft.add hright

theorem seamScalar (hi : ContinuousAt (fun t => (g t)⁻¹) x)
    (hf : ContinuousAt F x) (ha : ContinuousAt A x) :
    ContinuousAt (fun t => metricScalarCurvatureJet (g t) (F t) (A t)) x := by
  unfold metricScalarCurvatureJet
  refine seamJetSum (fun i => ?_)
  refine seamJetSum (fun j => ?_)
  exact (seamEntry hi i j).mul (seamRicci hi hf ha i j)

theorem seamTrace (hi : ContinuousAt (fun t => (g t)⁻¹) x) (ht : ContinuousAt T x) :
    ContinuousAt (fun t => fullTensorTrace (g t) (T t)) x := by
  unfold fullTensorTrace
  refine seamJetSum (fun i => ?_)
  refine seamJetSum (fun j => ?_)
  exact (seamEntry hi i j).mul (seamEntry ht i j)

theorem seamNorm (hi : ContinuousAt (fun t => (g t)⁻¹) x) (ht : ContinuousAt T x) :
    ContinuousAt (fun t => fullTensorNormSquare (g t) (T t)) x := by
  unfold fullTensorNormSquare
  refine seamJetSum (fun i => ?_)
  refine seamJetSum (fun j => ?_)
  refine seamJetSum (fun k => ?_)
  refine seamJetSum (fun l => ?_)
  exact (((seamEntry hi i k).mul (seamEntry hi j l)).mul (seamEntry ht i j)).mul
    (seamEntry ht k l)

theorem seamTransport (hi : ContinuousAt (fun t => (g t)⁻¹) x)
    (hf : ContinuousAt F x) (ht : ContinuousAt T x) (i j k : SpatialIndex) :
    ContinuousAt (fun t => ∑ l, metricChristoffelJet (g t) (F t) l i j * T t l k) x := by
  refine seamJetSum (fun l => ?_)
  exact (seamChristoffel hi hf l i j).mul (seamEntry ht l k)

theorem seamTransportRight (hi : ContinuousAt (fun t => (g t)⁻¹) x)
    (hf : ContinuousAt F x) (ht : ContinuousAt T x) (i j k : SpatialIndex) :
    ContinuousAt (fun t => ∑ l, metricChristoffelJet (g t) (F t) l i k * T t j l) x := by
  refine seamJetSum (fun l => ?_)
  exact (seamChristoffel hi hf l i k).mul (seamEntry ht j l)

theorem seamDivergence (hi : ContinuousAt (fun t => (g t)⁻¹) x)
    (hf : ContinuousAt F x) (ht : ContinuousAt T x) (hh : ContinuousAt H x) :
    ContinuousAt (fun t => fullTensorDivergenceJet (g t) (F t) (T t) (H t)) x := by
  apply continuousAt_pi.mpr
  intro k
  unfold fullTensorDivergenceJet
  refine seamJetSum (fun i => ?_)
  refine seamJetSum (fun j => ?_)
  exact (seamEntry hi i j).mul (((seamFirst hh i j k).sub (seamTransport hi hf ht i j k)).sub
    (seamTransportRight hi hf ht i j k))

theorem seamLowerTerms (hi : ContinuousAt (fun t => (g t)⁻¹) x)
    (hf : ContinuousAt F x) (ht : ContinuousAt T x) {v : X → SpatialIndex → ℝ}
    (hv : ContinuousAt v x) :
    ContinuousAt (fun t => fullDivergenceFromPrincipal (g t) (F t) (T t) (v t)) x := by
  apply continuousAt_pi.mpr
  intro k
  have hright : ContinuousAt (fun t => ∑ i, ∑ j, (g t)⁻¹ i j *
      ((∑ l, metricChristoffelJet (g t) (F t) l i j * T t l k) +
       (∑ l, metricChristoffelJet (g t) (F t) l i k * T t j l))) x := by
    refine seamJetSum (fun i => ?_)
    refine seamJetSum (fun j => ?_)
    exact (seamEntry hi i j).mul ((seamTransport hi hf ht i j k).add (seamTransportRight hi hf ht i j k))
  exact ((continuous_apply k).continuousAt.comp hv).sub hright

end JSPPenrose.CollarCoordinates
