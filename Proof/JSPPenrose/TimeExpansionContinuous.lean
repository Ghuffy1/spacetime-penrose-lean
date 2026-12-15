import JSPPenrose.TimeExpansionJet

/-! Continuity of the time expansion as a function of the metric, first derivatives and momentum at a positive metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {G K : TensorField} {y : SpatialPoint} {s : ℝ}
variable {g P : CovariantTensor} {A B : SpatialIndex → CovariantTensor}

variable {X : Type*} [TopologicalSpace X] {x : X}
    {m w : X → CovariantTensor} {D : X → SpatialIndex → CovariantTensor}

theorem time_kinematic_trace (hm : ContinuousAt m x) (hw : ContinuousAt w x)
    (hi : ContinuousAt (fun z => (m z)⁻¹) x) :
    ContinuousAt (fun z => fullReconstructedTensor (m z) (w z)) x := by
  have ht : ContinuousAt (fun z => fullTensorTrace (m z) (w z)) x := by
    unfold fullTensorTrace
    refine seamJetSum fun i => seamJetSum fun j => ?_
    exact (seamEntry hi i j).mul (seamEntry hw i j)
  unfold fullReconstructedTensor
  exact hw.sub ((ht.div_const 2).smul hm)

theorem time_christoffel_continuity (hi : ContinuousAt (fun z => (m z)⁻¹) x)
    (hd : ContinuousAt D x) :
    ContinuousAt (fun z => timeHessian (m z) (D z)) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (seamChristoffel hi hd 0 i j).neg

theorem time_tangential_continuity (hi : ContinuousAt m x)
    (hk : ContinuousAt w x) {H : X → CovariantTensor} (hh : ContinuousAt H x)
    (hg : (m x).PosDef) :
    ContinuousAt (fun z => tangentialValue (m z) (w z) timeAxis (H z) 0 0) x := by
  exact tangential_limit hi.tendsto
    (tendsto_const_nhds (x := timeAxis)) hk.tendsto hh.tendsto
    tendsto_const_nhds tendsto_const_nhds (covSquare_pos hg timeAxis_ne_zero)

theorem timeExpansion_continuous (s : ℝ)
    (hm : ContinuousAt m x) (hd : ContinuousAt D x) (hw : ContinuousAt w x)
    (hg : (m x).PosDef) :
    ContinuousAt (fun z => timeExpansion s (m z) (D z) (w z)) x := by
  have hi : ContinuousAt (fun z => (m z)⁻¹) x := by
    have h : ContinuousAt Ring.inverse (m x).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hg.det_pos.ne'
    exact (continuousAt_matrix_inv (m x) h).comp hm
  have hk : ContinuousAt (fun z => s • fullReconstructedTensor (m z) (w z)) x :=
    (continuousAt_const (y := s)).smul (time_kinematic_trace hm hw hi)
  exact time_tangential_continuity hi hk (time_christoffel_continuity hi hd) hg.inv

end JSPPenrose.FixedProfileJet.ExhaustionData
