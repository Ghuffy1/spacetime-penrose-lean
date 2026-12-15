import JSPPenrose.HorizonRoundConnected
import JSPPenrose.AMRoundLocal
import JSPPenrose.BrayRoundGlobal
import JSPPenrose.PenroseOneEnd

/-!
# The hypothesis for rigidity and the geometry of the equality horizon

Independent marginal signs suffice for the numerical conclusion. The
additional exclusion below rules out a connected, strictly interior enclosing
surface with both expansions zero. Each outermostness convention in
`Penrose.lean` implies this exclusion.

In the positive-mass equality case, angular projection is a diffeomorphism
of the entire boundary onto the unit sphere. The induced metric is round
of radius twice the mass. This also recovers the single-sphere conclusion
of Theorem 1.1 in the accompanying manuscript.
-/

noncomputable section
namespace JSPPenrose
open Manifold FixedProfileJet.ExhaustionData
open FixedProfileJet.ExhaustionData.Robinson
open scoped ContDiff Manifold

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
local notation "I₃" => 𝓡∂ 3
local notation "I₂" => 𝓡 2
local notation "δ₂" => mvfderiv (I := 𝓡 2)

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold I₃ ∞ X]

/-- One global angular parametrization, with the boundary metric written
on tangent vectors in the original manifold. -/
def RoundHorizon (d : SmoothInitialData X) (m : ℝ) (A : X → Kruskal.Space) : Prop :=
  ConnectedSpace (BoundaryPoint X) ∧
  d.surfaceAreaMeasure.real ((I₃).boundary X) = d.minimumSmoothEnclosingArea ∧
  ∃ a : BoundaryPoint X ≃ₘ⟮𝓡 2, 𝓡 2⟯ SpatialUnitSphere,
    (∀ p : BoundaryPoint X, (a p).val = (A p.val).2) ∧
    ∀ (p : BoundaryPoint X) (v w : TangentSpace I₂ p),
      d.metric.inner p.val
        (mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p v)
        (mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p w) =
      (2*m)^2 * inner ℝ
        (δ₂ (fun t : BoundaryPoint X => (a t).val) p v)
        (δ₂ (fun t : BoundaryPoint X => (a t).val) p w)

theorem spacetime_penrose_marginal (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (oneEnd : HasOneEnd X)
    (complete : d.IsComplete) (decay : e.HasRequiredDecay d)
    (integrable : d.HasIntegrableConstraints) (dominant : d.SatisfiesDominantEnergyCondition)
    (marginal : d.HasMarginalBoundary) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ ≤ q.energy ∧
      Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) ≤ q.mass ∧
      (q.mass = Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) →
        ¬ Cuts.DoubleEnclosure d e →
        (q.mass = 0 ∧ ∃ A, Minkowski.Realizes d A) ∨
          ∃ A, Patch.Realizes d q.mass A ∧ RoundHorizon d q.mass A) := by
  refine ⟨e.nonempty_admCharges d decay integrable,fun q => ?_⟩
  rcases ((I₃).boundary X).eq_empty_or_nonempty with he | hb
  · have S : NullEnd.EmptyData d e :=
      ⟨complete,decay,integrable,e.compactSet_nonempty_of_hasOneEnd oneEnd,dominant,he⟩
    have hzero := empty_boundary_radius d he
    unfold penroseAreaRadius at hzero
    rw [hzero]
    exact ⟨S.energy_bound q,invariantMass_nonneg _ _,fun hz _ =>
      Or.inl ⟨hz,Minkowski.realize S hz⟩⟩
  obtain ⟨ht,ha,hr⟩ := (spacetime_penrose_nonempty_or_double d e complete decay
    integrable dominant hb marginal).2 q
  refine ⟨ht.le,ha,fun he hout => Or.inr ?_⟩
  obtain ⟨A,hA⟩ := (hr he).resolve_right hout
  obtain ⟨hc,harea⟩ := Cuts.equality_cut ht decay complete integrable dominant hb marginal hout he
  let : CompactSpace (BoundaryPoint X) := isCompact_iff_compactSpace.mp d.compact_boundary
  obtain ⟨a,h⟩ := Patch.angular_global hA.angular_local
  refine ⟨A,hA,hc,harea,a,?_,hA.angular_diffeomorph_metric a h⟩
  intro p
  rw [h]
  exact hA.angular_val p

end JSPPenrose
