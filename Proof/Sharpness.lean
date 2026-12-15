import JSPPenrose.SchwarzExampleSharp
import JSPPenrose.BrayExampleUpper

/-!
# Sharpness and the scope of rigidity

The connected example has nonempty boundary. The second example adds
a disjoint compact flat three-torus and still has one end. Its compact
component prevents any realization of all the data in Kruskal spacetime.
-/

noncomputable section
namespace JSPPenrose
open Manifold FixedProfileJet.ExhaustionData
open FixedProfileJet.ExhaustionData.SchwarzExample
open scoped ContDiff Manifold

/-- A connected, one-ended equality example with nonzero invariant mass. -/
theorem spacetime_penrose_sharp :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : IsManifold (𝓡∂ 3) ∞ X)
      (d : SmoothInitialData X) (e : AsymptoticEnd X)
      (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)),
      HasOneEnd X ∧ ((𝓡∂ 3).boundary X).Nonempty ∧
      d.IsComplete ∧ e.HasRequiredDecay d ∧ d.HasIntegrableConstraints ∧
      d.SatisfiesDominantEnergyCondition ∧ d.HasMarginalBoundary ∧
      d.HasOutermostBoundary ∧ d.HasUniformOutermostBoundary ∧
      (∀ p, d.secondFundamentalForm p = 0) ∧
      (∀ p, d.intrinsicEnergyDensity p = 0 ∧ d.intrinsicMomentumNorm p = 0) ∧
      q.energy = 2 ∧ q.momentum = 0 ∧ q.mass = 2 ∧
      d.minimumSmoothEnclosingArea = 64 * Real.pi ∧
      q.mass = Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) ∧
      ∃ A, Robinson.Patch.Realizes d q.mass A := by
  obtain ⟨X,t,h₂,hconn,c,s,B,_,hend⟩ := Solid.scope
  obtain ⟨q,he,hp⟩ := B.charges
  refine ⟨X,t,h₂,hconn,c,s,B.d,B.e,q,hend,B.horizon,B.complete,B.decay,B.integrable,
    B.dominant,B.marginal,B.outermost,B.outermost.uniform,B.K,
    fun p => ⟨B.mu p,B.j p⟩,he,hp,(B.mass_two q).2.2,?_⟩
  exact B.sharp q

/-- A necessary condition for a spacelike immersion in *any* part of the
Kruskal extension. The two real coordinates are null, the angular coordinate
lies on the unit two-sphere, and the pulled-back quadratic form is positive
on nonzero vectors. Even its two scalar coefficients may be chosen freely. -/
def AdmitsSpacelikeDoubleNullMap (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] : Prop :=
  ∃ A : X → (ℝ × ℝ) × SpatialPoint, ∀ p ∈ (𝓡∂ 3).interior X,
    MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, (ℝ × ℝ) × SpatialPoint) A p ∧
    ‖(A p).2‖ = 1 ∧ ∃ b r : ℝ, ∀ v : SpatialTangent p, v ≠ 0 →
      let w := mvfderiv (I := 𝓡∂ 3) A p v
      0 < -b * w.1.1 * w.1.2 + r^2 * ‖w.2‖^2

/-- Dropping connectedness permits equality without a realization. The
extra compact component is disjoint from both the end and the horizon. -/
theorem spacetime_penrose_disconnected :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : IsManifold (𝓡∂ 3) ∞ X)
      (d : SmoothInitialData X) (e : AsymptoticEnd X)
      (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)),
      HasOneEnd X ∧ ((𝓡∂ 3).boundary X).Nonempty ∧
      d.IsComplete ∧ e.HasRequiredDecay d ∧ d.HasIntegrableConstraints ∧
      d.SatisfiesDominantEnergyCondition ∧ d.HasMarginalBoundary ∧
      d.HasOutermostBoundary ∧ d.HasUniformOutermostBoundary ∧
      (∀ p, d.secondFundamentalForm p = 0) ∧
      (∀ p, d.intrinsicEnergyDensity p = 0 ∧ d.intrinsicMomentumNorm p = 0) ∧
      q.energy = 2 ∧ q.momentum = 0 ∧ q.mass = 2 ∧
      d.minimumSmoothEnclosingArea = 64 * Real.pi ∧
      q.mass = Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) ∧
      ¬ ConnectedSpace X ∧ ¬ SchwarzschildRealization d q.mass ∧
      ¬ AdmitsSpacelikeDoubleNullMap X := by
  obtain ⟨X,t,h₂,c,s,B,hend,hnot,_,hc,hk⟩ := Joined.scope
  obtain ⟨q,he,hp⟩ := B.charges
  refine ⟨X,t,h₂,c,s,B.d,B.e,q,hend,B.horizon,B.complete,B.decay,B.integrable,
    B.dominant,B.marginal,B.outermost,B.outermost.uniform,B.K,
    fun p => ⟨B.mu p,B.j p⟩,he,hp,(B.mass_two q).2.2,?_⟩
  have heq : q.mass = penroseAreaRadius B.d.minimumSmoothEnclosingArea := by
    rw [B.area_eq,Base.radius_eq,(B.mass_two q).2.2]
  refine ⟨B.area_eq,heq,hnot,fun h => B.obstruction hc.nonempty q ⟨heq.ge,fun _ => h⟩,?_⟩
  rintro ⟨A,hA⟩
  have hi : B.Cᶜ ⊆ (𝓡∂ 3).interior X := by
    intro p hp
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p).mpr fun h =>
      hp ((B.onBoundary p).mp h).1
  exact NullRank.no_compact_spacelike hk B.clopen.isClosed.isOpen_compl hc.nonempty hi
    (A:=A) (fun p hp => (hA p (hi hp)).1) (fun p hp => (hA p (hi hp)).2.1)
    (fun p hp => (hA p (hi hp)).2.2)

end JSPPenrose
