import JSPPenrose.HalfVariations
import JSPPenrose.MixedSelect
import JSPPenrose.MixedRigidity

/-! Selection and conditional exterior rigidity with the generic free levels constructed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


open EmbeddedSurface SchwarzschildGraph
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
    [T2Space T] [CompactSpace T]
    {Y : EmbeddedSurface X T} {ν : Y.UnitNormalField d}
    {σ : T → Bool} {m : ℝ} {p₀ : T}
local notation "S∞" => ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞


variable {I : Type*} [TopologicalSpace I] {t : I}
    {U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)} {N : Multipliers U}


open RestCorrection
open scoped RealInnerProductSpace
variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
    {b : Boost} {a₀ : T → ℝ} {Z₀ : SurfaceVectorField T}

open Separation.Area
variable {X₀ I₀ : Type*} [TopologicalSpace X₀]
  [ChartedSpace (EuclideanHalfSpace 3) X₀] [IsManifold (𝓡∂ 3) ∞ X₀]
  [TopologicalSpace I₀] [CompactSpace I]
  {F₀ : Separation.TraceFamily X₀ I₀} {F : Separation.TraceFamily X I} {V₀ : I₀ → ℝ} {t₀ : I₀}
variable [ConnectedSpace X] [NoncompactSpace X]

variable {Y₁ : T → BoundaryPoint X} {σ₁ : ConnectedComponents (BoundaryPoint X) → HorizonSign}

open Parallel Velocity.Mixed
theorem maximal_from_half [Nonempty I] (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ₁ (ConnectedComponents.mk p)) p = 0)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    {V : I → ℝ} (hv : Continuous V)
    (G : Separation.Area F) (J₀ : Operator X →ₗ[ℝ] I → ℝ)
    (hJ : RegularArea J₀)
    (hn : ∀ f : X → ℝ, InteriorTest f → J₀ (Dust.halfMetric d f) = G.normal f)
    (hen : ∀ (P : Feasible.Potential e d) (u : X → ℝ),
      Scalar e u coulomb → AreaEnvelope P u J₀)
    (hr : HalfInequality.{u}) :
    ∃ t, FreeZero F t ∧ ∀ y, FreeZero F y → V y ≤ V t := by
  let : CompactSpace (BoundaryPoint X) := isCompact_iff_compactSpace.mp d.compact_boundary
  have hcore := hb.mono e.boundary_subset
  obtain ⟨P⟩ := Feasible.potential hd hcore
  obtain ⟨u,hu⟩ := existsCoulomb hd
  let β := restFrame q hq
  have hv₀ := trials σ₁ β J₀ hc hd hi hcore hq hdec hθ hu (hen P u hu)
  have hd₀ := Velocity.Mixed.interior σ₁ β J₀ q.mass P u hd hdec hJ
  have hk := Velocity.Mixed.strict σ₁ β J₀ q.mass P u hd hcore hJ
  have hpos : 0 < q.mass := by
    rw [← (frame_coordinates hq).1]
    exact (restFrame q hq).positive
  have hslice := Dust.slice hdec G P.forcing_smooth.continuous P.forcing_pos hd₀ hn
  exact G.maximal hslice (by rw [kappa]; positivity) (P.strong hd hcore hk)
    (hv₀.forbidden_from_half hq he P.forcing_pos hdec hb hr) hv


theorem mean_from_half [Nonempty T] (hq : ‖q.momentum‖ < q.energy) (hd : e.HasRequiredDecay d)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass ^ 2)
    (B : Faces ν) (A : Feasible.Potential e d)
    (D : Dust.SeamDirections U t ν σ q.mass A.forcing)
    (P : ChargeDirections U t q (restFrame q hq) A.forcing)
    (hH : ∀ p, 0 ≤ ν.meanCurvature p)
    (E : Included F₀ F V₀ t₀ t) (ht : FreeZero F₀ t₀)
    (hmax : ∀ s, FreeZero F₀ s → V₀ s ≤ V₀ t₀)
    (G : Separation.Area F) (J : Operator X → I → ℝ)
    (H : Dust.InteriorDirections U (2 * kappa q.mass) A.forcing J)
    (hz : ∀ L : Operator X, (∀ p, L (Y.map p) = 0) → J L t = 0)
    (hn : ∀ f : X → ℝ, InteriorTest f → J (Dust.halfMetric d f) = G.normal f)
    (hs : A.StrictIn U)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (paths : Feasible.Paths q (restFrame q hq) A.forcing Y₁ σ₁ U)
    (hr : HalfInequality.{u}) :
    ∃ Φ, Patch.Realizes d q.mass Φ := by
  have hm : 0 < q.mass := by
    rw [← (frame_coordinates hq).1]
    exact (restFrame q hq).positive
  have hc : 0 < 2 * kappa q.mass := by rw [kappa]; positivity
  let : Nonempty I := ⟨t⟩
  obtain ⟨p⟩ := ‹Nonempty T›
  have hb : ((𝓡∂ 3).boundary X).Nonempty :=
    ⟨Y.map p,B.cover ▸ (mem_range_self p : Y.map p ∈ Set.range Y.map)⟩
  have hcore : e.compactSet.Nonempty := hb.mono e.boundary_subset
  have hf := paths.forbidden_from_half hq he A.forcing_pos hdec hb hr
  obtain ⟨N⟩ := multiplier (A.strong hd hcore hs) hf
  have Δ := D.compact B H hz
  have h := Dust.slice hdec G A.forcing_smooth.continuous A.forcing_pos H hn
  have hN := selected_balance E ht hmax G h hc N
  obtain ⟨R,hR⟩ := (Δ.tests B hN).regularity A.forcing_smooth A.forcing_pos
  obtain ⟨adj,K⟩ := Δ.adjoint B hN e A.forcing_smooth.continuous hdec hR
  have free := Δ.free B hN adj K e
  have law := free.laws fun x => (adj.active x).2.1
  obtain ⟨b,hb'⟩ := KIDSeam.tests adj.equations law e hm adj.nonnegative hH
  have vars := P.endVariations hN adj A.forcing_smooth (Δ.zeroLaw B hN) hR
  have st := normalize_integrals (show Twist.End e d from ⟨hd,hcore⟩) adj.equations
    adj.nonnegative (vars.pairings hd)
  have hu := adj.equations.positive adj.nonnegative st.lapse_nonzero
  exact stationary_rigidity adj.equations law B.cover hm hu hb' st area


theorem mixed_from_half (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ₁ (ConnectedComponents.mk p)) p = 0)
    (hH : ∀ p, 0 ≤ d.boundaryUnitNormal.meanCurvature p)
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass ^ 2)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (E : Included F₀ F V₀ t₀ t) (ht : FreeZero F₀ t₀)
    (hmax : ∀ s, FreeZero F₀ s → V₀ s ≤ V₀ t₀)
    (G : Separation.Area F) (J₀ : Operator X →ₗ[ℝ] I → ℝ)
    (hJ : RegularArea J₀) (hZ : ZeroOnSeam t J₀) (hT : AtSeam d t J₀)
    (hn : ∀ f : X → ℝ, InteriorTest f → J₀ (Dust.halfMetric d f) = G.normal f)
    (hen : ∀ (P : Feasible.Potential e d) (u : X → ℝ),
      Scalar e u coulomb → AreaEnvelope P u J₀)
    (hr : HalfInequality.{u}) :
    ∃ Φ, Patch.Realizes d q.mass Φ := by
  let : CompactSpace (BoundaryPoint X) := isCompact_iff_compactSpace.mp d.compact_boundary
  let : Nonempty (BoundaryPoint X) := hb.to_subtype
  have hcore := hb.mono e.boundary_subset
  obtain ⟨P⟩ := Feasible.potential hd hcore
  obtain ⟨u,hu⟩ := existsCoulomb hd
  let β := restFrame q hq
  have hv := trials σ₁ β J₀ hc hd hi hcore hq hdec hθ hu (hen P u hu)
  have hd₀ := Velocity.Mixed.interior σ₁ β J₀ q.mass P u hd hdec hJ
  have hs := seam σ₁ β J₀ q.mass P u hd hJ hT
  have hp := charge σ₁ β J₀ P q hu hd hcore hJ hZ
  have hk := Velocity.Mixed.strict σ₁ β J₀ q.mass P u hd hcore hJ
  exact mean_from_half (T:=BoundaryPoint X) hq hd hdec area (Faces.canonical d) P hs hp hH E ht hmax G J₀
    hd₀ hZ hn hk he hv hr


end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
