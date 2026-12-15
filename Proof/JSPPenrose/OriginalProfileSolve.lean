module

public import JSPPenrose.OriginalProfileFields
public import JSPPenrose.ChosenGeneratorEquation
public import JSPPenrose.C1TruncationJetAtlas

/-! Construction of the signed physical weak solution with the original fields.
The data in the constructor contain coefficient and load estimates only. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph
noncomputable section

open Bundle Manifold MeasureTheory Set Filter IntrinsicFixedProfileSecondMap
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance solveProfileMeasurableSpace : MeasurableSpace M := borel M
local instance solveProfileBorelSpace : BorelSpace M := ⟨rfl⟩

structure OriginalProfileInput (M : Type*) where
  prescribed : M → ℝ
  function : M → ℝ
  scale : ℝ
  hscale : 0 < scale
  homotopy : ℝ
  delta : ℝ
  capillarity : ℝ
  epsilon : ℝ
  penaltySize : ℝ
  sourceWeight : M → ℝ
  penaltyZero : M → ℝ
  penaltyOne : M → ℝ
  boundaryWeight : M → ℝ
  penalty : ℝ → ℝ
  switch : ℝ → ℝ

variable (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
variable (p : OriginalProfileInput M)

local notation "T" => principalTensor data p.prescribed p.function p.scale p.hscale
local notation "W" => conformalWeight data p.prescribed p.function p.scale p.hscale
local notation "S" => scalarLoad data p.prescribed p.function p.scale p.hscale p.homotopy
  p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
local notation "B" => vectorLoad data p.prescribed p.function p.scale p.hscale p.homotopy
local notation "N" => boundaryLoadExtension data p.prescribed p.function p.scale p.hscale
  p.homotopy p.boundaryWeight p.switch

/-- Integrability and ellipticity input sufficient for the original second solve. -/
structure OriginalProfileEstimates (domain : Set M) where
  coefficient : ContinuousIntrinsicWeightedCoefficient data domain
  tensor_eq : coefficient.tensor = T
  weight_eq : coefficient.weight = W
  source_mem : MemLp (domain.indicator (fun x => -S x)) 2 data.volume
  drift_regular : ∀ x ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
    (fun y => TotalSpace.mk' SpatialPoint y (B y)) x
  drift_mem : MemLp (domain.indicator (fun x => data.tangentNorm x (-B x))) 2 data.volume
  boundary_mem : MemLp N 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M))

variable [ConnectedSpace M] [data.volume.InnerRegularCompactLTTop]
variable (hdecay : endChart.HasRequiredDecay data) (hnonempty : endChart.compactSet.Nonempty)
  (radius : ℝ) (hradius : endChart.radius ≤ radius)
local notation "D" => (endChart.outerTail radius)ᶜ
variable (hc : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))

include hdecay hnonempty hradius in
/-- Choose the weak solution by coercivity on the actual truncation. -/
def solveOriginalProfileOnTruncation (e : OriginalProfileEstimates data p (interior D)) :
    ProfileSecondChoice data endChart (interior D) hc (T) (W) (S) (B) (N) := by
  classical
  apply Classical.choice
  let load : ContinuousIntrinsicMixedLoad data (interior D) := {
    bulk := (interior D).indicator (fun x => -S x)
    bulk_memLp := e.source_mem
    drift := fun x => -B x
    drift_continuous := fun x hx => (e.drift_regular x hx).neg_section
    drift_memLp := e.drift_mem }
  let rhs := continuousMixedBoundaryFunctional data endChart hc load (e.boundary_mem.toLp N)
  let result := ContinuousIntrinsicWeightedCoefficient.existsUnique_on_actual_truncation data endChart hdecay hnonempty
    radius hradius hc e.coefficient rhs
  obtain ⟨c,hcpos,hsol,_⟩ := result
  exact hsol.exists.elim fun u hu => ⟨{
      coefficient := e.coefficient, coefficient_tensor := e.tensor_eq, coefficient_weight := e.weight_eq
      load := load, load_bulk := rfl, load_drift := rfl, boundary_memLp := e.boundary_mem
      solution := u, equation := hu, unique := fun v hv => hsol.unique hv hu }⟩

end
end JSPPenrose.ManifoldMixedGraph
