import JSPPenrose.BrayHalfWeakGraph
import JSPPenrose.CoordinateRepresentativeNeighborhood
import JSPPenrose.ContinuousRepresentativeGluing

/-! Classical scalar representatives of weak solutions on a compact manifold without boundary. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open InteriorSobolevAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Function TopologicalSpace
open scoped Manifold
open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {f g u q s : M → ℝ}

local instance BrayHalfWeakSmoothMeas : MeasurableSpace M := borel M
local instance BrayHalfWeakSmoothBorel : BorelSpace M := ⟨rfl⟩

variable {H : IsCompact (closure (univ : Set M))} {U : IntrinsicH1 D univ H}

theorem WeakEquation.local_smooth (h : WeakEquation D H q s U)
    (hq : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ q) (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ s)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ f : M → ℝ,
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f V ∧
      f =ᵐ[D.volume.restrict V] (IntrinsicH1.valueMap D H U : M → ℝ) := by
  let c := interiorSmoothCoordinateChart x
  let z := c.chart x
  let a := c.metricInCoordinates D
  obtain ⟨r,hr,ht,inv,hi',he,m,hm,hd,G,hg,_,hv,_⟩ :=
    IntrinsicH1.exists_interior_local_coordinate_map D H x (hi x)
  have hw := weak_graph D H c (fun y _ => hi y) z r ht inv hi' (fun _ hy => he _ hy)
    m hm hd G hg hv U h
  have ht' (y) (hy : y ∈ ball z r) := ht (ball_subset_closedBall hy)
  have ho (y : SpatialPoint) : Elliptic.matrixCLM (weightedInverseMetric a y) =
      Real.sqrt (a y).det • coordinatePrincipal a y := by
    simp only [weightedInverseMetric, coordinatePrincipal, Elliptic.matrixCLM, map_smul]
  obtain ⟨f,hf,hf'⟩ := smooth_solution (weightedInverseMetric a)
    (fun y => c.volumeDensity D y * q (c.chart.symm y))
    (fun y => c.volumeDensity D y * s (c.chart.symm y)) z hr
    (fun y hy => weightedInverseMetric_contDiffAt
      (c.metricInCoordinates_contDiffAt D (ht' y hy))
      (c.metricInCoordinates_posDef D (ht' y hy)).det_pos)
    (fun y hy => by
      rw [ho]
      change (Real.sqrt (a y).det • (coordinatePrincipal a y : SpatialPoint →ₗ[ℝ] SpatialPoint)).IsSymmetric
      exact LinearMap.IsSymmetric.smul (by simp)
        (coordinatePrincipal_symmetric (c.metricInCoordinates_posDef D (ht' y hy))))
    (fun y hy v hv' => by
      rw [ho]
      simp only [smul_apply,real_inner_smul_left]
      exact mul_pos (Real.sqrt_pos.mpr (c.metricInCoordinates_posDef D (ht' y hy)).det_pos)
        (coordinatePrincipal_positive (c.metricInCoordinates_posDef D (ht' y hy)) v hv'))
    (fun y hy => (c.volumeDensity_contDiffAt D (ht' y hy)).mul (c.scalar_contDiffAt q hq (ht' y hy)))
    (fun y hy => (c.volumeDensity_contDiffAt D (ht' y hy)).mul (c.scalar_contDiffAt s hs (ht' y hy)))
    (G U) (hg U) hw
  obtain ⟨V,hV,hx,_,hfV,_,heV⟩ := c.exists_intrinsic_neighborhood_of_coordinate_representative D
    (fun y _ => hi y) isOpen_ball (domain := univ) (fun _ _ => mem_univ _)
    (mem_interiorSmoothCoordinateChart_source (hi x)) (mem_ball_self (by positivity : 0 < r/8))
    ∞ le_rfl (IntrinsicH1.valueMap D H U) _ hf (hf'.trans
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith : r/8 ≤ r)) (hv U)))
  exact ⟨V,hV,hx,_,hfV,heV⟩

theorem WeakEquation.smooth [SigmaCompactSpace M] (h : WeakEquation D H q s U)
    (hq : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ q) (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ s)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) :
    ∃ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f ∧
      f =ᵐ[D.volume] (IntrinsicH1.valueMap D H U : M → ℝ) := by
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let : Measure.IsOpenPosMeasure D.volume := D.volume_isOpenPosMeasure
  obtain ⟨f,_,he,hu⟩ :=
    ContinuousRepresentativeGluing.exists_continuous_representative_of_open_local_representatives
      univ (IntrinsicH1.valueMap D H U) (fun p _ => by
        obtain ⟨V,hV,hp,g,hg,ha⟩ := h.local_smooth hq hs hi p
        exact ⟨V,hV,hp,subset_univ _,g,hg.continuousOn,ha⟩)
  rw [Measure.restrict_univ] at he
  refine ⟨f,fun p => ?_,he⟩
  obtain ⟨V,hV,hp,g,hg,ha⟩ := h.local_smooth hq hs hi p
  exact ((hg.congr (hu V hV (subset_univ _) g hg.continuousOn ha)).contMDiffAt
    (hV.mem_nhds hp))

end JSPPenrose.BrayHalf.Spectrum
