module

public import JSPPenrose.DeGiorgiScaling

/-!
Addition of a constant and scalar multiplication of a local W12 graph
preserve its weak equation, with the forcing multiplied by the scalar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

def constantGraph [IsFiniteMeasure (volume.restrict region)] (constant : ℝ) : H1amb region :=
  WithLp.toLp 2 (Fin.cons ((memLp_const constant).toLp (fun _ => constant)) (fun _ => 0))

theorem constantGraph_mem_W12 (hregion : IsOpen region)
    [IsFiniteMeasure (volume.restrict region)] (constant : ℝ) :
    constantGraph (region := region) constant ∈ W12 region := by
  have hfrechet : EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩ (fun _ => constant)
      (0 : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ) := by
    simpa only [fderiv_fun_const] using
      (EllipticPdes.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨region, hregion⟩)
        (u := fun _ : EuclideanSpace ℝ (Fin dimension) => constant) contDiffOn_const)
  have hweak : HasWeakGradOn region (fun _ => constant) (fun _ _ => 0) := by
    apply (hasWeakGradOn_iff_hasWeakFDerivOn hregion (locallyIntegrableOn_const constant)
      (fun _ => locallyIntegrableOn_const (0 : ℝ))).mpr
    have hzero : gradCLM (fun _ : Fin dimension => fun _ : EuclideanSpace ℝ (Fin dimension) => (0 : ℝ)) =
        (0 : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ) := by
      funext point
      simp only [gradCLM, zero_smul, Finset.sum_const_zero, Pi.zero_apply]
    rw [hzero]
    exact hfrechet
  have hnew := EllipticPdes.Extension.mem_W12_of_hasWeakGradOn
    (memLp_const constant) (fun _ => MemLp.zero) hweak
  simpa only [constantGraph, MemLp.toLp_zero] using hnew

theorem constantGraph_zero_ae [IsFiniteMeasure (volume.restrict region)] (constant : ℝ) :
    (constantGraph (region := region) constant 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] fun _ => constant :=
  (memLp_const constant).coeFn_toLp

theorem constantGraph_successor [IsFiniteMeasure (volume.restrict region)]
    (constant : ℝ) (index : Fin dimension) : constantGraph (region := region) constant index.succ = 0 := rfl

def affineGraph [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (scalar constant : ℝ) : H1amb region :=
  scalar • graph + constantGraph constant

theorem affineGraph_mem_W12 (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    {graph : H1amb region} (hgraph : graph ∈ W12 region) (scalar constant : ℝ) :
    affineGraph graph scalar constant ∈ W12 region :=
  (W12 region).add_mem ((W12 region).smul_mem _ hgraph) (constantGraph_mem_W12 hregion constant)

theorem affineGraph_zero_ae [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (scalar constant : ℝ) :
    (affineGraph graph scalar constant 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] fun point => scalar * graph 0 point + constant := by
  filter_upwards [Lp.coeFn_add (scalar • graph 0) (constantGraph constant 0),
    Lp.coeFn_smul scalar (graph 0), constantGraph_zero_ae (region := region) constant]
    with point hadd hscale hconstant
  change ((scalar • graph 0 + constantGraph constant 0 : L2D region) :
    EuclideanSpace ℝ (Fin dimension) → ℝ) point = _
  rw [hadd, Pi.add_apply, hscale, Pi.smul_apply, smul_eq_mul, hconstant]

theorem affineGraph_successor [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (scalar constant : ℝ) (index : Fin dimension) :
    affineGraph graph scalar constant index.succ = scalar • graph index.succ := by
  change scalar • graph index.succ + 0 = _
  exact add_zero _

theorem affine_graph_weak_equation [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0)
    (scalar constant : ℝ) :
    ((scalar • flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
      =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => affineGraph graph scalar constant index.succ) point) -
        (scalar • forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region)) point) ∧
    (∀ test : H01 region,
      inner ℝ (scalar • flux) (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0) := by
  simpa only [affineGraph_successor, PiLp.smul_apply] using
    DeGiorgi.scaled_weak_equation graph coefficient flux forcing hflux hweak scalar

end

end JSPPenrose.NonlinearEvans
