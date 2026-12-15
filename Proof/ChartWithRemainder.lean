module
public import SignedChartRemainder
import all Freezing.FromValues
import all Freezing.Axis
import all ProofAffine.GradientAffine

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Metric Set TopologicalSpace CompactFlatHessian NormedSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans SmoothCoordinateChart CoupledWarp
open scoped Topology ContDiff ENNReal Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def BudgetedChartRemainder (center : SpatialPoint) (r : ℝ) (d : SpatialPoint)
    (w χ s : SpatialPoint → ℝ) (ε S L : ℝ) : Prop :=
    let c := ((2*Real.pi)^2 : ℝ)⁻¹
    let Q : Opens SpatialPoint := ⟨ball center r,isOpen_ball⟩
    ∃ (q correction : SpatialPoint → ℝ) (first : Fin 3 → SpatialPoint → ℝ)
      (second : Fin 3 → SpatialPoint → SpatialPoint →L[ℝ] ℝ),
      q = (fun x => w x - c*correction x) ∧ Continuous correction ∧ ContinuousOn q Q ∧
      (∀ x, |correction x|≤ε) ∧ (∀ x, |q x - w x| ≤ c*ε) ∧
      EllipticPdes.HasWeakFDerivOn Q q (gradCLM first) volume ∧
      (∀ j, EllipticPdes.HasWeakFDerivOn Q (first j) (second j) volume) ∧
      (∀ j, MemLp (first j) 2 (volume.restrict (Q : Set SpatialPoint))) ∧
      (∀ j i, MemLp (fun x => second j x (EuclideanSpace.single i 1)) 2
        (volume.restrict (Q : Set SpatialPoint))) ∧
      (∃ graph : H1amb (Q : Set SpatialPoint), graph ∈ W12 (Q : Set SpatialPoint) ∧
        ((graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (Q : Set SpatialPoint)] q) ∧
        (∀ j, (graph j.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict (Q : Set SpatialPoint)] first j) ∧
          (∀ j : Fin 3, ‖graph j.succ‖ ≤ L) ∧ ‖vectorOfClasses (fun j => graph j.succ)‖ ≤ 2*L) ∧
      (∀ᵐ x ∂volume.restrict (Q : Set SpatialPoint),
        -(∑ i, ∑ j, axialPrincipalMatrix (χ x) d i j * second j x (EuclideanSpace.single i 1)) =
          s x + correction x) ∧
      (∀ x ∈ Q, |s x + correction x| ≤ S + ε)

/-- The gradient budget and approximation tolerance are common to every
chart in the family and are obtained before any chart data are supplied. -/
theorem local_chart_budgeted_signed_remainder (center : SpatialPoint) {r R ℓ S : ℝ}
    (hr : 0 ≤ r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) {ε : ℝ} (hε : 0<ε) :
    ∃ L ≥ (0:ℝ), ∃ tolerance > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 1/2 ≤ ‖p‖ → 0<σ → 0≤e → e≤ℓ/54 → e≤tolerance → σ≤tolerance →
      let O := closedBall center R
      let I := closedBall center r
      let χ := axialCoefficient c data scale hs Z f
      let w := normalizedAffineError f p b σ
      let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
      let B := fun y => axialPrincipalMatrix (χ y) (normalize v)
      let s := fun y => σ⁻¹*ordinarySource c data scale τ a hs Z f K y
      let res := fun y => principalValue B w y-s y
      (∀ y ∈ O, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ e) →
      (∀ y ∈ O, ℓ ≤ χ y) → (∀ y ∈ O, |f y-(p y+b)| ≤ σ) →
      (∀ y ∈ O, |s y| ≤ S) →
      (∀ y ∈ O, FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) →
      BudgetedChartRemainder center r (normalize v) w χ s ε S L := by
  obtain ⟨_,_,D,hD,hfreeze⟩ := local_chart_freezing_from_values (M:=M) center hr hrR hℓ hℓ₁ hS
  obtain ⟨t,ht,hcor⟩ := local_chart_small_real_weak_jet_correction (M:=M) center hr hrR hℓ hℓ₁ hS hε
  let L := Real.sqrt D + ((2*Real.pi)^2 : ℝ)⁻¹ * ((2*Real.pi)*ε)
  refine ⟨L,by dsimp [L]; positivity,t,ht,?_⟩
  intro c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ het hσt
    O I χ w v B s res hmetric hlow hflat hsBd htrace
  have hcorr := hcor c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ het hσt
    hmetric hlow hflat hsBd htrace
  have hgrad := (hfreeze c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ
    hmetric hlow hflat hsBd htrace).2.1
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hw : ContDiffOn ℝ 2 w U := contDiffOn_const.mul (hf.sub (p.contDiff.contDiffOn.add contDiffOn_const))
  obtain ⟨q,correction,first,second,hq,hc,hcont,hpt,happrox,hweak,hweak2,hl1,hl2,
    ⟨G,hG,hG0,hGj,hGb⟩,heq,hbound⟩ :=
    RealChartCorrection.signed_remainder ho (hIO.trans hOU) hw (normalize v)
      (fun x hx => hsBd x (hIO (ball_subset_closedBall hx))) hcorr
  exact ⟨q,correction,first,second,hq,hc,hcont,hpt,happrox,hweak,hweak2,hl1,hl2,
    ⟨G,hG,hG0,hGj,hGb D hgrad⟩,heq,hbound⟩

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.local_chart_budgeted_signed_remainder

