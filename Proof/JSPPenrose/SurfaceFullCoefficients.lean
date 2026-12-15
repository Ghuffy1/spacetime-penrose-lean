import JSPPenrose.SurfaceFullWeakPDE
import EllipticPdes.Regularity.Local.HigherInterior

/-!
All coefficients of the actual surface drift equation extend to smooth
bounded coefficients on the whole coordinate plane. Their derivative
bounds supply every finite-order regularity bundle.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem exists_surface_scalar_extension (function : SurfacePoint → ℝ)
    (compact domain : Set SurfacePoint) (hcompact : IsCompact compact)
    (hopen : IsOpen domain) (hsubset : compact ⊆ domain)
    (hsmooth : ∀ point ∈ domain, ContDiffAt ℝ ∞ function point) :
    ∃ (extension : SurfacePoint → ℝ) (bounds : ℕ → ℝ),
      ContDiff ℝ ∞ extension ∧ HasCompactSupport extension ∧
      EqOn extension function compact ∧ (∀ order, 0 ≤ bounds order) ∧
      ∀ order point, ‖iteratedFDeriv ℝ order extension point‖ ≤ bounds order := by
  obtain ⟨cutoff, hcutoff, hsupport, hsupportDomain, hone, _⟩ :=
    exists_surface_smooth_cutoff hcompact hopen hsubset
  let extension := fun point => cutoff point * function point
  have hextension : ContDiff ℝ ∞ extension := by
    rw [contDiff_iff_contDiffAt]
    intro point
    by_cases hpoint : point ∈ tsupport cutoff
    · exact hcutoff.contDiffAt.mul (hsmooth point (hsupportDomain hpoint))
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp hpoint
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SurfacePoint => (0 : ℝ)) point).congr_of_eventuallyEq
      filter_upwards [hzero] with other hother
      change cutoff other * function other = 0
      rw [hother, Pi.zero_apply, zero_mul]
  have hextensionSupport : HasCompactSupport extension := hsupport.mul_right
  have hbounds : ∀ order : ℕ, ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ point, ‖iteratedFDeriv ℝ order extension point‖ ≤ bound := by
    intro order
    obtain ⟨bound, hnonnegative, hbound⟩ := hextensionSupport.exists_bound_iteratedFDeriv hextension order
    exact ⟨bound, hnonnegative, fun point => hbound order le_rfl point⟩
  choose bounds hnonnegative hbound using hbounds
  refine ⟨extension, bounds, hextension, hextensionSupport, ?_, hnonnegative, hbound⟩
  intro point hpoint
  change cutoff point * function point = function point
  rw [hone point hpoint, one_mul]

set_option backward.isDefEq.respectTransparency true in
def surfaceMatrix_isCkCoeff (principal : EllipticCoeff 2) (coefficient : MetricField)
    (hequal : principal.a = coefficient) (hsmooth : ContDiff ℝ ∞ coefficient)
    (bounds : ℕ → ℝ) (hnonnegative : ∀ order, 0 ≤ bounds order)
    (hbound : ∀ order point, ‖iteratedFDeriv ℝ order coefficient point‖ ≤ bounds order)
    (order : ℕ) : IsCkCoeff principal order :=
  set_option backward.isDefEq.respectTransparency false in by
    refine ⟨?_, bounds, hnonnegative, ?_⟩
    · intro row column
      rw [hequal]
      exact ((entryMap row column).contDiff.comp hsmooth).of_le (by simp)
    · intro row column derivativeOrder _hpositive _hle point
      rw [hequal]
      apply ContinuousMultilinearMap.opNorm_le_bound (hnonnegative derivativeOrder)
      intro directions
      have hevaluation := congrArg (fun derivative => derivative directions)
        ((entryMap row column).iteratedFDeriv_comp_left (hsmooth.contDiffAt (x:=point))
          (by simp : (derivativeOrder : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ derivativeOrder (fun other => coefficient other row column)
        point directions = (iteratedFDeriv ℝ derivativeOrder coefficient point directions) row column at hevaluation
      rw [hevaluation]
      exact (Matrix.norm_apply_le_norm _).trans
        (((iteratedFDeriv ℝ derivativeOrder coefficient point).le_opNorm directions).trans
          (mul_le_mul_of_nonneg_right (hbound derivativeOrder point) (by positivity)))

def fullOpWithSurfaceLower (principal : FullEllipticOp 2)
    (drift : Fin 2 → SurfacePoint → ℝ) (zeroth : SurfacePoint → ℝ)
    (hdrift : ∀ i, ContDiff ℝ ∞ (drift i)) (hzeroth : ContDiff ℝ ∞ zeroth)
    (driftBounds : Fin 2 → ℕ → ℝ) (zerothBounds : ℕ → ℝ)
    (hdbNonnegative : ∀ i order, 0 ≤ driftBounds i order)
    (hzbNonnegative : ∀ order, 0 ≤ zerothBounds order)
    (hdb : ∀ i order point, ‖iteratedFDeriv ℝ order (drift i) point‖ ≤ driftBounds i order)
    (hzb : ∀ order point, ‖iteratedFDeriv ℝ order zeroth point‖ ≤ zerothBounds order) :
    FullEllipticOp 2 where
  toEllipticCoeff := principal.toEllipticCoeff
  b point i := drift i point
  c := zeroth
  Bsup := ∑ i, driftBounds i 0
  Csup := zerothBounds 0
  Bsup_nonneg := Finset.sum_nonneg (fun i _ => hdbNonnegative i 0)
  Csup_nonneg := hzbNonnegative 0
  b_meas i := (hdrift i).continuous.measurable
  c_meas := hzeroth.continuous.measurable
  b_bdd i := Eventually.of_forall fun point => by
    have hpoint : |drift i point| ≤ driftBounds i 0 := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hdb i 0 point
    exact hpoint.trans (Finset.single_le_sum (fun j _ => hdbNonnegative j 0) (Finset.mem_univ i))
  c_bdd := Eventually.of_forall fun point => by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hzb 0 point

def surfaceLower_isWkInfty (principal : FullEllipticOp 2)
    (drift : Fin 2 → SurfacePoint → ℝ) (zeroth : SurfacePoint → ℝ)
    (hdrift : ∀ i, ContDiff ℝ ∞ (drift i)) (hzeroth : ContDiff ℝ ∞ zeroth)
    (driftBounds : Fin 2 → ℕ → ℝ) (zerothBounds : ℕ → ℝ)
    (hdbNonnegative : ∀ i order, 0 ≤ driftBounds i order)
    (hzbNonnegative : ∀ order, 0 ≤ zerothBounds order)
    (hdb : ∀ i order point, ‖iteratedFDeriv ℝ order (drift i) point‖ ≤ driftBounds i order)
    (hzb : ∀ order point, ‖iteratedFDeriv ℝ order zeroth point‖ ≤ zerothBounds order)
    (order : ℕ) :
    IsWkInftyLower (fullOpWithSurfaceLower principal drift zeroth hdrift hzeroth driftBounds zerothBounds
      hdbNonnegative hzbNonnegative hdb hzb) order :=
  IsWkInftyLower.ofBundles
    (fun i => IsWkInfty.ofContDiff ((hdrift i).of_le (by simp)) (hdbNonnegative i)
      (fun derivativeOrder _ point => hdb i derivativeOrder point))
    (IsWkInfty.ofContDiff (hzeroth.of_le (by simp)) hzbNonnegative
      (fun derivativeOrder _ point => hzb derivativeOrder point))

end

end JSPPenrose.SurfaceCalculus

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

omit [T2Space M] [T2Space S] in
theorem exists_surface_full_coefficient_extension (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (compact : Set SurfacePoint)
    (hcompact : IsCompact compact) (hnonempty : compact.Nonempty)
    (htarget : compact ⊆ (extChartAt (𝓡 2) center).target)
    (potential : S → ℝ) (hpotential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) (shift : ℝ) :
    ∃ operator : FullEllipticOp 2,
      (∀ point ∈ compact, operator.a point =
        SurfaceCalculus.weightedInverseMetric (surface.surfaceChartMetric data center) point) ∧
      (∀ point ∈ compact, ∀ i, operator.b point i =
        SurfaceEnergy.coordinateDriftCoefficient surface data center field point i) ∧
      (∀ point ∈ compact, operator.c point =
        SurfaceEnergy.coordinateZerothCoefficient surface data center potential field shift point) ∧
      (∀ order, Nonempty (IsCkCoeff operator.toEllipticCoeff order)) ∧
      ∀ order, Nonempty (IsWkInftyLower operator order) := by
  obtain ⟨coefficient, neighborhood, ellipticity, bounds, hcoefficient, _hsupport,
    _hneighborhoodOpen, hneighborhood, _hneighborhoodCompact, _hneighborhoodTarget,
    hcoefficientEqual, helliptic, hbounds, hbound⟩ :=
    surface.exists_surfaceChart_elliptic_extension data center compact hcompact hnonempty htarget
  let principal := SurfaceCalculus.fullOpOfSurfaceMatrix coefficient hcoefficient ellipticity
    helliptic bounds hbounds hbound
  have hzerothSmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (SurfaceEnergy.driftZerothCoefficient surface data potential field) := by
    apply (hpotential.add (fun point => surface.surfaceDivergence_smoothAt data
      (hfield.contMDiffAt (x := point)))).sub
    exact fun point => surface.contMDiffAt_inducedMetric_apply data hfield.contMDiffAt hfield.contMDiffAt
  have hdrift (i : Fin 2) : ∀ point ∈ (extChartAt (𝓡 2) center).target,
      ContDiffAt ℝ ∞ (fun other => SurfaceEnergy.coordinateDriftCoefficient surface data center field other i) point := by
    intro point hpoint
    have htarget' : point ∈ (chartAt SurfacePoint center).target := by
      rwa [surfaceChart_target_eq center] at hpoint
    exact (contDiffAt_const.mul (surface.chartAreaDensity_contDiffAt data center hpoint)).mul
      ((EuclideanSpace.proj i : SurfacePoint →L[ℝ] ℝ).contDiff.contDiffAt.comp point
        (surface.surfaceDriftInCoordinates_contDiffAt data center field hfield htarget'))
  have hzeroth : ∀ point ∈ (extChartAt (𝓡 2) center).target,
      ContDiffAt ℝ ∞ (SurfaceEnergy.coordinateZerothCoefficient surface data center potential field shift) point := by
    intro point hpoint
    have hinverse := (contMDiffOn_extChartAt_symm (I:=𝓡 2) (n:=∞) center).contMDiffAt
      ((isOpen_extChartAt_target center).mem_nhds hpoint)
    exact (surface.chartAreaDensity_contDiffAt data center hpoint).mul
      ((hzerothSmooth.contMDiffAt.comp point hinverse).contDiffAt.add contDiffAt_const)
  have hexistsDrift (i : Fin 2) := SurfaceCalculus.exists_surface_scalar_extension
    (fun point => SurfaceEnergy.coordinateDriftCoefficient surface data center field point i)
    compact (extChartAt (𝓡 2) center).target hcompact (isOpen_extChartAt_target center) htarget (hdrift i)
  choose drift driftBounds hdriftSmooth hdriftSupport hdriftEqual hdbNonnegative hdb using hexistsDrift
  obtain ⟨zeroth, zerothBounds, hzerothSmoothExtension, _hzerothSupport, hzerothEqual, hzbNonnegative, hzb⟩ :=
    SurfaceCalculus.exists_surface_scalar_extension
      (SurfaceEnergy.coordinateZerothCoefficient surface data center potential field shift)
      compact (extChartAt (𝓡 2) center).target hcompact (isOpen_extChartAt_target center) htarget hzeroth
  let operator := SurfaceCalculus.fullOpWithSurfaceLower principal drift zeroth hdriftSmooth
    hzerothSmoothExtension driftBounds zerothBounds hdbNonnegative hzbNonnegative hdb hzb
  refine ⟨operator, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun point hpoint => hcoefficientEqual (hneighborhood hpoint)
  · exact fun point hpoint i => hdriftEqual i hpoint
  · exact fun point hpoint => hzerothEqual hpoint
  · intro order
    exact ⟨SurfaceCalculus.surfaceMatrix_isCkCoeff operator.toEllipticCoeff coefficient rfl hcoefficient
      bounds hbounds hbound order⟩
  · intro order
    exact ⟨SurfaceCalculus.surfaceLower_isWkInfty principal drift zeroth hdriftSmooth hzerothSmoothExtension
      driftBounds zerothBounds hdbNonnegative hzbNonnegative hdb hzb order⟩

end

end JSPPenrose.EmbeddedSurface
