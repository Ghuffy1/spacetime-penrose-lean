module

public import JSPPenrose.SurfaceCurvatureCoordinates

/-!
Metric compatibility makes the surface curvature skew in its final
metric pairing. In dimension two the resulting sectional curvature
equals half of the scalar curvature.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open scoped ContDiff

theorem secondPartial_eq_fderiv_fderiv {function : SurfacePoint → ℝ} {point : SurfacePoint}
    (hsmooth : ContDiffAt ℝ 2 function point) (first second : Fin 2) :
    partialDerivative first (partialDerivative second function) point =
      fderiv ℝ (fderiv ℝ function) point (direction first) (direction second) := by
  have hdiff := (hsmooth.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  unfold partialDerivative
  rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
  simp

theorem secondPartial_comm {function : SurfacePoint → ℝ} {point : SurfacePoint}
    (hsmooth : ContDiffAt ℝ 2 function point) (first second : Fin 2) :
    partialDerivative first (partialDerivative second function) point =
      partialDerivative second (partialDerivative first function) point := by
  rw [secondPartial_eq_fderiv_fderiv hsmooth, secondPartial_eq_fderiv_fderiv hsmooth]
  exact (hsmooth.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact le_rfl)).eq _ _

end

end JSPPenrose.SurfaceCalculus

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Module Set
open scoped BigOperators Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceScalar_secondDerivative_inCoordinates_at
    (center : S) (function : S → ℝ) (first second : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) 2 function
      ((chartAt SurfacePoint center).symm coordinate)) :
    mvfderiv (I := 𝓡 2)
      (fun point => mvfderiv (I := 𝓡 2) function point (surfaceCoordinateVector center second point))
      ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate)) =
      SurfaceCalculus.partialDerivative first
        (SurfaceCalculus.partialDerivative second (function ∘ (chartAt SurfacePoint center).symm))
        coordinate := by
  have hvector := (surfaceCoordinateVector_smoothAt center second
    ((chartAt SurfacePoint center).map_target hcoordinate)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hderivative := hfunction.mvfderiv hvector (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  rw [surfaceCoordinateVector_derivative center first hcoordinate
    (hderivative.mdifferentiableAt (by norm_num))]
  have hnear : ∀ᶠ other in 𝓝 ((chartAt SurfacePoint center).symm coordinate),
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) 2 function other :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hfunction
  have hnearCoordinate := ((chartAt SurfacePoint center).continuousAt_symm hcoordinate).eventually hnear
  have hequal : ((fun point => mvfderiv (I := 𝓡 2) function point
      (surfaceCoordinateVector center second point)) ∘ (chartAt SurfacePoint center).symm)
      =ᶠ[𝓝 coordinate] SurfaceCalculus.partialDerivative second
        (function ∘ (chartAt SurfacePoint center).symm) := by
    filter_upwards [hnearCoordinate, (chartAt SurfacePoint center).open_target.mem_nhds hcoordinate]
      with other hsmooth hother
    exact surfaceCoordinateVector_derivative center second hother
      (hsmooth.mdifferentiableAt (by norm_num))
  exact congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (SurfaceCalculus.direction first))
    (hequal.fderiv_eq (𝕜 := ℝ))

theorem surfaceScalar_coordinate_derivatives_commute
    (center : S) (function : S → ℝ) (first second : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function
      ((chartAt SurfacePoint center).symm coordinate)) :
    mvfderiv (I := 𝓡 2)
      (fun point => mvfderiv (I := 𝓡 2) function point (surfaceCoordinateVector center second point))
      ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate)) =
    mvfderiv (I := 𝓡 2)
      (fun point => mvfderiv (I := 𝓡 2) function point (surfaceCoordinateVector center first point))
      ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate)) := by
  rw [surfaceScalar_secondDerivative_inCoordinates_at center function first second hcoordinate
    (hfunction.of_le (by simp)),
    surfaceScalar_secondDerivative_inCoordinates_at center function second first hcoordinate
      (hfunction.of_le (by simp))]
  apply SurfaceCalculus.secondPartial_comm
  exact ((hfunction.comp coordinate
    ((contMDiffOn_chart_symm (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
      ((chartAt SurfacePoint center).open_target.mem_nhds hcoordinate))).of_le (by simp)).contDiffAt

theorem surfaceMetric_secondDerivative
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (center : S)
    (first second : Fin 2) {point : S} (hpoint : point ∈ (chartAt SurfacePoint center).source)
    {Z W : SurfaceVectorField S}
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞ (fun x => TotalSpace.mk' SurfacePoint x (Z x)) point)
    (hW : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞ (fun x => TotalSpace.mk' SurfacePoint x (W x)) point) :
    mvfderiv (I := 𝓡 2)
      (fun x => mvfderiv (I := 𝓡 2) (fun y => surface.inducedMetric data y (Z y) (W y)) x
        (surfaceCoordinateVector center second x)) point (surfaceCoordinateVector center first point) =
      surface.inducedMetric data point
        (surface.surfaceConnection data
          (fun x => surface.surfaceConnection data Z x (surfaceCoordinateVector center second x))
          point (surfaceCoordinateVector center first point)) (W point) +
      surface.inducedMetric data point
        (surface.surfaceConnection data Z point (surfaceCoordinateVector center second point))
        (surface.surfaceConnection data W point (surfaceCoordinateVector center first point)) +
      surface.inducedMetric data point
        (surface.surfaceConnection data Z point (surfaceCoordinateVector center first point))
        (surface.surfaceConnection data W point (surfaceCoordinateVector center second point)) +
      surface.inducedMetric data point (Z point)
        (surface.surfaceConnection data
          (fun x => surface.surfaceConnection data W x (surfaceCoordinateVector center second x))
          point (surfaceCoordinateVector center first point)) := by
  have hfirst := surfaceCoordinateVector_smoothAt center first hpoint
  have hsecond := surfaceCoordinateVector_smoothAt center second hpoint
  let secondZ : SurfaceVectorField S := fun x =>
    surface.surfaceConnection data Z x (surfaceCoordinateVector center second x)
  let secondW : SurfaceVectorField S := fun x =>
    surface.surfaceConnection data W x (surfaceCoordinateVector center second x)
  have hsecondZ := surface.surfaceConnection_apply_smoothAt data hsecond hZ
  have hsecondW := surface.surfaceConnection_apply_smoothAt data hsecond hW
  have hleft := surface.contMDiffAt_inducedMetric_apply data hsecondZ hW
  have hright := surface.contMDiffAt_inducedMetric_apply data hZ hsecondW
  have hequal : (fun x => mvfderiv (I := 𝓡 2) (fun y => surface.inducedMetric data y (Z y) (W y)) x
      (surfaceCoordinateVector center second x)) =ᶠ[𝓝 point]
    (fun x => surface.inducedMetric data x (secondZ x) (W x) +
      surface.inducedMetric data x (Z x) (secondW x)) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (hZ.of_le (by simp)),
      (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
        (hW.of_le (by simp))] with other hZother hWother
    exact surface.surfaceConnection_metricDerivative data _
      (hZother.mdifferentiableAt (by simp)) (hWother.mdifferentiableAt (by simp))
  have hderivative : mvfderiv (I := 𝓡 2)
      (fun x => mvfderiv (I := 𝓡 2) (fun y => surface.inducedMetric data y (Z y) (W y)) x
        (surfaceCoordinateVector center second x)) point =
      mvfderiv (I := 𝓡 2)
        (fun x => surface.inducedMetric data x (secondZ x) (W x) +
          surface.inducedMetric data x (Z x) (secondW x)) point := by
    ext vector
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
      (fun x => mvfderiv (I := 𝓡 2) (fun y => surface.inducedMetric data y (Z y) (W y)) x
        (surfaceCoordinateVector center second x)) point vector =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
        (fun x => surface.inducedMetric data x (secondZ x) (W x) +
          surface.inducedMetric data x (Z x) (secondW x)) point vector
    exact congrArg (fun derivative => derivative vector)
      (hequal.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)))
  rw [hderivative, mvfderiv_fun_add (hleft.mdifferentiableAt (by simp))
    (hright.mdifferentiableAt (by simp)), ContinuousLinearMap.add_apply,
    surface.surfaceConnection_metricDerivative data _ (hsecondZ.mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp)),
    surface.surfaceConnection_metricDerivative data _ (hZ.mdifferentiableAt (by simp))
      (hsecondW.mdifferentiableAt (by simp))]
  ring

theorem surfaceRiemannTensor_coordinate_skew_pairing
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (center : S)
    (first second : Fin 2) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    (last test : SurfaceTangent ((chartAt SurfacePoint center).symm coordinate)) :
    surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
        (surface.surfaceRiemannTensor data ((chartAt SurfacePoint center).symm coordinate)
          (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate))
          (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate)) last) test +
      surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate) last
        (surface.surfaceRiemannTensor data ((chartAt SurfacePoint center).symm coordinate)
          (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate))
          (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate)) test) = 0 := by
  let point := (chartAt SurfacePoint center).symm coordinate
  let Z : SurfaceVectorField S := extend SurfacePoint last
  let W : SurfaceVectorField S := extend SurfacePoint test
  have hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (Z x)) point := contMDiffAt_extend _ _ _
  have hW : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (W x)) point := contMDiffAt_extend _ _ _
  have hpoint := (chartAt SurfacePoint center).map_target hcoordinate
  have hfirst := surfaceCoordinateVector_smoothAt center first hpoint
  have hsecond := surfaceCoordinateVector_smoothAt center second hpoint
  have hcomm := surfaceScalar_coordinate_derivatives_commute center
    (fun x => surface.inducedMetric data x (Z x) (W x)) first second hcoordinate
    (surface.contMDiffAt_inducedMetric_apply data hZ hW)
  rw [surface.surfaceMetric_secondDerivative data center first second hpoint hZ hW,
    surface.surfaceMetric_secondDerivative data center second first hpoint hZ hW] at hcomm
  have hlast := surface.surfaceRiemannTensor_eq data hfirst hsecond hZ
  have htest := surface.surfaceRiemannTensor_eq data hfirst hsecond hW
  simp only [Z, W, extend_apply_self] at hlast htest
  rw [hlast, htest]
  simp only [surfaceCurvatureOnFields, surfaceCovariantDerivative, Pi.sub_apply,
    surfaceCoordinateVector_commute center first second hpoint, map_zero, sub_zero,
    map_sub, ContinuousLinearMap.sub_apply]
  simp only [Z, W, extend_apply_self] at hcomm
  have hcovariant (X Y : SurfaceVectorField S) :
      surface.surfaceCovariantDerivative data X Y =
        (fun x => surface.surfaceConnection data Y x (X x)) := rfl
  simp only [hcovariant]
  linarith

theorem surfaceRiemannTensor_skew_pairing (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S) (first second last test : SurfaceTangent point) :
    surface.inducedMetric data point (surface.surfaceRiemannTensor data point first second last) test +
      surface.inducedMetric data point last (surface.surfaceRiemannTensor data point first second test) = 0 := by
  let coordinate := (chartAt SurfacePoint point) point
  have hsource : point ∈ (chartAt SurfacePoint point).source := mem_chart_source SurfacePoint point
  have htarget : coordinate ∈ (chartAt SurfacePoint point).target :=
    (chartAt SurfacePoint point).map_source hsource
  let basis := surfaceCoordinateBasis point htarget
  have hinverse : (chartAt SurfacePoint point).symm coordinate = point :=
    (chartAt SurfacePoint point).left_inv hsource
  have hcoordinate (i j : Fin 2) : surface.inducedMetric data point
      (surface.surfaceRiemannTensor data point (basis i) (basis j) last) test +
      surface.inducedMetric data point last
        (surface.surfaceRiemannTensor data point (basis i) (basis j) test) = 0 := by
    have h : ∀ (last test : SurfaceTangent ((chartAt SurfacePoint point).symm coordinate)),
        surface.inducedMetric data ((chartAt SurfacePoint point).symm coordinate)
            (surface.surfaceRiemannTensor data ((chartAt SurfacePoint point).symm coordinate)
              (basis i) (basis j) last) test +
          surface.inducedMetric data ((chartAt SurfacePoint point).symm coordinate) last
            (surface.surfaceRiemannTensor data ((chartAt SurfacePoint point).symm coordinate)
              (basis i) (basis j) test) = 0 := by
      intro last test
      simpa only [surfaceCoordinateVector_eq_basis point htarget, basis] using
        surface.surfaceRiemannTensor_coordinate_skew_pairing data point i j htarget last test
    rw [hinverse] at h
    exact h last test
  have hfirst := (basis.sum_repr first).symm
  have hsecond := (basis.sum_repr second).symm
  rw [hfirst, hsecond]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = (basis.repr second i * basis.repr first j) *
      (surface.inducedMetric data point
          (surface.surfaceRiemannTensor data point (basis j) (basis i) last) test +
        surface.inducedMetric data point last
          (surface.surfaceRiemannTensor data point (basis j) (basis i) test)) := by ring
    _ = 0 := by rw [hcoordinate j i, mul_zero]

theorem gaussCurvature_eq_sectional (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point),
      surface.gaussCurvature data point = surface.inducedMetric data point (basis 0)
        (surface.surfaceRiemannTensor data point (basis 0) (basis 1) (basis 1)) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro basis
  have hscalar := surface.surfaceScalarCurvature_eq_sum data point basis
  simp only [Fin.sum_univ_two, surface.surfaceRiemannTensor_self data, map_zero,
    zero_add, add_zero] at hscalar
  have hskew := surface.surfaceRiemannTensor_skew_pairing data point
    (basis 0) (basis 1) (basis 0) (basis 1)
  rw [surface.inducedMetric_symmetric data point
    (surface.surfaceRiemannTensor data point (basis 0) (basis 1) (basis 0)) (basis 1)] at hskew
  rw [surface.surfaceRiemannTensor_swap data point (basis 0) (basis 1) (basis 0), map_neg] at hscalar
  unfold gaussCurvature
  linarith

end

end JSPPenrose.EmbeddedSurface
