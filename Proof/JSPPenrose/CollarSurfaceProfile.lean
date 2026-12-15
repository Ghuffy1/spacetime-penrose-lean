module

public import JSPPenrose.CollarLapseProfile
public import JSPPenrose.CollarLocalHorizontal
public import JSPPenrose.SurfaceLogLapseInterpolation

/-!
The logarithmic lapse family and original tangential coefficient give an
actual locally smooth collar profile in every surface chart. A finite compact
chart cover will turn the local estimates into a common scale threshold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology Interval

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def surfaceCollarProfile (first second initial : S → ℝ) (terminal : ℝ)
    (parameter : ℝ × ℝ) (point : S) : ℝ :=
  logLapseInterpolation first second parameter.1 point *
    (initial point + parameter.2 * (terminal - initial point))

theorem surfaceCollarProfile_joint_smooth (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun pair : (ℝ × ℝ) × S => surfaceCollarProfile first second initial terminal pair.1 pair.2) := by
  have hparameter : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun pair : (ℝ × ℝ) × S => pair.1.1) :=
    contDiff_fst.comp_contMDiff contMDiff_fst
  have hcoefficient : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun pair : (ℝ × ℝ) × S => pair.1.2) :=
    contDiff_snd.comp_contMDiff contMDiff_fst
  have hlapse := (logLapseInterpolation_joint_contMDiff
    hfirst hsecond hfirstPositive hsecondPositive).comp (hparameter.prodMk contMDiff_snd)
  have hbase := hinitial.comp
    (contMDiff_snd : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 2)) (𝓡 2) ∞
      (@Prod.snd (ℝ × ℝ) S))
  exact hlapse.mul (hbase.add (hcoefficient.mul (contMDiff_const.sub hbase)))

theorem surfaceCollarProfile_chart_smooth (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (center : S) (parameter : ℝ × ℝ) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target) :
    ContDiffAt ℝ ∞
      (fun pair : (ℝ × ℝ) × SurfacePoint => surfaceCollarProfile first second initial terminal
        pair.1 ((extChartAt (𝓡 2) center).symm pair.2)) (parameter, coordinate) := by
  have hinverse : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡 2) ∞
      (extChartAt (𝓡 2) center).symm coordinate :=
    (contMDiffOn_extChartAt_symm center).contMDiffAt
      ((isOpen_extChartAt_target center).mem_nhds hcoordinate)
  have hmap : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × SurfacePoint)
      ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 2)) ∞
      (fun pair : (ℝ × ℝ) × SurfacePoint =>
        (pair.1, (extChartAt (𝓡 2) center).symm pair.2)) (parameter, coordinate) := by
    have hleft : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × SurfacePoint) 𝓘(ℝ, ℝ × ℝ) ∞
        (@Prod.fst (ℝ × ℝ) SurfacePoint) (parameter, coordinate) := contDiffAt_fst.contMDiffAt
    have hright := hinverse.comp (parameter, coordinate)
      (contDiffAt_snd : ContDiffAt ℝ ∞ (@Prod.snd (ℝ × ℝ) SurfacePoint)
        (parameter, coordinate)).contMDiffAt
    exact hleft.prodMk hright
  exact ((surfaceCollarProfile_joint_smooth first second initial terminal
    hfirst hsecond hinitial hfirstPositive hsecondPositive).contMDiffAt.comp
      (parameter, coordinate) hmap).contDiffAt

def surfaceHorizontalCollarFactor (first second initial : S → ℝ) (terminal : ℝ)
    (lapseCutoff coefficientCutoff : ℝ → ℝ) (scale time : ℝ) (point : S) : ℝ :=
  (-scale) * ∫ parameter in (0 : ℝ)..time,
    surfaceCollarProfile first second initial terminal
      (lapseCutoff parameter, coefficientCutoff parameter) point

theorem exists_surface_chart_horizontal_C2_bound
    (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (center : S) {coordinates : Set SurfacePoint} (hcompact : IsCompact coordinates)
    (htarget : coordinates ⊆ (extChartAt (𝓡 2) center).target) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ lapseCutoff coefficientCutoff : ℝ → ℝ,
      ContDiff ℝ ∞ lapseCutoff → ContDiff ℝ ∞ coefficientCutoff →
      (∀ time ∈ Icc (0 : ℝ) 1, lapseCutoff time ∈ Icc (0 : ℝ) 1) →
      (∀ time ∈ Icc (0 : ℝ) 1, coefficientCutoff time ∈ Icc (0 : ℝ) 1) →
      ∀ scale : ℝ, 0 ≤ scale → ∀ time ∈ Icc (0 : ℝ) 1, ∀ coordinate ∈ coordinates,
        ‖surfaceHorizontalCollarFactor first second initial terminal
          lapseCutoff coefficientCutoff scale time ((extChartAt (𝓡 2) center).symm coordinate)‖ ≤
            scale * constant ∧
        ‖fderiv ℝ (surfaceHorizontalCollarFactor first second initial terminal
          lapseCutoff coefficientCutoff scale time ∘ (extChartAt (𝓡 2) center).symm) coordinate‖ ≤
            scale * constant ∧
        ‖fderiv ℝ (fderiv ℝ (surfaceHorizontalCollarFactor first second initial terminal
          lapseCutoff coefficientCutoff scale time ∘ (extChartAt (𝓡 2) center).symm)) coordinate‖ ≤
            scale * constant := by
  let profile : (ℝ × ℝ) → SurfacePoint → ℝ := fun parameter coordinate =>
    surfaceCollarProfile first second initial terminal parameter
      ((extChartAt (𝓡 2) center).symm coordinate)
  have hprofile (pair : (ℝ × ℝ) × SurfacePoint)
      (hpair : pair ∈ (univ : Set (ℝ × ℝ)) ×ˢ (extChartAt (𝓡 2) center).target) :
      ContDiffAt ℝ ∞ (Function.uncurry profile) pair :=
    surfaceCollarProfile_chart_smooth first second initial terminal hfirst hsecond hinitial
      hfirstPositive hsecondPositive center pair.1 pair.2 hpair.2
  obtain ⟨constant, hconstant, hbound⟩ :=
    CollarConstraint.exists_uniform_local_horizontal_C2_primitive_bound profile
      (isCompact_Icc.prod isCompact_Icc) hcompact
      (isOpen_univ.prod (isOpen_extChartAt_target center))
      (fun _ hpair => ⟨mem_univ _, htarget hpair.2⟩) hprofile
  refine ⟨constant, hconstant, ?_⟩
  intro lapseCutoff coefficientCutoff hlapseCutoff hcoefficientCutoff hlapseRange hcoefficientRange
  have h := hbound (fun time => (lapseCutoff time, coefficientCutoff time))
    (hlapseCutoff.prodMk hcoefficientCutoff)
    (fun time htime => ⟨hlapseRange time htime, hcoefficientRange time htime⟩)
  intro scale hscale time htime coordinate hcoordinate
  have hprimitive : CollarConstraint.scaledTimePrimitive profile
      (fun time => (lapseCutoff time, coefficientCutoff time)) scale time =
      surfaceHorizontalCollarFactor first second initial terminal
        lapseCutoff coefficientCutoff scale time ∘ (extChartAt (𝓡 2) center).symm := by
    funext point
    rfl
  simpa only [hprimitive, Function.comp_apply] using
    h scale hscale time htime coordinate hcoordinate

end

end JSPPenrose.EmbeddedSurface
