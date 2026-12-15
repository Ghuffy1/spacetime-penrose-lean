import JSPPenrose.SurfacePrincipalEigenfunction
import JSPPenrose.SurfaceDriftAdjoint

/-!
The actual drift operator and the operator with reversed drift have smooth
positive eigenfunctions with the same eigenvalue. Positive supersolutions
bound this eigenvalue from below through the derived adjoint identity.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [Nonempty S]

theorem exists_smooth_positive_surface_principal_pair
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ eigenvalue : ℝ, ∃ first second : C(S, ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second ∧
      (∀ point, 0 < first point) ∧ (∀ point, 0 < second point) ∧
      (∀ point, surface.surfaceDriftOperator data potential field first point =
        eigenvalue * first point) ∧
      (∀ point, surface.surfaceDriftOperator data potential (-field) second point =
        eigenvalue * second point) ∧
      (∀ (supersolution : S → ℝ) (lowerBound : ℝ),
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ supersolution →
        (∀ point, 0 < supersolution point) →
        (∀ point, lowerBound * supersolution point ≤
          surface.surfaceDriftOperator data potential field supersolution point) →
        lowerBound ≤ eigenvalue) := by
  have hnegative : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point ((-field) point)) := by
    have he : -field = (fun _ : S => (-1:ℝ)) • field := by
      funext z
      change -(field z) = (-1:ℝ) • field z
      rw [neg_one_smul]
    rw [he]
    intro point
    exact (show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => (-1 : ℝ)) point from
        contMDiffAt_const).smul_section (hfield.contMDiffAt (x := point))
  obtain ⟨eigenvalue, first, hfirst, hfirstPositive, hfirstEquation⟩ :=
    SurfaceEnergy.exists_smooth_positive_surface_drift_eigenfunction surface data potential hpotential
      field hfield
  obtain ⟨adjointValue, second, hsecond, hsecondPositive, hsecondEquation⟩ :=
    SurfaceEnergy.exists_smooth_positive_surface_drift_eigenfunction surface data potential hpotential
      (-field) hnegative
  have hvalues : eigenvalue = adjointValue := surface.surfaceDrift_positive_eigenvalues_eq data
    potential field first second eigenvalue adjointValue hpotential.continuous hfield
    hfirst hsecond hfirstPositive hsecondPositive hfirstEquation hsecondEquation
  subst adjointValue
  refine ⟨eigenvalue, first, second, hfirst, hsecond, hfirstPositive,
    hsecondPositive, hfirstEquation, hsecondEquation, ?_⟩
  intro supersolution lowerBound hsmooth hpositive hsuper
  exact surface.surfaceDrift_eigenvalue_ge_of_positive_supersolution data potential field
    supersolution second lowerBound eigenvalue hpotential.continuous hfield hsmooth hsecond
    hpositive hsecondPositive hsuper hsecondEquation

end

end JSPPenrose.EmbeddedSurface
