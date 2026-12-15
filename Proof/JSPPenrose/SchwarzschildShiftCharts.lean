module
public import JSPPenrose.ClosedShiftPrimitive
public import JSPPenrose.SchwarzschildTimeGraph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.Connected

/-! The two radial stereographic charts of the strict Schwarzschild exterior. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.SchwarzschildGraph
open Set Filter Metric NormedSpace Submodule Module
open scoped Topology InnerProductSpace

private abbrev Plane (v : SpatialPoint) := (ℝ ∙ v)ᗮ
private def cap (m : ℝ) (v : SpatialPoint) : Set SpatialPoint :=
  exterior m ∩ {x | normalize x ≠ v}
private def polar (v : SpatialPoint) (p : ℝ × Plane v) : SpatialPoint :=
  p.1 • stereoInvFunAux v (p.2 : SpatialPoint)
private def coordinates (v x : SpatialPoint) : ℝ × Plane v :=
  (‖x‖,stereoToFun v (normalize x))

private theorem nonzero_on_exterior {m : ℝ} (hm : 0<m) {x : SpatialPoint} (hx : x∈exterior m) : x≠0 := by
  apply norm_ne_zero_iff.mp
  exact (lt_trans (half_pos hm) hx).ne'

private theorem smooth_normalization {x : SpatialPoint} (hx : x≠0) :
    DifferentiableAt ℝ (normalize : SpatialPoint → SpatialPoint) x :=
  (((contDiffAt_norm ℝ hx).differentiableAt one_ne_zero).inv (norm_ne_zero_iff.mpr hx)).smul differentiableAt_id

private theorem open_cap {m : ℝ} (hm : 0<m) (v : SpatialPoint) : IsOpen (cap m v) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hnorm := (smooth_normalization (nonzero_on_exterior hm hx.1)).continuousAt
  exact inter_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx.1)
    (hnorm (isOpen_compl_singleton.mem_nhds (show normalize x∈({v}ᶜ:Set SpatialPoint) from hx.2)))

private theorem polar_smooth (v : SpatialPoint) : ContDiff ℝ 2 (polar v) := by
  have hsub : ContDiff ℝ 2 (fun z : ℝ × Plane v => (z.2 : SpatialPoint)) :=
    (Plane v).subtypeL.contDiff.comp contDiff_snd
  exact contDiff_fst.smul (contDiff_stereoInvFunAux.comp hsub)

private theorem direction_norm {v : SpatialPoint} (hv : ‖v‖=1) (w : Plane v) :
    ‖stereoInvFunAux v (w : SpatialPoint)‖=1 :=
  mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w.property)

private theorem polar_radius {v : SpatialPoint} (hv : ‖v‖=1) (p : ℝ × Plane v) (hr : 0<p.1) :
    ‖polar v p‖=p.1 := by
  rw [polar,norm_smul,direction_norm hv p.2,Real.norm_eq_abs,abs_of_pos hr,mul_one]

private theorem polar_direction {v : SpatialPoint} (hv : ‖v‖=1) (p : ℝ × Plane v) (hr : 0<p.1) :
    normalize (polar v p)=stereoInvFunAux v (p.2 : SpatialPoint) := by
  rw [polar,normalize_smul_of_pos hr,normalize_eq_self_of_norm_eq_one (direction_norm hv p.2)]

private theorem polar_in_cap {m : ℝ} (hm : 0<m) {v : SpatialPoint} (hv : ‖v‖=1)
    (p : ℝ × Plane v) (hr : m/2<p.1) : polar v p∈cap m v := by
  have hp := (half_pos hm).trans hr
  refine ⟨(show m/2<‖polar v p‖ by rwa [polar_radius hv p hp]),?_⟩
  change normalize (polar v p)≠v
  rw [polar_direction hv p hp]
  exact fun h => stereoInvFun_ne_north_pole hv p.2 (Subtype.ext h)

private theorem coordinates_differentiable {m : ℝ} (hm : 0<m) {v : SpatialPoint} (hv : ‖v‖=1)
    {x : SpatialPoint} (hx : x∈cap m v) : DifferentiableAt ℝ (coordinates v) x := by
  have hne := nonzero_on_exterior hm hx.1
  have hnorm : ‖normalize x‖=1 := norm_normalize hne
  have hgood : innerSL ℝ v (normalize x) ≠ (1:ℝ) := fun h =>
    hx.2 ((inner_eq_one_iff_of_norm_eq_one hv hnorm).mp h).symm
  have hst := (contDiffOn_stereoToFun (n:=1) (v:=v)).contDiffAt
    ((isOpen_ne.preimage (innerSL ℝ v).continuous).mem_nhds hgood)
  exact ((contDiffAt_norm ℝ hne).differentiableAt one_ne_zero).prodMk
    ((hst.differentiableAt (by norm_num)).comp x (smooth_normalization hne))

private theorem polar_coordinates {m : ℝ} (hm : 0<m) {v : SpatialPoint} (hv : ‖v‖=1)
    {x : SpatialPoint} (hx : x∈cap m v) : polar v (coordinates v x)=x := by
  let a : sphere (0 : SpatialPoint) 1 := ⟨normalize x,mem_sphere_zero_iff_norm.mpr
    (norm_normalize (nonzero_on_exterior hm hx.1))⟩
  have he : stereoInvFunAux v ((stereoToFun v (normalize x) : Plane v) : SpatialPoint)=normalize x :=
    congrArg (fun z : sphere (0 : SpatialPoint) 1 => z.val) (stereo_left_inv hv (x:=a) hx.2)
  change ‖x‖ • stereoInvFunAux v ((stereoToFun v (normalize x) : Plane v) : SpatialPoint) = x
  rw [he,norm_smul_normalize]

private theorem primitive_on_cap {m : ℝ} (hm : 0<m) {v : SpatialPoint} (hv : ‖v‖=1)
    (form : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hd : ∀ x∈exterior m, DifferentiableAt ℝ form x)
    (hc : ∀ x∈exterior m, ∀ a b, fderiv ℝ form x a b = fderiv ℝ form x b a) :
    ∃ H : SpatialPoint → ℝ, ∀ x∈cap m v, HasFDerivAt H (form x) x :=
  primitive_from_convex_chart form (polar v) (coordinates v) (Ioi (m/2) ×ˢ Set.univ) (cap m v) (exterior m)
    (isOpen_Ioi.prod isOpen_univ) ((convex_Ioi _).prod convex_univ) (open_cap hm v)
    (fun _ _ => (polar_smooth v).contDiffAt) (fun _ h => coordinates_differentiable hm hv h)
    (fun p hp => (polar_in_cap hm hv p hp.1).1) (fun _ hx => ⟨hx.1,mem_univ _⟩)
    (fun _ hx => polar_coordinates hm hv hx) hd hc

private theorem polar_zero (v : SpatialPoint) : stereoInvFunAux v (0 : SpatialPoint) = -v := by
  simp [stereoInvFunAux,smul_smul]

private theorem overlap_preconnected {m : ℝ} (hm : 0<m) {v : SpatialPoint} (hv : ‖v‖=1) :
    IsPreconnected (cap m v ∩ cap m (-v)) := by
  let A : Set (ℝ × Plane v) := Ioi (m/2) ×ˢ ({0}ᶜ:Set (Plane v))
  have im : polar v '' A = cap m v ∩ cap m (-v) := by
    ext x
    constructor
    · rintro ⟨p,⟨hr,hw⟩,rfl⟩
      have hcap := polar_in_cap hm hv p hr
      refine ⟨hcap,hcap.1,?_⟩
      change normalize (polar v p) ≠ -v
      rw [polar_direction hv p ((half_pos hm).trans hr)]
      intro he
      have hst : stereoToFun v (-v)=0 := by
        simp [stereoToFun,Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
      have hri := stereo_right_inv hv p.2
      change stereoToFun v (stereoInvFunAux v (p.2 : SpatialPoint))=p.2 at hri
      rw [he,hst] at hri
      exact hw hri.symm
    · intro hx
      obtain ⟨hleft,hright⟩ := hx
      have hback := polar_coordinates hm hv hleft
      refine ⟨coordinates v x,⟨hleft.1,?_⟩,hback⟩
      intro he
      have hz : (coordinates v x).2=0 := he
      have hd := polar_direction hv (coordinates v x) ((half_pos hm).trans hleft.1)
      rw [hback,hz] at hd
      exact hright.2 (hd.trans (polar_zero v))
  have hn : v≠0 := fun h => by rw [h,norm_zero] at hv; norm_num at hv
  let : Fact (finrank ℝ SpatialPoint=2+1) := ⟨by simp⟩
  have dim : finrank ℝ (Plane v)=2 := finrank_orthogonal_span_singleton (n:=2) hn
  have hplane := (isPathConnected_compl_singleton_of_one_lt_rank
    (one_lt_rank_of_one_lt_finrank (show 1<finrank ℝ (Plane v) by omega)) (0:Plane v)).isConnected.isPreconnected
  rw [← im]
  exact (isPreconnected_Ioi.prod hplane).image (polar v) (polar_smooth v).continuous.continuousOn

/-- Every differentiable closed one-form on the full isotropic exterior in
three spatial dimensions has a single-valued primitive. No decay or period
assumption is needed on the shift. -/
theorem exterior_closed_shift_primitive {m : ℝ} (hm : 0<m)
    (form : SpatialPoint → SpatialPoint →L[ℝ] ℝ) (hd : ∀ x∈exterior m, DifferentiableAt ℝ form x)
    (hc : ∀ x∈exterior m, ∀ a b, fderiv ℝ form x a b = fderiv ℝ form x b a) :
    ∃ H : SpatialPoint → ℝ, ∀ x∈exterior m, HasFDerivAt H (form x) x := by
  let v : SpatialPoint := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  have hv : ‖v‖=1 := by simp [v]
  have hv' : ‖-v‖=1 := by rwa [norm_neg]
  obtain ⟨H,hH⟩ := glue_shift_primitives form (cap m v) (cap m (-v)) (open_cap hm v) (open_cap hm (-v))
    (overlap_preconnected hm hv) (primitive_on_cap hm hv form hd hc) (primitive_on_cap hm hv' form hd hc)
  refine ⟨H,?_⟩
  intro x hx
  apply hH
  by_cases h : normalize x = v
  · refine Or.inr ⟨hx,?_⟩
    change normalize x ≠ -v
    rw [h]
    intro he
    have ha := congrArg (fun z : SpatialPoint => z 0) he
    norm_num [v,EuclideanSpace.single,PiLp.single_apply] at ha
  · exact Or.inl ⟨hx,h⟩

end JSPPenrose.SchwarzschildGraph
