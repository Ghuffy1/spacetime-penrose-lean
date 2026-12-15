import JSPPenrose.StabilityGreenIdentity
import JSPPenrose.SurfaceLogLapseInterpolation

/-! Local real primitives can be glued up to constants using a vanishing differential. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

open MeasureTheory EmbeddedSurface
variable {Y : EmbeddedSurface M S} {D : SmoothInitialData M} {X : SurfaceVectorField S}
  {k e : ℝ}

variable {f g : S → ℝ} {p : S}

theorem constant_near (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f)
    (hz : ∀ᶠ y in 𝓝 p, mvfderiv (I := 𝓡 2) f y = 0) :
    f =ᶠ[𝓝 p] fun _ => f p := by
  let c := chartAt SurfacePoint p
  have hp : p ∈ c.source := mem_chart_source _ p
  have ht := c.map_source hp
  have hz' := c.continuousAt_symm ht
  unfold ContinuousAt at hz'
  rw [c.left_inv hp] at hz'
  obtain ⟨V,hV,ho,hp'⟩ := mem_nhds_iff.mp
    (inter_mem (c.open_target.mem_nhds ht) (hz' hz))
  have h (z : SurfacePoint) (hz : z ∈ V) :
      DifferentiableAt ℝ (f ∘ c.symm) z ∧ fderiv ℝ (f ∘ c.symm) z = 0 := by
    have hm : MDifferentiableAt 𝓘(ℝ,SurfacePoint) (𝓡 2) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 2) (x := p) (n := ∞)).contMDiffAt
        (c.open_target.mem_nhds (hV hz).1)).mdifferentiableAt (by simp)
    have hd := (hf (c.symm z)).mdifferentiableAt (by simp)
    refine ⟨(hd.comp z hm).differentiableAt,?_⟩
    ext v
    have hd' := mvfderiv_comp_apply z hd hm v
    have hu : mvfderiv (I := 𝓡 2) f (c.symm z) = 0 := (hV hz).2
    rw [hu,mvfderiv_eq_fderiv] at hd'
    exact hd'
  have h₁ := ho.isOpen_inter_preimage_of_fderiv_eq_zero
    (show DifferentiableOn ℝ (f ∘ c.symm) V from fun z hz => (h z hz).1.differentiableWithinAt)
    (fun z hz => (h z hz).2) {f p}
  have h₂ := (c.continuousAt hp) (h₁.mem_nhds
    (show c p ∈ V ∩ (f ∘ c.symm) ⁻¹' {f p} from ⟨hp',by simp [c.left_inv hp]⟩))
  filter_upwards [h₂,c.open_source.mem_nhds hp] with y hy hys
  simpa only [mem_preimage,Function.comp_apply,c.left_inv hys,mem_singleton_iff] using hy.2

theorem difference_near (Y : EmbeddedSurface M S) (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ g)
    (he : Y.surfaceGradient D f =ᶠ[𝓝 p] Y.surfaceGradient D g) :
    ∃ a, f =ᶠ[𝓝 p] fun y => a + g y := by
  have hz : ∀ᶠ y in 𝓝 p, mvfderiv (I := 𝓡 2) (f - g) y = 0 := by
    filter_upwards [he] with y hy
    rw [mvfderiv_sub ((hf y).mdifferentiableAt (by simp)) ((hg y).mdifferentiableAt (by simp)),
      sub_eq_zero]
    ext v
    rw [← Y.surfaceGradient_pairing D f,← Y.surfaceGradient_pairing D g,hy]
  refine ⟨(f-g) p,?_⟩
  filter_upwards [constant_near (hf.sub hg) hz] with y hy
  exact sub_eq_iff_eq_add.mp hy

end JSPPenrose.BrayHalf.Surf
