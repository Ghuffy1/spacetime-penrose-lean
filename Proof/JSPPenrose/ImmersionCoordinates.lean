module

public import JSPPenrose.LocalSmoothInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
Straightening a smooth immersion by extending its injective differential
to an invertible derivative on a complementary coordinate space.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Set Topology
open scoped ContDiff Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem exists_complementary_linear_equiv [FiniteDimensional ℝ F]
    (linear : E →L[ℝ] F) (hinjective : Function.Injective linear) :
    ∃ (complement : Submodule ℝ F) (equivalence : (E × complement) ≃L[ℝ] F),
      ∀ vector, equivalence (vector, 0) = linear vector := by
  obtain ⟨complement, hcomplement⟩ := linear.range.exists_isCompl
  let equivalence := linear.coprodSubtypeLEquivOfIsCompl hcomplement
    (LinearMap.ker_eq_bot.mpr hinjective)
  refine ⟨complement, equivalence, ?_⟩
  intro vector
  change linear vector + complement.subtypeL 0 = linear vector
  simp

theorem exists_smooth_immersion_coordinates {map : E → F} {domain : Set E} {point : E}
    (hdomain : IsOpen domain) (hsmooth : ContDiffOn ℝ ∞ map domain) (hpoint : point ∈ domain)
    (linear : (E × G) ≃L[ℝ] F)
    (hlinear : ∀ vector : E, linear (vector, 0) = fderiv ℝ map point vector) :
    ∃ chart : OpenPartialHomeomorph F (E × G),
      map point ∈ chart.source ∧
      (∀ other ∈ chart.source, (chart other).1 ∈ domain) ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      (∀ coordinate, chart.symm coordinate = map coordinate.1 + linear (0, coordinate.2)) ∧
      ∀ᶠ other in 𝓝 point, (other, 0) ∈ chart.target ∧ chart (map other) = (other, 0) := by
  let extension := fun coordinate : E × G => map coordinate.1 + linear (0, coordinate.2)
  have hextension : ContDiffOn ℝ ∞ extension (domain ×ˢ (univ : Set G)) := by
    have hfirstSmooth : ContDiffOn ℝ ∞ (fun coordinate : E × G => map coordinate.1)
        (domain ×ˢ (univ : Set G)) :=
      hsmooth.comp contDiffOn_fst (fun _ hcoordinate => hcoordinate.1)
    have hsmoothComplement : ContDiff ℝ ∞ (fun coordinate : E × G => linear (0, coordinate.2)) := by
      fun_prop
    exact hfirstSmooth.add hsmoothComplement.contDiffOn
  have hfirst :=
    ((hsmooth point hpoint).contDiffAt (hdomain.mem_nhds hpoint)).differentiableAt (by simp)
      |>.hasFDerivAt
  have hderivative : HasFDerivAt extension (linear : E × G →L[ℝ] F) (point, (0 : G)) := by
    have hfst : HasFDerivAt (fun coordinate : E × G => map coordinate.1)
        ((fderiv ℝ map point).comp (ContinuousLinearMap.fst ℝ E G)) (point, (0 : G)) :=
      hfirst.comp (point, (0 : G)) hasFDerivAt_fst
    have hcomplement := linear.hasFDerivAt.comp (point, (0 : G))
      ((hasFDerivAt_const (0 : E) (point, (0 : G))).prodMk hasFDerivAt_snd)
    have hsum : (fderiv ℝ map point).comp (ContinuousLinearMap.fst ℝ E G) +
        (linear : E × G →L[ℝ] F).comp
          ((0 : E × G →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E G)) = linear := by
      apply ContinuousLinearMap.ext
      intro vector
      change fderiv ℝ map point vector.1 + linear (0, vector.2) = linear vector
      rw [← hlinear]
      simpa only [Prod.mk_add_mk, add_zero, zero_add] using
        (linear.map_add (vector.1, (0 : G)) ((0 : E), vector.2)).symm
    have htotal := hfst.add hcomplement
    rw [hsum] at htotal
    exact htotal
  obtain ⟨inverse, hbase, hsource, hequal, hinverseSmooth, hchartSmooth⟩ :=
    exists_smooth_local_inverse (hdomain.prod isOpen_univ) hextension
      ⟨hpoint, mem_univ _⟩ linear hderivative
  have hextensionZero : ∀ other : E, extension (other, 0) = map other := by
    intro other
    change map other + linear (0 : E × G) = map other
    rw [linear.map_zero, add_zero]
  have htarget : map point ∈ inverse.target := by
    rw [← hextensionZero point, ← hequal]
    exact inverse.map_source hbase
  have hnear : ∀ᶠ other : E in 𝓝 point, (other, (0 : G)) ∈ inverse.source :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (inverse.open_source.mem_nhds hbase)
  refine ⟨inverse.symm, htarget, ?_, hchartSmooth, hinverseSmooth, ?_, ?_⟩
  · intro other hother
    exact (hsource (inverse.map_target hother)).1
  · intro coordinate
    change inverse coordinate = extension coordinate
    exact congrFun hequal coordinate
  · filter_upwards [hnear] with other hother
    refine ⟨hother, ?_⟩
    simpa only [hequal, hextensionZero] using inverse.left_inv hother

end

end JSPPenrose
