module

public import JSPPenrose.ImmersionCoordinates

/-!
Local defining coordinates for the complete embedded image. Restricting the
ambient neighborhood excludes other source points outside the chosen chart.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Set Topology
open scoped ContDiff Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem exists_smooth_embedding_straightening {map : E → F} {domain : Set E} {point : E}
    (hdomain : IsOpen domain) (hsmooth : ContDiffOn ℝ ∞ map domain) (hpoint : point ∈ domain)
    (hembedding : IsEmbedding (fun point : domain => map point.val))
    (linear : (E × G) ≃L[ℝ] F)
    (hlinear : ∀ vector : E, linear (vector, 0) = fderiv ℝ map point vector) :
    ∃ chart : OpenPartialHomeomorph F (E × G),
      map point ∈ chart.source ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      (∀ other ∈ chart.source, (chart other).2 = 0 ↔ other ∈ map '' domain) ∧
      ∀ᶠ other in 𝓝 point, chart (map other) = (other, 0) := by
  obtain ⟨chart, hbase, hparameters, hforward, hinverseSmooth, hinverse, hnear⟩ :=
    exists_smooth_immersion_coordinates hdomain hsmooth hpoint linear hlinear
  obtain ⟨neighborhood, hsubset, hopen, hmem⟩ :=
    mem_nhds_iff.mp (inter_mem (hdomain.mem_nhds hpoint) hnear)
  have hrelative : IsOpen {other : domain | other.val ∈ neighborhood} :=
    hopen.preimage continuous_subtype_val
  obtain ⟨ambient, hambient, hpreimage⟩ := hembedding.isInducing.isOpen_iff.mp hrelative
  have hambientBase : map point ∈ ambient := by
    change (⟨point, hpoint⟩ : domain) ∈ (fun other : domain => map other.val) ⁻¹' ambient
    rw [hpreimage]
    exact hmem
  let restricted := chart.restrOpen ambient hambient
  refine ⟨restricted, ⟨hbase, hambientBase⟩, hforward.mono inter_subset_left,
    hinverseSmooth.mono inter_subset_left, ?_, ?_⟩
  · intro other hother
    change (chart other).2 = 0 ↔ other ∈ map '' domain
    constructor
    · intro hzero
      refine ⟨(chart other).1, hparameters other hother.1, ?_⟩
      have hcoordinate : chart other = ((chart other).1, (0 : G)) := Prod.ext rfl hzero
      have hidentity := chart.left_inv hother.1
      rw [hcoordinate, hinverse] at hidentity
      change map (chart other).1 + linear (0 : E × G) = other at hidentity
      rw [linear.map_zero, add_zero] at hidentity
      exact hidentity
    · rintro ⟨original, horiginal, rfl⟩
      have hnearOriginal : original ∈ neighborhood := by
        change (⟨original, horiginal⟩ : domain) ∈ {other : domain | other.val ∈ neighborhood}
        rw [← hpreimage]
        exact hother.2
      have hcoordinates := (hsubset hnearOriginal).2.2
      exact congrArg Prod.snd hcoordinates
  · exact hnear.mono fun _ hother => hother.2

theorem exists_smooth_embedding_coordinates {map : E → F} {domain : Set E} {point : E}
    (hdomain : IsOpen domain) (hsmooth : ContDiffOn ℝ ∞ map domain) (hpoint : point ∈ domain)
    (hembedding : IsEmbedding (fun point : domain => map point.val))
    (linear : (E × G) ≃L[ℝ] F)
    (hlinear : ∀ vector : E, linear (vector, 0) = fderiv ℝ map point vector) :
    ∃ chart : OpenPartialHomeomorph F (E × G),
      map point ∈ chart.source ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      ∀ other ∈ chart.source, (chart other).2 = 0 ↔ other ∈ map '' domain := by
  obtain ⟨chart, hbase, hforward, hinverse, hzero, -⟩ :=
    exists_smooth_embedding_straightening hdomain hsmooth hpoint hembedding linear hlinear
  exact ⟨chart, hbase, hforward, hinverse, hzero⟩

theorem exists_codimension_one_embedding_straightening
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {map : E → F} {domain : Set E} {point : E}
    (hdimension : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    (hdomain : IsOpen domain) (hsmooth : ContDiffOn ℝ ∞ map domain) (hpoint : point ∈ domain)
    (hembedding : IsEmbedding (fun point : domain => map point.val))
    (hinjective : Function.Injective (fderiv ℝ map point)) :
    ∃ chart : OpenPartialHomeomorph F (E × ℝ),
      map point ∈ chart.source ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      (∀ other ∈ chart.source, (chart other).2 = 0 ↔ other ∈ map '' domain) ∧
      ∀ᶠ other in 𝓝 point, chart (map other) = (other, 0) := by
  obtain ⟨complement, linear, hlinear⟩ :=
    exists_complementary_linear_equiv (fderiv ℝ map point) hinjective
  have hcomplement : Module.finrank ℝ complement = 1 := by
    have hrank := linear.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, hdimension] at hrank
    omega
  let identify : complement ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hcomplement)
  let extended : (E × ℝ) ≃L[ℝ] F :=
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ E) identify.symm).trans linear
  apply exists_smooth_embedding_straightening hdomain hsmooth hpoint hembedding extended
  intro vector
  simpa only [extended, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply, map_zero] using hlinear vector

theorem exists_codimension_one_embedding_coordinates
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {map : E → F} {domain : Set E} {point : E}
    (hdimension : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    (hdomain : IsOpen domain) (hsmooth : ContDiffOn ℝ ∞ map domain) (hpoint : point ∈ domain)
    (hembedding : IsEmbedding (fun point : domain => map point.val))
    (hinjective : Function.Injective (fderiv ℝ map point)) :
    ∃ chart : OpenPartialHomeomorph F (E × ℝ),
      map point ∈ chart.source ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      ∀ other ∈ chart.source, (chart other).2 = 0 ↔ other ∈ map '' domain := by
  obtain ⟨chart, hbase, hforward, hinverse, hzero, -⟩ :=
    exists_codimension_one_embedding_straightening hdimension hdomain hsmooth hpoint hembedding hinjective
  exact ⟨chart, hbase, hforward, hinverse, hzero⟩

end

end JSPPenrose
