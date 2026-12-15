import JSPPenrose.CutJetInterpolation

/-! On a compact cut the chart estimates give a uniform modulus from
function values to the intrinsic norm on any family with common first jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutJetNormMeas : MeasurableSpace M := borel M
local instance CutJetNormBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem norm_of_common_jets {ι : Type*} (F : ι → A.Field)
    (jets : ∀ p ∈ A.cut, CommonJetAt A.cut (fun i => (F i).val) p)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ i j, (∀ q ∈ A.cut, |(F i).val q - (F j).val q| ≤ δ) → dist (F i) (F j) ≤ ε := by
  classical
  let G (ij : ι × ι) := F ij.1 - F ij.2
  choose U op hit d pos bound using (fun p : A.cut =>
    A.local_gradient_of_small_values G p p.2 (jets p p.2).sub ε he)
  obtain ⟨s,cover⟩ := A.compact.elim_finite_subcover U op (by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hit ⟨p,hp⟩⟩)
  let t := insert ε (s.image d)
  have ne : t.Nonempty := Finset.insert_nonempty _ _
  let δ := t.min' ne
  have posδ : 0 < δ := by
    have hitδ : δ ∈ t := t.min'_mem ne
    rcases Finset.mem_insert.mp hitδ with eq|mem
    · rw [eq]; exact he
    · obtain ⟨p,_,eq⟩ := Finset.mem_image.mp mem
      rw [← eq]; exact pos p
  have le : δ ≤ ε := t.min'_le _ (Finset.mem_insert_self _ _)
  refine ⟨δ,posδ,?_⟩
  intro i j close
  rw [dist_eq_norm]
  have slope : ∀ x ∈ interior A.cut,
      data.tangentNorm x (data.gradient (G (i,j)).val x) ≤ ε := by
    intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (cover (interior_subset hx))
    obtain ⟨ps,xu⟩ := mem_iUnion.mp hp
    have hitδ : δ ≤ d p := t.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ps))
    exact bound p (i,j) (fun q hq => (close q hq).trans hitδ) x ⟨xu,hx⟩
  have all := path_gradient_bound_on_closure data A.cut A.uniqueMDiff A.denseInterior
    (G (i,j)).val (G (i,j)).regular ε slope
  exact ((F i - F j).norm_le_iff he.le).mpr (fun q hq => ⟨(close q hq).trans le,all q hq⟩)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
