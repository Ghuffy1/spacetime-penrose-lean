import JSPPenrose.ScalarWeakPath

/-! A single chart, radius and derivative modulus for a family. The local
representatives are defined on full balls even at the two outer faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CommonCutJetMeas : MeasurableSpace M := borel M
local instance CommonCutJetBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

def CommonJetAt {ι : Type*} (D : Set M) (F : ι → M → ℝ) (p : M) : Prop :=
  ∃ e : SmoothCoordinateChart M, p ∈ e.chart.source ∧
  ∃ r > (0:ℝ), ∃ α > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ i, ∃ w : SpatialPoint → ℝ,
    ContDiffOn ℝ 1 w (ball (e.chart p) r) ∧
    EqOn (F i) (w ∘ e.chart) (e.representativeNeighborhood (ball (e.chart p) r) ∩ D) ∧
    ∀ x ∈ ball (e.chart p) r, ∀ y ∈ ball (e.chart p) r,
      ‖fderiv ℝ w y - fderiv ℝ w x‖ ≤ K * dist y x ^ α

abbrev BoundedInput (B : ℝ) := {z : ℝ × A.Input // ‖z.2‖ ≤ B}
variable [ConnectedSpace M]

def scalarFamily (B : ℝ) (i : A.BoundedInput B) := (A.scalar i.val.1 i.val.2).val

theorem scalarFamily_continuous {B : ℝ} (i : A.BoundedInput B) :
    Continuous (A.scalarFamily B i) :=
  (A.solve_spec i.val.1 (A.decode i.val.2)).continuous

omit [ConnectedSpace M] in
theorem boundary_value_agreement
    (e : SmoothCoordinateChart M) (side : ∀ x ∈ e.chart.source, x ∈ interior A.cut ↔ 0 < e.chart x 0)
    (r : ℝ) (F : M → ℝ) (cont : Continuous F) (v : M → ℝ)
    (rep : F =ᵐ[data.volume.restrict (interior A.cut)] v)
    (w : SpatialPoint → ℝ) (reg : ContDiffOn ℝ 1 w (ball 0 r))
    (eq : w =ᵐ[volume.restrict (openUpperHalfBall 0 0 r)] v ∘ e.chart.symm) :
    EqOn F (w ∘ e.chart) (e.representativeNeighborhood (ball 0 r) ∩ A.cut) := by
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  let U := e.representativeNeighborhood (ball 0 r)
  have op : IsOpen U := e.isOpen_representativeNeighborhood isOpen_ball
  have same : e.representativeNeighborhood (openUpperHalfBall 0 0 r) = U ∩ interior A.cut := by
    ext x
    constructor
    · rintro ⟨s,b,h⟩
      exact ⟨⟨s,b⟩,(side x s).mpr h⟩
    · rintro ⟨⟨s,b⟩,h⟩
      exact ⟨s,b,(side x s).mp h⟩
  have onSet : w ∘ e.chart =ᵐ[data.volume.restrict (U ∩ interior A.cut)] v := by
    rw [← same]
    exact e.representative_ae_on_intrinsic_neighborhood data (fun x _ => A.geom.interior x)
      (isOpen_openUpperHalfBall 0 0 r) v w eq
  have c := e.representative_contMDiffOn_intrinsic_neighborhood isOpen_ball 1 (by norm_num) w reg
  have both := ContinuousRepresentativeGluing.eqOn_relative_overlap_of_interior_ae
    A.cut A.denseInterior.symm.subset op op v F (w ∘ e.chart) cont.continuousOn
    (c.continuousOn.mono inter_subset_left) (ae_restrict_of_ae_restrict_of_subset inter_subset_right rep) onSet
  exact fun _ h => both ⟨⟨h.1,h.1⟩,h.2⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
