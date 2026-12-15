import TwoEndVariationalBalance
import JSPPenrose.IntrinsicGlobalLevelSet
import JSPPenrose.IntrinsicRepresentativeGradientBound
import JSPPenrose.IntrinsicH1UniformBounds

/-! Identification of energy classes on a compact cut of the smooth double. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter Manifold MeasureTheory Metric Set OuterAtlas ManifoldMixedGraph
open scoped Topology ContDiff Manifold ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance cutClassMeas : MeasurableSpace M := borel M
local instance cutClassBorel : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
theorem two_end_second_countable (c b : SmoothCoordinateChart M)
    (compact : ∀ R T : ℝ, IsCompact (twoEndTruncation c b R T)) : SecondCountableTopology M := by
  let : SigmaCompactSpace M := ⟨⟨fun n : ℕ => twoEndTruncation c b n n,fun n => compact n n,by
    apply eq_univ_of_forall
    intro q
    obtain ⟨n,hn⟩ := exists_nat_ge (max ‖c.chart q‖ ‖b.chart q‖)
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    change q∉chartOuterTail c n ∪ chartOuterTail b n
    rintro (h | h)
    · exact (not_lt_of_ge ((le_max_left _ _).trans hn)) h.2
    · exact (not_lt_of_ge ((le_max_right _ _).trans hn)) h.2⟩⟩
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M

/-- Almost-everywhere values on the cut determine an energy class. The local
coordinate level-set identity applies on both ends and across the seam. -/
theorem energy_eq_of_interior_value [SecondCountableTopology M] (data : SmoothInitialData M)
    (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q) {Ω : Set M} (ho : IsOpen Ω)
    (hc : IsCompact (closure Ω)) (u v : IntrinsicH1 data Ω hc)
    (eqn : IntrinsicH1.valueMap data hc u =ᵐ[data.volume.restrict Ω] IntrinsicH1.valueMap data hc v) : u=v := by
  have hsame : IntrinsicH1.valueMap data hc u=IntrinsicH1.valueMap data hc v := by
    apply Lp.ext
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp eqn,
      IntrinsicH1.valueMap_zero_off_open_domain data ho hc u,
      IntrinsicH1.valueMap_zero_off_open_domain data ho hc v] with y he hu hv
    by_cases hy : y∈Ω
    · exact he hy
    · rw [hu hy,hv hy]
  let w := u-v
  have hv : IntrinsicH1.valueMap data hc w=0 := by rw [show w=u-v from rfl,map_sub,hsame,sub_self]
  let bad := {q : M | IntrinsicH1.valueMap data hc w q=0 ∧ IntrinsicH1.gradientMagnitude data hc w q≠0}
  have badNull : data.volume bad=0 := by
    apply measure_null_of_locally_null
    intro z _
    let c := interiorSmoothCoordinateChart z
    obtain ⟨r,hr,ht,inv,hm,he,m,hm',dom,g,hW,_,hval,_,_,_,_⟩ :=
      IntrinsicH1.exists_interior_local_coordinate_map data hc z (hint z)
    have localEq := IntrinsicH1.gradientMagnitude_zero_on_local_level data hc c (c.chart z) r hr ht
      inv hm he m hm' dom g hW hval w 0
    let E := {y : SpatialPoint | c.chart.symm y∈bad}
    have hE : (volume.restrict (ball (c.chart z) r)) E=0 := by
      simpa only [ae_iff,not_imp,not_forall,E,bad,mem_ofPred_eq] using localEq
    obtain ⟨V,hV,_,null⟩ := data.local_volume_null_iff z
    let N := c.chart.source ∩ c.chart ⁻¹' ball (c.chart z) r
    have hop : IsOpen N := c.chart.isOpen_inter_preimage isOpen_ball
    have hin : z∈N := ⟨mem_interiorSmoothCoordinateChart_source (hint z),by
      change c.chart z∈ball (c.chart z) r
      exact mem_ball_self hr⟩
    let W := V ∩ N ∩ bad
    refine ⟨W,inter_mem (inter_mem (nhdsWithin_le_nhds hV) (nhdsWithin_le_nhds (hop.mem_nhds hin))) self_mem_nhdsWithin,?_⟩
    apply (null W (fun _ h => h.1.1)).mpr
    have sub : c.chart '' W ⊆ E ∩ ball (c.chart z) r := by
      rintro _ ⟨a,ha,rfl⟩
      refine ⟨?_,ha.1.2.2⟩
      change c.chart.symm (c.chart a)∈bad
      rw [c.chart.left_inv ha.1.2.1]
      exact ha.2
    rw [Measure.restrict_apply₀' isOpen_ball.measurableSet.nullMeasurableSet] at hE
    simpa only [c,interiorSmoothCoordinateChart,interiorEuclideanChart_coe] using measure_mono_null sub hE
  have level : ∀ᵐ y ∂data.volume, IntrinsicH1.valueMap data hc w y=0 →
      IntrinsicH1.gradientMagnitude data hc w y=0 := by
    simpa only [ae_iff,not_imp,not_forall,bad] using badNull
  have hg : IntrinsicH1.gradientMagnitude data hc w=0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [level,Lp.eq_zero_iff_ae_eq_zero.mp hv] with _ h e using h e
  have hn := IntrinsicH1.norm_sq_eq_value_add_gradient data hc w
  rw [hv,hg,norm_zero,zero_pow two_ne_zero,add_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_second_countable
#print axioms JSPPenrose.FixedProfileJet.energy_eq_of_interior_value
