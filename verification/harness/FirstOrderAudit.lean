import JSPPenrose.KruskalAudit
import JSPPenrose.ExactStatements
import JSPPenrose.NormalDerivative

/-!
# Penrose with both tensor equations in first derivatives

Use a single pair of smooth maps for the embedding and its future unit normal.
All directional derivatives of the metric are evaluated in regular coordinates.
The same first-order conclusion occurs in the connected theorem and in the
counterexample to the version allowing closed components.
-/

noncomputable section
namespace OneMetric
open Manifold PenroseSpec PenroseSpec.Kruskal
open scoped ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000

universe u
local notation "I₃" => 𝓡∂ 3
local notation "D" => mvfderiv (I := 𝓡∂ 3)

theorem penrose_direct : PenroseSpec.Kruskal.firstOrder.{u} := by
  intro M t h₂ hconn c s d e h
  obtain ⟨he,ha⟩ := penrose M d e h
  refine ⟨he,?_⟩
  intro E P hf
  obtain ⟨hc,hb,hr⟩ := ha E P hf
  exact ⟨hc,hb,fun heq => (hr heq).imp_right (to_direct d _)⟩

theorem horizon_direct : PenroseSpec.Kruskal.withBoundary.{u} := by
  intro M t h₂ hconn c s d e hb h
  have h₁ : singleEnd M :=
    ((PenroseComparison.chart e).hasOneEnd_iff_compactSet_nonempty
      (PenroseComparison.pack d) ((PenroseComparison.decay_iff d e).mp h.2.1)).mpr
        (hb.mono e.contains)
  exact penrose_direct M d e ⟨h₁,h⟩

theorem direct_example : PenroseSpec.Kruskal.connectedExample := by
  obtain ⟨M,t,h₂,hconn,c,s,d,e,h,hs⟩ := PenroseComparison.sharp
  exact ⟨M,t,h₂,hconn,c,s,d,e,h,to_direct d 2 (upgrade d _ hs)⟩

theorem direct_null {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold I₃ ∞ M]
    (d : Data M) (m : ℝ) (h : direct d m) : doubleNull M := by
  obtain ⟨_,A,N,_,_,ha,_,_,_,_,he⟩ := h
  refine ⟨A,fun p _ => ?_⟩
  obtain ⟨_,hp,_,_,_,_,_,hg⟩ := he p
  refine ⟨ha.mdifferentiable (by simp) p,hp,-(2 * cross m (value (A p))),
    2*m*radius (value (A p)),fun v hv => ?_⟩
  have hs : 0 < d.g.inner p v v := d.g.pos p v hv
  rw [(hg v v).1,metric,pairing,real_inner_self_eq_norm_sq,PenroseSpec.Kruskal.angular] at hs
  dsimp only
  convert hs using 1
  ring

theorem direct_obstruction : PenroseSpec.Kruskal.obstruction := by
  obtain ⟨M,t,h₂,c,s,d,e,hn,ht,hnull,_,_⟩ := PenroseComparison.disconnected
  have no : ¬ direct d 2 := fun hp => hnull (direct_null d 2 hp)
  refine ⟨M,t,h₂,c,s,d,e,hn,ht,ht.1.2,hnull,no,?_⟩
  intro h
  obtain ⟨_,_,_,_,_,hf,hm,_,heq⟩ := ht
  have ha := (h.2 2 0 hf).2.2 heq
  rw [hm] at ha
  rcases ha with ⟨hz,_⟩ | hd
  · norm_num at hz
  · exact no hd

theorem literal_false : ¬ PenroseSpec.Kruskal.withoutConnectedness := by
  intro h
  obtain ⟨M,t,h₂,c,s,d,e,_,_,hh,_,_,hbad⟩ := direct_obstruction
  exact hbad (h M d e hh)

end OneMetric
