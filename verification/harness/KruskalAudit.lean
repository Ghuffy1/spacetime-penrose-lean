import JSPPenrose.RawBridge
import JSPPenrose.KruskalConversion

/-! The connected theorem with a single metric across the horizon. -/
namespace OneMetric
universe u
theorem penrose : PenroseSpec.Kruskal.statement.{u} := by
  intro M t h₂ hconn c s d a h
  obtain ⟨he,ha⟩ := PenroseComparison.original M d a h
  refine ⟨he,?_⟩
  intro E P hf
  obtain ⟨hc,hb,hr⟩ := ha E P hf
  exact ⟨hc,hb,fun heq => (hr heq).imp_right (upgrade d _)⟩

end OneMetric
