import CriticalFK.P502Observations

/-! P502: independent remaining finite primal geometry obligations.
The probability, Tutte map, observation measurability, and the entire
`MeasurableReader` contract are proved in the imported P502 files. -/
noncomputable section
open Set MeasureTheory Topology
open scoped Classical
namespace CriticalFK.P502
open I01

/-- Exact cuts and their ordered clocks, including empty walks and empty cuts.
Use `liftWalk_continuous`, `liftEdge_zero`, `liftEdge_one` in P502Interpolation,
`walkPoint_eq` in P502Readout, and injectivity of `chartEmbedding` in P502Reader.
The clocks are a / w.steps.length; list drop/take gives the intervening edges.
Prove the affine parameter identity first, then availability and range equality. -/
def Gap1 : Prop :=
  ∀ k (x : FiniteSample k) (q : WalkChart) (w : WalkCode), walkAvailable x w q →
    walkVertex x w q 0 = walkDraw x w q 0 ∧
    walkVertex x w q w.steps.length = walkDraw x w q 1 ∧
    (∀ a b, a ≤ b → b ≤ w.steps.length →
      walkAvailable x (w.part a b) q ∧ (w.part a b).steps.length = b-a ∧
      walkDraw x (w.part a b) q 0 = walkVertex x w q a ∧
      walkDraw x (w.part a b) q 1 = walkVertex x w q b ∧
      range (walkDraw x (w.part a b) q) ⊆ range (walkDraw x w q)) ∧
    (w.steps.length = 0 → ∀ t, walkDraw x w q t = walkDraw x w q 0) ∧
    (0 < w.steps.length → ∃ t : Fin (w.steps.length+1) → unitInterval,
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      (∀ a, walkVertex x w q a.val = walkDraw x w q (t a)) ∧
      ∀ a b, a ≤ b → range (walkDraw x (w.part a.val b.val) q) =
        walkDraw x w q '' Icc (t a) (t b))

/-- Reversal of the actual directed edge list, including loops and bridges.
Use P368Flags.side at barycentric coordinate 2 to identify the two flags of
one half-edge; reversing the edge parameter is then t ↦ 1-t.
List.reverse/map and P502Interpolation give validity and the reversed drawing.
Transport through the injective chart embedding (P502Reader); estimated
180–300 lines, independently of all cutting and concatenation gaps. -/
def Gap2 : Prop :=
  ∀ k (x : FiniteSample k) (q : WalkChart) (w : WalkCode), walkAvailable x w q →
    walkAvailable x w.reverse q ∧ w.reverse.steps.length = w.steps.length ∧
    walkDraw x w.reverse q 0 = walkDraw x w q 1 ∧
    walkDraw x w.reverse q 1 = walkDraw x w q 0 ∧
    range (walkDraw x w.reverse q) = range (walkDraw x w q)

/-- Concatenate the lists of directed edges, retaining every occurrence.
Take start := u.start and steps := u.steps ++ v.steps, treating the empty
first list separately. The endpoint hypothesis and uniformization injectivity
supply the only new incidence. Compare the explicit formulas from I01DefsWalks
on each edge; use P502Interpolation for continuity and P502Reader for chart lifts. -/
def Gap3 : Prop :=
  ∀ k (x : FiniteSample k) (q : WalkChart) (u v : WalkCode),
    walkAvailable x u q → walkAvailable x v q →
    walkDraw x u q 1 = walkDraw x v q 0 → ∃ w : WalkCode,
      walkAvailable x w q ∧ w.steps.length = u.steps.length + v.steps.length ∧
      (∀ a ≤ u.steps.length, walkVertex x w q a = walkVertex x u q a) ∧
      (∀ b ≤ v.steps.length, walkVertex x w q (u.steps.length+b) = walkVertex x v q b) ∧
      (∀ a < u.steps.length, range (walkDraw x (w.part a (a+1)) q) =
        range (walkDraw x (u.part a (a+1)) q)) ∧
      (∀ b < v.steps.length,
        range (walkDraw x (w.part (u.steps.length+b) (u.steps.length+b+1)) q) =
          range (walkDraw x (v.part b (b+1)) q))

/-- A common geometric point forces a common primal vertex occurrence.
Specialize P368.common_vertex (P368Mesh) using the edge ranges from
P368.edgePath_range (P368Flags); identify the explicit P502 lift with those
edges. A primal vertex on an edge is an endpoint, by P368.chain_of_eq and
P418.vertexPoint_mk. Convert it to an index, retaining repeated occurrences. -/
def Gap4 : Prop :=
  ∀ k (x : FiniteSample k) (q : WalkChart) (u v : WalkCode),
    walkAvailable x u q → walkAvailable x v q →
    (range (walkDraw x u q) ∩ range (walkDraw x v q)).Nonempty →
      ∃ a b, a ≤ u.steps.length ∧ b ≤ v.steps.length ∧
        walkVertex x u q a = walkVertex x v q b

/-- Topological extraction only: the finite embedded graph trace contains a
Jordan curve separating the same hole. There is deliberately no coding or
edge-budget conclusion here. Reduce separation to failure of a logarithm
(IGBlueprint.Lib.N28_1Fin.unsep_of_log, used in P03SeparatorEssential), then
extract an essential simple cycle in the finite edge graph using log increments
and deletion at repeated vertices. P368Flags supplies disjoint edge interiors. -/
def Gap5 : Prop :=
  ∀ k (x : FiniteSample k) (q : WalkChart) (u : WalkCode)
    (g : S15.ShellGeometry) (s : S15.Shell),
    walkAvailable x u q → S17.Winds g s (walkDraw x u q) →
      ∃ γ : C(unitInterval, q.1), S17.SimpleCircuit γ ∧ S17.Winds g s γ ∧
        range γ ⊆ range (walkDraw x u q)

/-- Recoding only: a Jordan curve inside the finite graph uses whole edges.
On each open primal edge use injectivity and the two boundary vertices to
show its intersection with the curve is either empty or the whole edge.
Read the cyclic list of these edges, each once; its size is at most the number
of occurrences in the original walk. P368Flags.chain_of_eq and edgePath_range,
and P502Interpolation and P502Reader give the exact coded drawing. -/
def Gap6 : Prop :=
  ∀ k (x : FiniteSample k) (q : WalkChart) (u : WalkCode),
    walkAvailable x u q → ∀ γ : C(unitInterval, q.1), S17.SimpleCircuit γ →
    range γ ⊆ range (walkDraw x u q) → ∃ v : WalkCode,
      walkAvailable x v q ∧ S17.SimpleCircuit (walkDraw x v q) ∧
      range (walkDraw x v q) = range γ ∧ v.steps.length ≤ u.steps.length

theorem winds_of_range {O : IGBlueprint.Window} {γ δ : C(unitInterval,O)}
    (hδ : δ 0 = δ 1) (he : range δ = range γ)
    {g : S15.ShellGeometry} {s : S15.Shell} (hγ : S17.Winds g s γ) :
    S17.Winds g s δ := by
  rcases hγ with ⟨_, hr, hR, hband, hcross⟩
  refine ⟨hδ, hr, hR, ?_, ?_⟩
  · intro t
    obtain ⟨a, ha⟩ := he ▸ (mem_range_self t : δ t ∈ range δ)
    rw [← ha]
    exact hband a
  · intro p hp hq
    obtain ⟨a,b,hab⟩ := hcross p hp hq
    obtain ⟨c,hc⟩ := he.symm ▸ (mem_range_self b : γ b ∈ range γ)
    exact ⟨a,c,hab.trans (congrArg Subtype.val hc).symm⟩

theorem PrimalReaders_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) : I01.PrimalReaders := by
  intro Ω _ x hx q T
  refine ⟨measurableReader x.index x.finite hx q T, ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro ω j w hw
    have hc := h1 _ (x.finite j ω) q w hw
    exact ⟨hc.1, hc.2.1, hc.2.2.1, h2 _ (x.finite j ω) q w hw⟩
  · intro ω j w hw
    exact (h1 _ (x.finite j ω) q w hw).2.2.2
  · intro ω j u v hu hv huv
    exact h3 _ (x.finite j ω) q u v hu hv huv
  · intro ω j u v hu hv huv
    exact h4 _ (x.finite j ω) q u v hu hv huv
  · intro ω j u g s hu hw
    obtain ⟨γ, hγ, hg, hr⟩ := h5 _ (x.finite j ω) q u g s hu hw
    obtain ⟨v, hv, hvs, he, hn⟩ := h6 _ (x.finite j ω) q u hu γ hγ hr
    exact ⟨v,hv,hvs,winds_of_range hvs.1 he hg,he.subset.trans hr,hn⟩

#print axioms PrimalReaders_plan
end CriticalFK.P502
