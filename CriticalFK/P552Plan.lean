import CriticalFK.P552PlanDefs

/-! Five independent obligations: row limits, interface localization,
sequential coverage, and one finite measurable decoder for each cost. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P552

/-- Identify the normalized limit of each listed transport, including constants.
P552.compiledRow_liminf is a sufficient route via its used coordinate limits;
unused-coordinate convergence is not required. Use PrimaryLabels/Requests and
the marked ring estimates in I01DefsPrimaryExtraction/I01DefsRetention.
Full RingBalance alone does not control slices: justify those estimates and
the common-extraction limit, not just convergence in law. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω),
    I01.IsMarkedPrimaryExtraction p → ∀ c : I01.FiniteChartCode, c.Compilable → ∀ bound,
      ∀ᵐ z ∂I01.limitChartMeasure p c bound, ∀ (b : Fin c.blocks) s t rev k,
        I01.SlotRowQuery.transport s t rev k ∈ c.rows[b] →
        liminf (fun j => (I01.branchValue p c z s t rev k j : ℝ) / p.scale j) atTop =
          (I01.compiledRow c (.transport s t rev k)).compile.macroscopic
            (fun i => I01.limitCoordinate p c z i)

/-- Localize the source and consumer interfaces of a listed transport.
Use realized_rows (P552Cases), retentionGroups and finite interface traces.
Compactness of the protected set passes its eventual intersections to a
limit piece; limit completeness then puts its whole cell in the buffer.
Treat empty interfaces and the chartBuffers index cast explicitly.
No coordinate convergence or decoder is needed. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    ∀ (c : I01.FiniteChartCode) (z : Ω × I01.MosaicMarks),
      I01.RetainedChart p buffers c z →
      (∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2) →
      ∀ (b : Fin c.blocks) s t rev k,
        I01.SlotRowQuery.transport s t rev k ∈ c.rows[b] →
        I01.interfaceArc p c z s ⊆ (I01.chartBuffers buffers c).buffer b ∧
        I01.interfaceArc p c z t ⊆ (I01.chartBuffers buffers c).buffer b

/-- Transfer protected coverage to every convergent realization sequence.
Use the cell/star distance coordinates of realizedMacro (I01DefsLocalCases),
compactness and the positive margin from inner to the complement of protection.
The finitely many unretained cells stay away from the inner compact; global
mosaic coverage and stars supply every flag there. This is uniform in tests.
No law convergence, coordinate limits or decoder is used. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (L : I01.BlockLimits Ω) B (buffers : S12.PrivateBuffers B ST1.Sphere),
    buffers.Separated → ∀ (c : I01.FiniteChartCode) (z : Ω × I01.MosaicMarks),
      I01.RetainedChart p buffers c z →
      (∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2) →
      ∀ seq : ℕ → I01.ChartRealization,
        (∀ n, c.Realized (seq n).sample (seq n).scale (seq n).marks) →
        Tendsto (fun n => (seq n).scale) atTop atTop →
        Tendsto (fun n => I01.realizedMacro c (seq n)) atTop
          (𝓝 (I01.limitMacro p L c z)) →
        ∀ᶠ n in atTop, InnerCovered c (I01.chartBuffers buffers c).inner (seq n)

/-- Build the finite primal-cost decoder on raw pieces and exact row values.
Use U7.6a/U7.8a for boundary occurrences, S12.U7_9b for vertex identifications,
and compiledProgram_exact for the supplied integers. Enumerate intrinsic
WalkCode paths and their lengths; P502Observations/P502ObservationTopology
supply the countable open-test measurability method. Prove equality whenever
InnerCovered holds; there is no limit argument here. -/
def Gap4 : Prop :=
  ∀ B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    ∀ c : I01.FiniteChartCode, c.Compilable →
      ∃ read : Decoder c, Measurable read ∧
        ∀ r : I01.ChartRealization, c.Realized r.sample r.scale r.marks →
          InnerCovered c (I01.chartBuffers buffers c).inner r →
          ∀ b k, primalIndex k →
            read (decoderInput c r) b k =
              I01.buffered ((I01.chartBuffers buffers c).inner b) r k

/-- Build the finite extremal-length decoder from the placed flag charts.
Reconstruct the conformal structure on the covered region from intrinsic
triangles and seam incidences in PieceRaw (I01DefsLocalReadouts). Use the
variational definition in S15DefsExtremal and countable open tests as in
P502Observations/P535Budgets to obtain a Borel reader, with a defined value
off valid raw inputs. No primal paths or limit argument. -/
def Gap5 : Prop :=
  ∀ B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    ∀ c : I01.FiniteChartCode, c.Compilable →
      ∃ read : Decoder c, Measurable read ∧
        ∀ r : I01.ChartRealization, c.Realized r.sample r.scale r.marks →
          InnerCovered c (I01.chartBuffers buffers c).inner r →
          ∀ b k, ¬ primalIndex k →
            read (decoderInput c r) b k =
              I01.buffered ((I01.chartBuffers buffers c).inner b) r k

theorem U7_9a_plan (hm : I01.RetainedChartMeasurable)
    (h1 : Gap1) (h2 : Gap2) : I01.U7_9a := by
  intro Ω _ p F L B buffers hb hp c bound
  change ∀ᵐ z ∂I01.compiledChartLaw p buffers (Encodable.encode (c,bound)), _
  have hi : I01.chartIndex (Encodable.encode (c,bound)) = (c,bound) := by
    simp [I01.chartIndex]
  by_cases hc : c.Compilable
  · have hlim : ∀ᵐ z ∂I01.compiledChartLaw p buffers (Encodable.encode (c,bound)),
        ∀ (b : Fin c.blocks) s t rev k,
          I01.SlotRowQuery.transport s t rev k ∈ c.rows[b] →
          liminf (fun j => (I01.branchValue p c z s t rev k j : ℝ) / p.scale j) atTop =
            (I01.compiledRow c (.transport s t rev k)).compile.macroscopic
              (fun i => I01.limitCoordinate p c z i) := by
      rw [I01.compiledChartLaw, hi, ite_eq_left hc]
      exact ae_restrict_of_ae (h1 Ω p hp.1 c hc bound)
    filter_upwards [compiledChartLaw_support hm p F L hp buffers hb c bound hc, hlim]
      with z hz hlim
    intro b v hv _
    have hkept := viableCases_kept p c hc b z v hv
    obtain ⟨q, hq, hv⟩ := List.mem_filterMap.mp hv
    cases q <;> simp only at hv
    all_goals try contradiction
    case transport s t rev k =>
      simp only [Option.some.injEq] at hv
      subst v
      have hlocal := h2 Ω p B buffers hb c z hz.1 hz.2 b s t rev k hq
      refine ⟨hkept, fun u _ => viableCase_points_eq p c b z s t rev k u,
        ⟨hlocal.1, hlocal.2, hlocal.1⟩, ?_⟩
      exact viableCase_accounting_of_row p c b z s t rev k (hlim b s t rev k hq)
  · rw [I01.compiledChartLaw, hi, ite_eq_right hc]
    simp

theorem P7_9_readouts_plan (hm : I01.RetainedChartMeasurable)
    (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) : I01.P7_9_readouts := by
  intro Ω _ p F L B buffers hb hp c bound
  by_cases hc : c.Compilable
  · obtain ⟨rd, hd, hrd⟩ := h4 B buffers hb c hc
    obtain ⟨re, he, hre⟩ := h5 B buffers hb c hc
    let read : ℕ × DecoderInput c → Fin c.blocks → ℕ → ℝ≥0∞ :=
      fun x b k => if primalIndex k then rd x.2 b k else re x.2 b k
    refine ⟨read, ?_, measurable_const, ?_⟩
    · apply Measurable.of_eval
      intro b
      apply Measurable.of_eval
      intro k
      by_cases hk : primalIndex k
      · simpa only [read, ite_eq_left hk, Function.comp_def] using
          ((measurable_pi_apply k).comp ((measurable_pi_apply b).comp hd)).comp measurable_snd
      · simpa only [read, ite_eq_right hk, Function.comp_def] using
          ((measurable_pi_apply k).comp ((measurable_pi_apply b).comp he)).comp measurable_snd
    · filter_upwards [compiledChartLaw_support hm p F L hp buffers hb c bound hc] with z hz
      intro seq hseq hscale hmacro
      filter_upwards [h3 Ω p L B buffers hb c z hz.1 hz.2 seq hseq hscale hmacro]
        with n hn
      funext b k
      change (if primalIndex k then rd (decoderInput c (seq n)) b k
        else re (decoderInput c (seq n)) b k) = _
      by_cases hk : primalIndex k
      · rw [ite_eq_left hk]
        exact hrd (seq n) (hseq n) hn b k hk
      · rw [ite_eq_right hk]
        exact hre (seq n) (hseq n) hn b k hk
  · refine ⟨fun _ _ _ => 0, measurable_const, measurable_const, ?_⟩
    change ∀ᵐ z ∂I01.compiledChartLaw p buffers (Encodable.encode (c,bound)), _
    have hi : I01.chartIndex (Encodable.encode (c,bound)) = (c,bound) := by
      simp [I01.chartIndex]
    rw [I01.compiledChartLaw, hi, ite_eq_right hc]
    simp only [MeasureTheory.ae_zero, Filter.eventually_bot]

theorem P7_9_plan (hm : I01.RetainedChartMeasurable)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) : I01.P7_9 :=
  P7_9_of (P7_9_readouts_plan hm h3 h4 h5) (U7_9a_plan hm h1 h2)

#print axioms U7_9a_plan
#print axioms P7_9_readouts_plan
#print axioms P7_9_plan

end CriticalFK.P552
