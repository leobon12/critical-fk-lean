import CriticalFK.P206Coding
import CriticalFK.P202Measurable
import CriticalFK.S11DefsCallers
import CriticalFK.P223FiniteRange

/-! Open sets, layers and cell patterns are standard Borel spaces. -/
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11

abbrev BallIx := (ℚ × ℚ) × ℚ
def bset (i : BallIx) : Set ℂ := Metric.closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ)
def wcode (W : Window) (i : BallIx) : Bool := decide (0 < i.2 ∧ bset i ⊆ points W)
def wdecode (f : BallIx → Bool) : Window :=
  ⨆ i : BallIx, if f i = true then win (Metric.ball (MoT.S05M2.rpt i.1) (i.2 : ℝ)) else ⊥

theorem measurable_wcode : Measurable wcode := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have h : MeasurableSet {W : Window | bset i ⊆ points W} :=
    MoT.S05M2.meas_ball measurable_id _ _
  simpa only [wcode, preimage, mem_singleton_iff, decide_eq_true_eq] using!
    (MeasurableSet.const (0 < i.2)).inter h

theorem dense_rpt' : DenseRange MoT.S05M2.rpt := by
  have h : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
    Complex.equivRealProdCLM.symm.continuous

theorem wdecode_wcode (W : Window) : wdecode (wcode W) = W := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    split_ifs with h
    · have h' : 0 < i.2 ∧ bset i ⊆ points W := of_decide_eq_true h
      exact fun x hx => h'.2 (Metric.ball_subset_closedBall (interior_subset hx))
    · exact bot_le
  · intro x hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.isOpen x hx
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
    obtain ⟨q, hq⟩ := dense_rpt'.exists_dist_lt x (show (0 : ℝ) < r from hr0)
    have hc : wcode W (q, r) = true := by
      refine decide_eq_true ⟨by exact_mod_cast hr0, fun y hy => hb ?_⟩
      have h1 : dist y (MoT.S05M2.rpt q) ≤ r := Metric.mem_closedBall.1 hy
      rw [Metric.mem_ball]
      calc dist y x ≤ dist y (MoT.S05M2.rpt q) + dist (MoT.S05M2.rpt q) x := dist_triangle _ _ _
        _ < ε := by rw [dist_comm (MoT.S05M2.rpt q) x]; linarith
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨(q, r), ?_⟩
    rw [if_pos hc]
    change x ∈ interior (Metric.ball _ _)
    rw [Metric.isOpen_ball.interior_eq]
    exact hq

theorem measurable_wdecode : Measurable wdecode := by
  rw [MoT.S05M2.measurable_window_iff]
  intro q r _
  let O (i : BallIx) : Set ℂ := Metric.ball (MoT.S05M2.rpt i.1) (i.2 : ℝ)
  have hp (f : BallIx → Bool) : points (wdecode f) = ⋃ i, ⋃ (_ : f i = true), O i := by
    ext x
    change x ∈ wdecode f ↔ _
    simp only [wdecode, TopologicalSpace.Opens.mem_iSup, mem_iUnion, exists_prop]
    refine exists_congr fun i => ?_
    split_ifs with h
    · simp only [h, true_and]
      change x ∈ interior (O i) ↔ _
      rw [Metric.isOpen_ball.interior_eq]
    · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h'.1 h⟩
  have he : {f : BallIx → Bool | Metric.closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points (wdecode f)} =
      ⋃ F : Finset BallIx, {f | Metric.closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ ⋃ i ∈ F, O i} ∩
        {f | ∀ i ∈ F, f i = true} := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      rw [hp] at h
      have h' : Metric.closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆
          ⋃ i : {i // f i = true}, O i := by
        simpa only [iUnion_subtype] using h
      obtain ⟨F, hF⟩ := (isCompact_closedBall _ _).elim_finite_subcover _
        (fun i : {i // f i = true} => Metric.isOpen_ball) h'
      refine ⟨F.map (Function.Embedding.subtype _), fun x hx => ?_, fun i hi => ?_⟩
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hF hx)
        exact mem_iUnion₂.2 ⟨i, Finset.mem_map_of_mem _ hi, hxi⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi
        exact j.2
    · rintro ⟨F, h1, h2⟩ x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h1 hx)
      rw [hp]
      exact mem_iUnion₂.2 ⟨i, h2 i hi, hxi⟩
  rw [he]
  refine MeasurableSet.iUnion fun F => (MeasurableSet.const _).inter ?_
  have : {f : BallIx → Bool | ∀ i ∈ F, f i = true} = ⋂ i ∈ F, {f | f i = true} := by
    ext f; simp
  rw [this]
  exact MeasurableSet.biInter F.countable_toSet fun i _ =>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const

theorem window_standardBorel : StandardBorelSpace Window :=
  P206.standardBorel_retract measurable_wcode measurable_wdecode wdecode_wcode

/-- A layer is the open complement of its trace with its labels. -/
def lcode (A : Layer) : Window × (ℕ → ℝ) := (win A.traceᶜ, A.label)
def ldecode (p : Window × (ℕ → ℝ)) : Layer := ⟨⟨(points p.1)ᶜ, p.1.isOpen.isClosed_compl⟩, p.2⟩

theorem measurable_lcode : Measurable lcode :=
  (MoT.S05M2.measurable_off_hits (fun A : Layer => A.closed.isClosed)
    fun _ _ _ => P202.measurable_layer_hit_closedBall _ _).prodMk P202.measurable_label

theorem ldecode_lcode (A : Layer) : ldecode (lcode A) = A := by
  have h : points (win A.traceᶜ) = A.traceᶜ := A.closed.isClosed.isOpen_compl.interior_eq
  rcases A with ⟨A, l⟩
  simp only [ldecode, lcode, Layer.mk.injEq, and_true]
  apply TopologicalSpace.Closeds.ext
  change (points (win (A : Set ℂ)ᶜ))ᶜ = (A : Set ℂ)
  exact (congrArg compl h).trans (compl_compl _)

theorem measurable_ldecode : Measurable ldecode := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap ldecode (MeasurableSpace.comap Layer.trace planeHitting ⊔
    MeasurableSpace.comap Layer.label inferInstance) ≤ _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  refine sup_le ?_ (measurable_iff_comap_le.1 measurable_snd)
  rw [← measurable_iff_comap_le]
  refine @measurable_generateFrom _ _ _ _ _ ?_
  rintro _ ⟨O, hO, rfl⟩
  have h : MeasurableSet {W : Window | (O \ points W).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩
  have : MeasurableSet ((Prod.fst : Window × (ℕ → ℝ) → Window) ⁻¹'
      {W : Window | (O \ points W).Nonempty}) := measurable_fst h
  convert this using 1
  ext p
  change ((points p.1)ᶜ ∩ O).Nonempty ↔ (O \ points p.1).Nonempty
  rw [inter_comm]; rfl

theorem layer_standardBorel : StandardBorelSpace Layer := by
  let _ := window_standardBorel
  exact P206.standardBorel_retract measurable_lcode measurable_ldecode ldecode_lcode

abbrev PatternTuple := Window × Layer × (Fin 2 → Layer) × (Fin 2 → ℕ → ℕ → Bool) × Bool ×
  Fin 3 × List (Option ℤ)
def pcode (p : CellPattern) : PatternTuple :=
  (p.domain, p.rim, p.layers, p.grouping, p.side, p.kind, p.relativeDepth)
def pdecode (t : PatternTuple) : CellPattern :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩

theorem measurable_pcode : Measurable pcode := comap_measurable _
theorem measurable_pdecode : Measurable pdecode := measurable_comap_iff.2 measurable_id

theorem pattern_standardBorel : StandardBorelSpace CellPattern := by
  let _ := window_standardBorel
  let _ := layer_standardBorel
  exact P206.standardBorel_retract measurable_pcode measurable_pdecode fun _ => rfl

end CriticalFK.P223
