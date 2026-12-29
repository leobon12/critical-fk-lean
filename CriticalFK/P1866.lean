import CriticalFK.P1866One

/-! P1866: `P1472.Gap1` and `P1823.Gap4`. The shape of a part of a sweep, a terminal or a bridge is one Borel function of tree and marks: for
all extractions of one kind, and for two given surfaces. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1866
open S08 I01 P1153 P1374 P1160 P1823 P1159 P1819 P599

/-! ## The good pairs of tree and marks -/

/-- Marks are no jump times and no lifetimes. -/
def quietSet : Set P1472.TM := {q | Quiet (limitOf q.1) q.2}

theorem quiet_measurable : MeasurableSet quietSet := by
  have h0 (a : S12.Address) : MeasurableSet {q : P1472.TM | (q.1 a).isRight = true} := by
    have h : MeasurableSet {v : Unit ⊕ S12.PrimaryNode | v.isRight = true} := by
      have : {v : Unit ⊕ S12.PrimaryNode | v.isRight = true} = range Sum.inr := by ext v; cases v <;> simp
      rw [this]; exact measurableSet_range_inr
    exact (show Measurable fun q : P1472.TM => q.1 a from (measurable_pi_apply a).comp measurable_fst) h
  have h1 (lo hi : ℚ) (k : ℕ) (a : S12.Address) : MeasurableSet {q : P1472.TM | P1823.jumpAt q.1 a (mosaicTime q.2 (.mark lo hi k)).toNNReal = 0} :=
    measurableSet_eq_fun (P1472.jump_read a (P1472.mark_measurable lo hi k).real_toNNReal) measurable_const
  have h2 (lo hi : ℚ) (k : ℕ) (a : S12.Address) : MeasurableSet {q : P1472.TM | mosaicTime q.2 (.mark lo hi k) = lifeAt q.1 a} :=
    measurableSet_eq_fun (P1472.mark_measurable lo hi k) ((lifeAt_measurable a).comp measurable_fst)
  have e : quietSet = ⋂ lo : ℚ, ⋂ hi : ℚ, ⋂ k : ℕ, ⋂ (_ : lo < hi), ⋂ a : S12.Address, ({q : P1472.TM | (q.1 a).isRight = true}ᶜ ∪
      ({q | P1823.jumpAt q.1 a (mosaicTime q.2 (.mark lo hi k)).toNNReal = 0} ∩ {q | mosaicTime q.2 (.mark lo hi k) = lifeAt q.1 a}ᶜ)) := by
    ext q
    simp only [quietSet, P1160.Quiet, mem_ofPred_eq, mem_iInter, mem_union, mem_inter_iff, mem_compl_iff]
    refine forall_congr' fun lo => forall_congr' fun hi => forall_congr' fun k => forall_congr' fun _ => forall_congr' fun a => ?_
    change (∀ v, q.1 a = .inr v → _) ↔ _
    cases hv : q.1 a with
    | inl u => simp
    | inr v => simp [P1823.jumpAt, lifeAt, hv]
  rw [e]
  exact .iInter fun lo => .iInter fun hi => .iInter fun k => .iInter fun _ => .iInter fun a =>
    (h0 a).compl.union ((h1 lo hi k a).inter (h2 lo hi k a).compl)

/-- Pairs for which the reading converges. -/
def clean : Set P1472.TM := P1472.Generic ∩ quietSet

theorem clean_measurable : MeasurableSet clean := P1472.generic_measurable.inter quiet_measurable

theorem clean_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : CriticalFK.P1823.Gap3) {κ : SurfaceKind} {Ω : Type}
    [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsMarked κ p) : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ((p.limit z.1).tree, z.2) ∈ clean := by
  obtain ⟨hP, mt, -⟩ := P1468.marked_tree hp
  filter_upwards [P1472.generic_ae h hp, quiet_ae mt ((P1692.base_ae (P1472.kind_of hp) h1 h3).mono fun ω h => h.2)] with z a1 a2
  exact ⟨a1, a2⟩

/-- A sequence of maps with a good limit is sharp. -/
theorem sharp_of {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks} (T : Track c P x t m)
    (hf : Fine t) (hG : (t, m) ∈ clean) (H : ∀ j, Placement (x j)) : Sharp c (seqData P x t H) () m where
  base := (T.fit H).base
  good := fun A => (hf.1 A).good
  quiet := hG.2
  full := (T.fit H).full
  free := fun _ _ hv => P1472.generic_free hG.1 hv
  real := T.real

/-! ## Parts of a block -/

/-- The part is always empty, or its reading settles at every sharp sample. -/
theorem part_cases (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (s t : ℚ) (hr : ∀ r, pieceRequest c b k = some r → isRing r = false) :
    (∀ᶠ P : ℝ in atTop, ∀ x m, refinedCell c b x P m (.inr (k,s,t)) = ∅) ∨ ∃ (i κ : ℕ) (n : S12.Address) (u w : ℚ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks), Sharp c p ω m →
        Settles c p ω m i κ n u w fun j => refinedCell c b (p.finite j ω) (p.scale j) m (.inr (k,s,t)) := by
  cases hq : pieceRequest c b k with
  | none => exact .inl (.of_forall fun P x m => no_piece hq x P m s t)
  | some r =>
    have hq' := hq
    obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.1 hq
    have hc : ∀ x P m, refinedCell c b x P m (.inr (k,s,t)) =
        (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).part s (min t 1) := fun x P m => by
      have h3 : blockPiece c b x P m k = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) := by
        unfold blockPiece
        rw [h1]
        exact P1159.piece_at h2
      simp only [refinedCell, h3, Option.map_some, Option.getD_some]
    simp only [hc]
    clear hc
    generalize min t 1 = t
    have h4 := hr r hq'
    cases r with
    | fresh a => exact .inl (.of_forall fun P x m => rfl)
    | sweep a y z =>
      by_cases h : max s 0 < min t 1
      · exact .inr ⟨i, 1, a, _, _, fun Ω _ p ω m g => sweep_settles g h2 h⟩
      · exact .inl (.of_forall fun P x m => part_empty rfl h)
    | bridge a ε => exact .inr ⟨i, 3, a, 0, 0, fun Ω _ p ω m g => bridge_settles g h2 s t⟩
    | terminal a y => exact .inr ⟨i, 2, a, 0, 0, fun Ω _ p ω m g => terminal_settles g h2 s t⟩
    | face a ε | chunk a ε y z | central y z => simp [isRing] at h4

theorem shapeOf_measurable (κ : ℕ) : Measurable (shapeOf κ) :=
  measurable_const.prodMk (((measurable_of_countable fun n : ℕ => (Encodable.decode (α := S12.Address) n).getD []).comp measurable_fst).prodMk
    measurable_snd)

/-- **One Borel function for the shape** of a part, for all extractions with a tree law below ν. -/
theorem shape_below (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : CriticalFK.P1823.Gap3)
    (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (s t : ℚ) (hr : ∀ r, pieceRequest c b k = some r → isRing r = false)
    (ν : Measure S12.PrimaryInput) [IsFiniteMeasure ν] (hν : ∀ᵐ t ∂ν, Fine t) :
    ∃ g : S12.PrimaryInput × MosaicMarks → Shape, Measurable g ∧ ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
      IsMarked κ p → p.law.map (fun ω => (p.limit ω).tree) ≪ ν → ∀ᵐ z ∂allChartMeasure p c,
        P1823.Follows p z.1 (fun j => refinedCell c b (p.finite j z.1) (p.scale j) z.2 (.inr (k,s,t))) (g ((p.limit z.1).tree, z.2)) := by
  rcases part_cases c b k s t hr with h0 | ⟨i, κ₀, n, u, w, H⟩
  · refine ⟨fun _ => (0, [], 0, 0), measurable_const, fun κ Ω _ p hp _ => .of_forall fun z => ?_⟩
    obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 hp
    exact (X.scale.eventually h0).mono fun j hj => hj _ _
  · obtain ⟨Φ, hΦ, hl⟩ := limit_below h1 h3 c ν hν (reading c i n u w) (reading_measurable c i n u w) clean_measurable
      fun P x t m T hf hG => by
        obtain ⟨y, hy, -⟩ := H Unit _ () m (sharp_of T hf hG fun j => (T.place j).some)
        exact ⟨y, hy⟩
    refine ⟨fun q => shapeOf κ₀ (Φ q), (shapeOf_measurable κ₀).comp hΦ, fun κ Ω _ p hp hac => ?_⟩
    filter_upwards [hl κ Ω p hp hac (clean_ae h1 h3 h hp)] with z ⟨T, hf, hG, ht⟩
    obtain ⟨y, hy, hF⟩ := H Unit _ () z.2 (sharp_of T hf hG (p.placement z.1))
    have e : y = Φ ((p.limit z.1).tree, z.2) := tendsto_nhds_unique hy ht
    rw [e] at hF
    exact hF

/-- The law of the tree of an extraction lives on fine trees. -/
theorem fine_tree (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : IsMarked κ p) : ∀ᵐ t ∂p.law.map (fun ω => (p.limit ω).tree), Fine t := by
  obtain ⟨X, k1, -⟩ := P1468.kind_ae h1 h3 hp
  have := X.prob
  exact fine_law X.tree k1

/-- **`P1472.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1472.Gap1 := by
  intro h κ c _ b k s t hr
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (p : PrimaryData Ω), IsMarked κ p
  · obtain ⟨ν, _, hν⟩ := P1468.tree_law h1 h3 κ
    obtain ⟨Ω₀, _, p₀, hp₀⟩ := hex
    obtain ⟨g, hg, H⟩ := shape_below h1 h3 h c b k s t hr ν (by rw [← hν Ω₀ p₀ hp₀]; exact fine_tree h1 h3 hp₀)
    refine ⟨g, hg, fun Ω _ x hx => ?_⟩
    have hp := marked_of_surface κ x hx
    exact H κ Ω x.primary hp (by rw [hν Ω x.primary hp])
  · exact ⟨fun _ => (0, [], 0, 0), measurable_const, fun Ω _ x hx => absurd ⟨Ω, _, x.primary, marked_of_surface κ x hx⟩ hex⟩

/-- **`P1823.Gap4`.** -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1823.Gap4 := by
  intro h c _ b k s t hr κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy _
  have px := marked_of_surface κ x hx.1
  have py := marked_of_surface κ' y hy.1
  have := (P1468.marked_tree px).1
  have := (P1468.marked_tree py).1
  obtain ⟨g, hg, H⟩ := shape_below h1 h3 h c b k s t hr
    (x.primary.law.map (fun ω => (x.primary.limit ω).tree) + y.primary.law.map fun ω => (y.primary.limit ω).tree)
    (ae_add_measure_iff.2 ⟨fine_tree h1 h3 px, fine_tree h1 h3 py⟩)
  refine ⟨fun v => g (P1621.treeOf v), hg.comp P1621.treeOf_measurable, H κ Ω x.primary px ?_, H κ' Ω' y.primary py ?_⟩
  · exact Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  · exact Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)

end CriticalFK.P1866
#print axioms CriticalFK.P1866.Gap1_of
#print axioms CriticalFK.P1866.Gap4_of
