import CriticalFK.P369Budgets

/-! P368. Countably many coded port instructions decide the upper comparison. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P368
open S17

/-! ### A countable family of instructions -/

/-- Finite families of sets of a countable basis. -/
abbrev BasisCode (O : Window) := Finset (TopologicalSpace.countableBasis O)

def codeSet {O : Window} (F : BasisCode O) : Set O := ⋃ s ∈ F, (s : Set O)

theorem codeSet_open {O : Window} (F : BasisCode O) : IsOpen (codeSet F) :=
  isOpen_biUnion fun s _ => TopologicalSpace.isOpen_of_mem_countableBasis s.2

abbrev Code (O : Window) :=
  Σ n : ℕ, (Fin (n + 1) → BasisCode O) × (Fin n → BasisCode O)

def decode {O : Window} (c : Code O) : PortInstruction O :=
  ⟨c.1, fun i => codeSet (c.2.1 i), fun i => codeSet (c.2.2 i)⟩

theorem decode_open {O : Window} (c : Code O) : (decode c).IsOpen :=
  ⟨fun i => codeSet_open (c.2.1 i), fun i => codeSet_open (c.2.2 i)⟩

theorem exists_code {O : Window} {S V : Set O} (hS : IsCompact S) (hV : IsOpen V) (h : S ⊆ V) :
    ∃ F : BasisCode O, S ⊆ codeSet F ∧ codeSet F ⊆ V := by
  have hB := TopologicalSpace.isBasis_countableBasis O
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover
    (fun s : {s : TopologicalSpace.countableBasis O // (s : Set O) ⊆ V} => ((s.1 : Set O)))
    (fun s => hB.isOpen s.1.2) (fun x hx => by
      obtain ⟨s, hs, hxs, hsV⟩ := hB.exists_subset_of_mem_open (h hx) hV
      exact mem_iUnion.2 ⟨⟨⟨s, hs⟩, hsV⟩, hxs⟩)
  refine ⟨t.map (Function.Embedding.subtype _), fun x hx => ?_, ?_⟩
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨s.1, Finset.mem_map_of_mem _ hs, hxs⟩
  · refine iUnion₂_subset fun s hs => ?_
    obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hs
    exact s'.2

theorem exists_margin {X : Type*} [MetricSpace X] {S V : Set X} (hS : IsCompact S)
    (hV : IsOpen V) (h : S ⊆ V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ S, Metric.closedBall x r ⊆ V := by
  obtain ⟨δ, hδ, hs⟩ := hS.exists_cthickening_subset_open hV h
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr x hx
  exact (Metric.closedBall_subset_closedBall hr.2).trans
    ((Metric.closedBall_subset_cthickening hx δ).trans hs)

/-- By compactness, following an open instruction already gives a positive clearance. -/
theorem strictly_of_follows {X : Type*} [MetricSpace X] {p : PortInstruction X} (hp : p.IsOpen)
    {γ : C(unitInterval, X)} (h : Follows p γ) : StrictlyFollows p γ := by
  obtain ⟨t, hm, h0, h1, hport, htube⟩ := h
  have e1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ ({γ (t i)} : Set X),
      Metric.closedBall x r ⊆ p.port i :=
    eventually_all.2 fun i => exists_margin isCompact_singleton (hp.1 i)
      (singleton_subset_iff.2 (hport i))
  have e2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin p.segments,
      ∀ x ∈ γ '' Icc (t i.castSucc) (t i.succ), Metric.closedBall x r ⊆ p.tube i :=
    eventually_all.2 fun i => exists_margin (isCompact_Icc.image γ.continuous) (hp.2 i)
      (image_subset_iff.2 (htube i))
  obtain ⟨r, ⟨h1', h2'⟩, hr⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  exact ⟨hp, r, hr, t, hm, h0, h1, fun i => h1' i _ rfl,
    fun i s hs => h2' i _ (mem_image_of_mem _ hs)⟩

theorem follows_of_strictly {X : Type*} [MetricSpace X] {p : PortInstruction X}
    {γ : C(unitInterval, X)} (h : StrictlyFollows p γ) : Follows p γ := by
  obtain ⟨-, r, hr, t, hm, h0, h1, hport, htube⟩ := h
  exact ⟨t, hm, h0, h1, fun i => hport i (Metric.mem_closedBall_self hr.le),
    fun i s hs => htube i s hs (Metric.mem_closedBall_self hr.le)⟩

/-- A coded instruction between a curve and any open instruction which it follows. -/
theorem exists_decode {O : Window} {p : PortInstruction O} {γ : C(unitInterval, O)}
    (h : StrictlyFollows p γ) : ∃ c : Code O, StrictlyFollows (decode c) γ ∧
      ∀ γ' : C(unitInterval, O), Follows (decode c) γ' → Follows p γ' := by
  obtain ⟨t, hm, h0, h1, hport, htube⟩ := follows_of_strictly h
  choose A hA hA' using fun i => exists_code isCompact_singleton (h.1.1 i)
    (singleton_subset_iff.2 (hport i))
  choose B hB hB' using fun i : Fin p.segments => exists_code
    (isCompact_Icc.image γ.continuous) (h.1.2 i) (image_subset_iff.2 (htube i))
  refine ⟨⟨p.segments, A, B⟩, strictly_of_follows (decode_open _) ⟨t, hm, h0, h1,
    fun i => hA i rfl, fun i s hs => hB i (mem_image_of_mem _ hs)⟩, ?_⟩
  rintro γ' ⟨t', hm', h0', h1', hport', htube'⟩
  exact ⟨t', hm', h0', h1', fun i => hA' i (hport' i), fun i s hs => hB' i (htube' i s hs)⟩

theorem isOpen_strictly {X : Type*} [MetricSpace X] (p : PortInstruction X) :
    IsOpen {γ : C(unitInterval, X) | StrictlyFollows p γ} := by
  rw [Metric.isOpen_iff]
  rintro γ ⟨hp, r, hr, t, hm, h0, h1, hport, htube⟩
  refine ⟨r / 2, half_pos hr, fun γ' hγ => ⟨hp, r / 2, half_pos hr, t, hm, h0, h1, ?_, ?_⟩⟩
  all_goals
    have hd : ∀ s, Metric.closedBall (γ' s) (r / 2) ⊆ Metric.closedBall (γ s) r := fun s =>
      Metric.closedBall_subset_closedBall' (by
        have := (ContinuousMap.dist_apply_le_dist (f := γ') (g := γ) s).trans
          (Metric.mem_ball.1 hγ).le
        linarith)
  · exact fun i => (hd _).trans (hport i)
  · exact fun i s hs => (hd _).trans (htube i s hs)

theorem isOpen_follows {O : Window} (c : Code O) :
    IsOpen {γ : C(unitInterval, O) | Follows (decode c) γ} := by
  have : {γ : C(unitInterval, O) | Follows (decode c) γ} =
      {γ | StrictlyFollows (decode c) γ} := by
    ext γ
    exact ⟨strictly_of_follows (decode_open c), follows_of_strictly⟩
  rw [this]
  exact isOpen_strictly _

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- Countable reduction of the upper comparison. -/
theorem upperAt_iff_code (E : PassageData Ω O W) (d : P02.Distance O) (C : ℝ≥0) (ω : Ω) :
    UpperAt E d C ω ↔ ∀ c : Code O, ∀ γ : C(unitInterval, O), (∃ s t, γ s ≠ γ t) →
      P02.curveLength d γ < ∞ → StrictlyFollows (decode c) γ →
      upperPortBudget E ω (decode c) ≤ (C : ℝ≥0∞) * P02.curveLength d γ := by
  rw [P369.upperAt_iff_budget]
  constructor
  · intro h c γ hn hf hc
    exact h γ hn hf _ hc
  · intro h γ hn hf p hp
    obtain ⟨c, hc, hcp⟩ := exists_decode hp
    refine le_trans ?_ (h c γ hn hf hc)
    refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
    exact iInf_mono fun w => iInf_mono fun _ => le_iInf fun hw => iInf_le _ (hcp _ hw)

end CriticalFK.P368
