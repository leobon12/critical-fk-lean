import CriticalFK.P1831Defs

/-! P1831, after P704Settled, for the repaired history. The settled events form a sigma algebra, so countably many settled variables are settled together. By induction
on the address the whole tree is settled as soon as the roots and one step are (`tree_settled`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1831
open I01 P704

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem settled_compl {A : Set Ω} (h : SettledSet x A) : SettledSet x Aᶜ := by
  intro ε hε
  obtain ⟨c, G, hc, hf, hG, h⟩ := h ε hε
  refine ⟨c, fun i v => 1 - G i v, hc, hf, fun i => ⟨continuous_const.sub (hG i).1, fun v => ?_⟩, h.mono fun j hj => ?_⟩
  · have := (hG i).2 v; constructor <;> linarith
  · convert hj using 5 with p
    by_cases hp : p.1 ∈ A
    · simp [hp, abs_sub_comm]
    · simp only [hp, mem_compl_iff, not_false_eq_true, indicator_of_mem, indicator_of_notMem]
      rw [show (1 : ℝ) - (1 - G (c (label .marks x p.1)) (historyAt x j p)) = -(0 - G (c (label .marks x p.1)) (historyAt x j p)) by ring,
        abs_neg]

theorem settled_union {A B : Set Ω} (hA : SettledSet x A) (hB : SettledSet x B) : SettledSet x (A ∪ B) := by
  intro ε hε
  obtain ⟨c, G', hc, hf, hG, h⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨d, H', hd, hf', hH, h'⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨fun v => Nat.pair (c v) (d v), fun i v => max (G' i.unpair.1 v) (H' i.unpair.2 v),
    (measurable_of_countable fun p : ℕ × ℕ => Nat.pair p.1 p.2).comp (hc.prodMk hd), ?_, fun i =>
    ⟨(hG _).1.max (hH _).1, fun v => ⟨le_max_of_le_left ((hG _).2 v).1, max_le ((hG _).2 v).2 ((hH _).2 v).2⟩⟩, ?_⟩
  · refine ((hf.prod hf').image fun p => Nat.pair p.1 p.2).subset ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨(c v,d v), ⟨mem_range_self v, mem_range_self v⟩, rfl⟩
  simp only [Nat.unpair_pair]
  filter_upwards [h, h'] with j a b
  have hs : {p : Ω × Pool | ε < |(A ∪ B).indicator (fun _ => (1 : ℝ)) p.1 - max (G' (c (label .marks x p.1)) (historyAt x j p)) (H' (d (label .marks x p.1)) (historyAt x j p))|} ⊆
      {p | ε / 2 < |A.indicator (fun _ => (1 : ℝ)) p.1 - G' (c (label .marks x p.1)) (historyAt x j p)|} ∪
      {p | ε / 2 < |B.indicator (fun _ => (1 : ℝ)) p.1 - H' (d (label .marks x p.1)) (historyAt x j p)|} := by
    intro p hp
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn hp
    have e : (A ∪ B).indicator (fun _ => (1 : ℝ)) p.1 =
        max (A.indicator (fun _ => (1 : ℝ)) p.1) (B.indicator (fun _ => (1 : ℝ)) p.1) := by
      by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.1 ∈ B <;> simp [h1, h2]
    rw [e] at hp
    have := abs_max_sub_max_le_max (A.indicator (fun _ => (1 : ℝ)) p.1) (B.indicator (fun _ => (1 : ℝ)) p.1)
      (G' (c (label .marks x p.1)) (historyAt x j p)) (H' (d (label .marks x p.1)) (historyAt x j p))
    have := max_le hn.1 hn.2
    linarith
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add a b).trans ?_))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Settled sets are closed under approximation. -/
theorem settled_approx [IsProbabilityMeasure x.primary.law] {A : Set Ω}
    (h : ∀ ε : ℝ, 0 < ε → ∃ B, SettledSet x B ∧ x.primary.law (symmDiff A B) ≤ ENNReal.ofReal ε) : SettledSet x A := by
  intro ε hε
  obtain ⟨B, hB, hm⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨c, G, hc, hf, hG, h'⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨c, G, hc, hf, hG, h'.mono fun j hj => ?_⟩
  have hs : {p : Ω × Pool | ε < |A.indicator (fun _ => (1 : ℝ)) p.1 - G (c (label .marks x p.1)) (historyAt x j p)|} ⊆
      Prod.fst ⁻¹' (symmDiff A B) ∪ {p | ε / 2 < |B.indicator (fun _ => (1 : ℝ)) p.1 - G (c (label .marks x p.1)) (historyAt x j p)|} := by
    intro p hp
    by_cases hd : p.1 ∈ symmDiff A B
    · exact Or.inl hd
    · refine Or.inr ?_
      have e : A.indicator (fun _ => (1 : ℝ)) p.1 = B.indicator (fun _ => (1 : ℝ)) p.1 := by
        rw [Set.mem_symmDiff] at hd
        by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.1 ∈ B <;> simp_all
      simp only [mem_ofPred_eq] at hp ⊢
      rw [← e]; linarith
  have hq : pooledLaw x (Prod.fst ⁻¹' symmDiff A B) ≤ x.primary.law (symmDiff A B) := by
    have q : Measure.QuasiMeasurePreserving Prod.fst (pooledLaw x) x.primary.law := Measure.quasiMeasurePreserving_fst
    have hle := Measure.le_map_apply (μ := pooledLaw x) measurable_fst.aemeasurable (symmDiff A B)
    rwa [show (pooledLaw x).map Prod.fst = x.primary.law by rw [pooledLaw, Measure.map_fst_prod]; simp] at hle
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add (hq.trans hm) hj).trans ?_))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem settled_empty : SettledSet x ∅ := fun ε hε =>
  ⟨fun _ => 0, fun _ _ => 0, measurable_const, by simp, fun _ => ⟨continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩, Eventually.of_forall fun j => by
    simp [hε.not_gt]⟩

theorem settled_iUnion [IsProbabilityMeasure x.primary.law] {A : ℕ → Set Ω}
    (hm : ∀ n, NullMeasurableSet (A n) x.primary.law) (h : ∀ n, SettledSet x (A n)) : SettledSet x (⋃ n, A n) := by
  have hacc (N : ℕ) : SettledSet x (accumulate A N) := by
    induction N with
    | zero => simpa [accumulate] using h 0
    | succ N ih => rw [accumulate_succ]; exact settled_union ih (h _)
  refine settled_approx fun ε hε => ?_
  have hs (N : ℕ) : accumulate A N ⊆ ⋃ n, A n := accumulate_subset_iUnion N
  have hn (N : ℕ) : NullMeasurableSet (accumulate A N) x.primary.law := by
    unfold accumulate
    exact NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hm n
  have ht : Tendsto (fun N => x.primary.law (⋃ n, A n) - x.primary.law (accumulate A N)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_measure_iUnion_accumulate (μ := x.primary.law) (s := A))
      (Or.inl (measure_ne_top x.primary.law (⋃ n, A n)))
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨_, hacc N, ?_⟩
  rw [symmDiff_of_ge (hs N), measure_sdiff (hs N) (hn N) (measure_ne_top _ _)]
  exact hN.le

/-- The sigma algebra of the settled events. -/
@[reducible] def settledSpace (x : RawSurfaceData Ω) [IsProbabilityMeasure x.primary.law] : MeasurableSpace Ω where
  MeasurableSet' A := NullMeasurableSet A x.primary.law ∧ SettledSet x A
  measurableSet_empty := ⟨MeasurableSet.empty.nullMeasurableSet, settled_empty⟩
  measurableSet_compl _ h := ⟨h.1.compl, settled_compl h.2⟩
  measurableSet_iUnion _ h := ⟨NullMeasurableSet.iUnion fun n => (h n).1, settled_iUnion (fun n => (h n).1) fun n => (h n).2⟩

private theorem pair_measurable {O E F : Type} (m : MeasurableSpace O) [MeasurableSpace E] [MeasurableSpace F] {f : O → E}
    {k : O → F} (h : Measurable[m] f) (h' : Measurable[m] k) : Measurable[m] fun o => (f o,k o) := h.prodMk h'

private theorem pi_measurable {O E ι : Type} (m : MeasurableSpace O) [MeasurableSpace E] {f : O → ι → E}
    (h : ∀ i, Measurable[m] fun o => f o i) : Measurable[m] f := Measurable.of_eval h

section Functions
variable [IsProbabilityMeasure x.primary.law] {E F : Type} [MeasurableSpace E] [MeasurableSpace F]

theorem settled_iff {f : Ω → E} : Settled x f ↔ Measurable[settledSpace x] f := Iff.rfl

theorem Settled.comp {f : Ω → E} (h : Settled x f) {k : E → F} (hk : Measurable k) : Settled x fun ω => k (f ω) :=
  hk.comp (settled_iff.1 h)

theorem Settled.prod {f : Ω → E} {k : Ω → F} (h : Settled x f) (h' : Settled x k) : Settled x fun ω => (f ω,k ω) :=
  pair_measurable _ (settled_iff.1 h) (settled_iff.1 h')

theorem settled_pi {ι : Type} [Countable ι] {f : Ω → ι → E} (h : ∀ i, Settled x fun ω => f ω i) : Settled x f :=
  pi_measurable _ fun i => settled_iff.1 (h i)

end Functions

/-! Induction on the address. -/

theorem steps_settled [IsProbabilityMeasure x.primary.law] (hb : Settled x (cellRead x [])) (hr : Settled x (cellRead x [0]))
    (hs : ∀ a s, Settled x (past x a) → Settled x (step x a s)) (a : S12.Address) :
    Settled x (fun ω => (x.primary.limit ω).tree a) ∧ Settled x (cellRead x a) ∧
      ∀ k, Settled x (cellRead x (childAddress a k)) := by
  induction hn : a.length using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    subst hn
    have hc : Settled x (cellRead x a) := by
      by_cases h : a = []
      · rwa [h]
      by_cases h0 : a = [0]
      · rwa [h0]
      obtain ⟨b, k, e, i, hi, hb'⟩ := child_or_root a h h0
      rw [e]
      exact (ih b.length (by rw [hb', List.length_take]; omega) b rfl).2.2 k
    have hp : Settled x (past x a) := by
      refine Settled.prod (settled_pi fun i => ?_) (settled_pi fun i => ?_)
      · exact (ih _ (by rw [List.length_take]; omega) (a.take i) rfl).1
      · by_cases hi : i.val < a.length
        · exact (ih _ (by rw [List.length_take]; omega) (a.take i) rfl).2.1
        · rw [show a.take i = a from List.take_of_length_le (not_lt.1 hi)]; exact hc
    let d : (Unit ⊕ S12.PrimaryNode) × (ℕ → ℕ → Bool) := (.inl (),fun _ _ => false)
    have hj : Settled x fun ω => ((x.primary.limit ω).tree a,fun k => cellRead x (childAddress a k) ω) := by
      let Q := Unit ⊕ ((Unit ⊕ S12.PrimaryNode) × (ℕ → ℕ → Bool))
      let u : Q → (Unit ⊕ S12.PrimaryNode) × (ℕ → ℕ → Bool) := Sum.elim (fun _ => d) id
      let m : Q × Q → (Unit ⊕ S12.PrimaryNode) × (ℕ → ℕ → Bool) := fun v => if v.1 ∈ range Sum.inl then u v.2 else u v.1
      have hu : Measurable u := Measurable.sumElim measurable_const measurable_id
      have hm : Measurable m :=
        Measurable.ite (measurable_fst measurableSet_range_inl) (hu.comp measurable_snd) (hu.comp measurable_fst)
      have := (Settled.prod (hs a true hp) (hs a false hp)).comp hm
      convert this using 2 with ω
      by_cases hz : nodeSource ((x.primary.limit ω).tree a) = 0 <;> simp [m, u, step, hz]
    exact ⟨hj.comp measurable_fst, hc, fun k => (hj.comp measurable_snd).comp (measurable_pi_apply k)⟩

/-- The whole tree is settled. -/
theorem tree_settled [IsProbabilityMeasure x.primary.law] (hb : Settled x (cellRead x [])) (hr : Settled x (cellRead x [0]))
    (hs : ∀ a s, Settled x (past x a) → Settled x (step x a s)) : Settled x fun ω => (x.primary.limit ω).tree :=
  settled_pi fun a => (steps_settled hb hr hs a).1

end CriticalFK.P1831
