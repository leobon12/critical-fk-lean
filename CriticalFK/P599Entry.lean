import CriticalFK.I01DefsActualSurface
import CriticalFK.P558Scales

/-! The entry data (S_b,I_b,G_b) are a Borel function of the cut of a chart: the numbering of the
transmitted labels reads countably many yes/no tests. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P599
open I01

theorem onRim_measurable : Measurable onRim := by
  refine measurable_fun_sum measurable_const ?_
  exact measurable_to_bool (by
    have : (fun v : ℝ => decide (v < 1)) ⁻¹' {true} = Iio 1 := by ext; simp
    change MeasurableSet ((fun v : ℝ => decide (v < 1)) ⁻¹' {true})
    rw [this]; exact measurableSet_Iio)

theorem rimCount_measurable (i : ℕ) :
    Measurable fun f : ℕ → Unit ⊕ ℝ => ((List.range i).filter fun l => onRim (f l)).length := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (fun f : ℕ → Unit ⊕ ℝ => ((List.range (i+1)).filter fun l => onRim (f l)).length) =
        fun f => ((List.range i).filter fun l => onRim (f l)).length +
          (if onRim (f i) = true then 1 else 0) := by
      funext f
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases h : onRim (f i) = true <;> simp [h]
    rw [h]
    exact ih.add (Measurable.ite (measurableSet_eq_fun
      (onRim_measurable.comp (measurable_pi_apply i)) measurable_const) measurable_const measurable_const)

/-- Label i is number k on the rim. -/
def IsNumber (f : ℕ → Unit ⊕ ℝ) (i k : ℕ) : Prop :=
  onRim (f i) = true ∧ ((List.range i).filter fun l => onRim (f l)).length = k

theorem isNumber_lt {f : ℕ → Unit ⊕ ℝ} {i l : ℕ} (hi : onRim (f i) = true) (h : i < l) :
    ((List.range i).filter fun l => onRim (f l)).length <
      ((List.range l).filter fun l => onRim (f l)).length := by
  have h1 : ((List.range (i+1)).filter fun l => onRim (f l)).length ≤
      ((List.range l).filter fun l => onRim (f l)).length :=
    ((List.range_sublist.2 h).filter _).length_le
  rw [List.range_succ, List.filter_append, List.length_append] at h1
  simp [hi] at h1
  omega

theorem isNumber_unique {f : ℕ → Unit ⊕ ℝ} {i l k : ℕ} (hi : IsNumber f i k) (hl : IsNumber f l k) :
    i = l := by
  rcases lt_trichotomy i l with h | h | h
  · exact absurd (isNumber_lt hi.1 h) (by rw [hi.2,hl.2]; exact lt_irrefl _)
  · exact h
  · exact absurd (isNumber_lt hl.1 h) (by rw [hi.2,hl.2]; exact lt_irrefl _)

theorem transmitted_eq_some (f : ℕ → Unit ⊕ ℝ) (k i : ℕ) :
    transmitted f k = some i ↔ IsNumber f i k := by
  unfold transmitted
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun he => he ▸ h.choose_spec, fun hi => isNumber_unique h.choose_spec hi⟩
  · simp only [false_iff]
    exact fun hi => h ⟨i,hi⟩

theorem transmitted_measurable : Measurable transmitted := by
  refine measurable_pi_iff.2 fun k => ?_
  have hs : ∀ i, MeasurableSet {f : ℕ → Unit ⊕ ℝ | transmitted f k = some i} := fun i => by
    simp only [transmitted_eq_some, IsNumber]
    exact (measurableSet_eq_fun (onRim_measurable.comp (measurable_pi_apply i)) measurable_const).inter
      (measurableSet_eq_fun (rimCount_measurable i) measurable_const)
  refine measurable_to_countable' fun v => ?_
  cases v with
  | some i => exact hs i
  | none =>
    have : (fun f => transmitted f k) ⁻¹' {none} =
        (⋃ i, {f : ℕ → Unit ⊕ ℝ | transmitted f k = some i})ᶜ := by
      ext f
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
      cases transmitted f k <;> simp
    rw [this]
    exact (MeasurableSet.iUnion hs).compl

theorem pick_measurable {A α : Type*} [MeasurableSpace A] [MeasurableSpace α]
    {s : A → Option ℕ} {f : A → ℕ → α} (d : α) (hs : Measurable s) (hf : Measurable f) :
    Measurable fun a => ((s a).map (f a)).getD d := by
  have h : Measurable fun p : Option ℕ × (ℕ → α) => (p.1.map p.2).getD d := by
    refine measurable_from_prod_countable_right fun v => ?_
    cases v with
    | none => exact measurable_const
    | some i => exact measurable_pi_apply i
  exact h.comp (hs.prodMk hf)

theorem relabel_measurable {A : Type*} {α : Type} [MeasurableSpace A] [MeasurableSpace α]
    {s : A → ℕ → Option ℕ} {f : A → ℕ → Unit ⊕ α} (hs : Measurable s) (hf : Measurable f) :
    Measurable fun a => relabel (s a) (f a) :=
  measurable_pi_iff.2 fun k => pick_measurable _ ((measurable_pi_apply k).comp hs) hf

theorem relabelPairs_measurable {A : Type*} [MeasurableSpace A]
    {s : A → ℕ → Option ℕ} {f : A → ℕ → Unit ⊕ ℕ} (hs : Measurable s) (hf : Measurable f) :
    Measurable fun a => relabelPairs (s a) (f a) := by
  refine measurable_pi_iff.2 fun k => ?_
  have h : (fun a => relabelPairs (s a) (f a) k) = fun a =>
      (((s a k.unpair.1).bind fun i => (s a k.unpair.2).map fun l => Nat.pair i l).map (f a)).getD
        (.inl ()) := by
    funext a
    unfold relabelPairs
    cases s a k.unpair.1 <;> cases s a k.unpair.2 <;> rfl
  rw [h]
  refine pick_measurable _ ?_ hf
  exact (measurable_of_countable (fun p : Option ℕ × Option ℕ =>
    p.1.bind fun i => p.2.map fun l => Nat.pair i l)).comp
      (((measurable_pi_apply k.unpair.1).comp hs).prodMk ((measurable_pi_apply k.unpair.2).comp hs))

theorem normalMode_measurable : Measurable normalMode := by
  have hs : Measurable fun e : EntryMode => transmitted e.2.2.1 :=
    transmitted_measurable.comp measurable_snd.snd.fst
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_id
    (measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((relabel_measurable hs measurable_snd.snd.fst).prodMk
        (relabelPairs_measurable hs measurable_snd.snd.snd))))

theorem nodeSource_measurable : Measurable nodeSource :=
  measurable_fun_sum measurable_const measurable_snd.snd.snd.fst

theorem relabelNode_measurable {A : Type*} [MeasurableSpace A]
    {s : A → ℕ → Option ℕ} {v : A → S12.PrimaryNode} (hs : Measurable s) (hv : Measurable v) :
    Measurable fun a => relabelNode (s a) (v a) := by
  have h2 := hv.snd; have h3 := h2.snd; have h4 := h3.snd; have h5 := h4.snd; have h6 := h5.snd
  have h7 := h6.snd; have h8 := h7.snd
  exact hv.fst.prodMk (h2.fst.prodMk (h3.fst.prodMk (h4.fst.prodMk (h5.fst.prodMk (h6.fst.prodMk
    (h7.fst.prodMk ((relabel_measurable hs h8.fst).prodMk (relabelPairs_measurable hs h8.snd))))))))

theorem normalTree_measurable :
    Measurable fun p : EntryMode × S12.PrimaryInput => normalTree p.1 p.2 := by
  refine measurable_pi_iff.2 fun a => ?_
  let G : EntryMode × (Unit ⊕ S12.PrimaryNode) → Unit ⊕ S12.PrimaryNode := fun q =>
    Sum.elim (fun u => .inl u) (fun v => .inr (relabelNode (transmitted q.1.2.2.1) v)) q.2
  have hG : Measurable G := by
    have hd : Measurable (MeasurableEquiv.prodSumDistrib EntryMode Unit S12.PrimaryNode) :=
      MeasurableEquiv.measurable _
    have h : Measurable (Sum.elim (fun q : EntryMode × Unit => (Sum.inl q.2 : Unit ⊕ S12.PrimaryNode))
        (fun q : EntryMode × S12.PrimaryNode => .inr (relabelNode (transmitted q.1.2.2.1) q.2))) :=
      measurable_fun_sum (measurable_inl.comp measurable_snd) (measurable_inr.comp
        (relabelNode_measurable (transmitted_measurable.comp measurable_fst.snd.snd.fst) measurable_snd))
    convert h.comp hd using 1
    funext ⟨e,v⟩
    cases v <;> rfl
  have he : (fun p : EntryMode × S12.PrimaryInput => normalTree p.1 p.2 a) = fun p =>
      if p.1.1 = false ∧ ∀ i ≤ a.length, nodeSource (p.2 (a.take i)) = 0 then G (p.1,p.2 a)
        else p.2 a := by
    funext ⟨e,T⟩
    simp only [normalTree, G]
    cases T a with
    | inl u => simp
    | inr v => simp only [Sum.elim_inr]
  rw [he]
  have ha : Measurable fun p : EntryMode × S12.PrimaryInput => p.2 a :=
    (measurable_pi_apply a).comp measurable_snd
  refine Measurable.ite ?_ (hG.comp (measurable_fst.prodMk ha)) ha
  refine (measurableSet_eq_fun measurable_fst.fst measurable_const).inter ?_
  have : {p : EntryMode × S12.PrimaryInput | ∀ i ≤ a.length, nodeSource (p.2 (a.take i)) = 0} =
      ⋂ i, ⋂ (_ : i ≤ a.length), {p | nodeSource (p.2 (a.take i)) = 0} := by ext; simp
  change MeasurableSet {p : EntryMode × S12.PrimaryInput | ∀ i ≤ a.length, nodeSource (p.2 (a.take i)) = 0}
  rw [this]
  exact .iInter fun i => .iInter fun _ => measurableSet_eq_fun
    (nodeSource_measurable.comp ((measurable_pi_apply _).comp measurable_snd)) measurable_const

theorem entryData_measurable (c : FiniteChartCode) (b : Fin c.blocks) : Measurable (entryData c b) := by
  have hm : Measurable fun s : ChartCut c => s.2.1 (some b) :=
    (measurable_pi_apply (some b)).comp measurable_snd.fst
  have ht : Measurable fun s : ChartCut c => s.2.2 (some b) :=
    (measurable_pi_apply (some b)).comp measurable_snd.snd
  refine ((P558.measurable_scaleParameter c b).comp measurable_fst).prodMk
    ((measurable_pi_iff.2 fun i => normalMode_measurable.comp ((measurable_pi_apply i).comp hm)).prodMk
      (measurable_pi_iff.2 fun i => ?_))
  exact normalTree_measurable.comp
    (((measurable_pi_apply i).comp hm).prodMk ((measurable_pi_apply i).comp ht))

end CriticalFK.P599
#print axioms CriticalFK.P599.entryData_measurable
