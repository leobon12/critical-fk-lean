import CriticalFK.P593Rank
import CriticalFK.P593Sight
import CriticalFK.P1825Convert
import CriticalFK.P1825Closed

/-! P593: the facts of `P1825.Facts` on one entry are a Borel condition on (payload, mode, tree). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P593
open I01 P559
open P1294 (Labels FirstLabel RankedJump jumpSize nodeLife nodePath nodeLabels nodeMarks)
open P1295 (nodePerim)
open P1786 (Zero anyLabels orderOf)
open P1825

variable {X N : Type} [MeasurableSpace X] [MeasurableSpace N]

/-! ### Values which may be absent -/

theorem ex_value [Nonempty N] {f : X → Unit ⊕ N} (hf : Measurable f) {R : X → N → Prop} (hR : MeasurableSet {q : X × N | R q.1 q.2}) :
    MeasurableSet {q | ∃ v, f q = .inr v ∧ R q v} := by
  let g : Unit ⊕ N → N := Sum.elim (fun _ => Classical.arbitrary N) id
  have hg : Measurable g := measurable_const.sumElim measurable_id
  have : {q | ∃ v, f q = .inr v ∧ R q v} = f ⁻¹' range .inr ∩ {q | R q (g (f q))} := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_range]
    constructor
    · rintro ⟨v, h1, h2⟩; exact ⟨⟨v, h1.symm⟩, by rw [h1]; exact h2⟩
    · rintro ⟨⟨v, h1⟩, h2⟩; rw [← h1] at h2; exact ⟨v, h1.symm, h2⟩
  rw [this]
  exact (hf measurableSet_range_inr).inter (hR.preimage (f := fun q => (q, g (f q))) (measurable_id.prodMk (hg.comp hf)))

theorem all_value [Nonempty N] {f : X → Unit ⊕ N} (hf : Measurable f) {R : X → N → Prop} (hR : MeasurableSet {q : X × N | R q.1 q.2}) :
    MeasurableSet {q | ∀ v, f q = .inr v → R q v} := by
  have := (ex_value hf (R := fun q v => ¬ R q v) hR.compl).compl
  convert this using 1
  ext q; simp only [mem_ofPred_eq, mem_compl_iff]; push Not; rfl

/-! ### Coordinates -/

instance node_nonempty : Nonempty S12.PrimaryNode :=
  ⟨(0,false,false,0,0,0,⟨fun _ => 0, fun _ => continuousWithinAt_const, fun _ => ⟨0, tendsto_const_nhds⟩⟩,fun _ => .inl (),fun _ => .inl ())⟩

theorem mPath : Measurable nodePath := by unfold nodePath; fun_prop
theorem mLife : Measurable nodeLife := by unfold nodeLife; fun_prop
theorem mLabels (m : ℕ) : Measurable fun v => nodeLabels v m := by unfold nodeLabels; fun_prop
theorem mAt (s : ℝ≥0) : Measurable fun v => nodePath v s := (GMCTilings.CadlagPath.measurable_eval s).comp mPath
theorem mPerim : Measurable nodePerim := P1295.continuous_nodePerim.measurable
theorem mPerim' : Measurable fun v : S12.PrimaryNode => nodePerim (.inr v) := mPerim.comp measurable_inr

theorem order_measurable : Measurable orderOf := by
  refine measurable_pi_iff.2 fun j => ?_
  have h1 : Measurable fun q : (Unit ⊕ ℝ) × ℝ => (q.1.elim (fun u => .inl u) fun x => .inr (if x ≤ q.2 then 0 else 1) : Unit ⊕ ℕ) := by
    have h := elim_measurable (A := ℝ) (B := Unit) (C := ℝ) (f := fun q => (.inl q.2 : Unit ⊕ ℕ)) (g := fun q => .inr (if q.2 ≤ q.1 then 0 else 1))
      (measurable_inl.comp measurable_snd) (measurable_inr.comp (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const))
    exact h.comp measurable_swap
  have h2 := elim_measurable (A := Unit ⊕ ℝ) (B := Unit) (C := ℝ) (f := fun q => (.inl q.2 : Unit ⊕ ℕ)) (measurable_inl.comp measurable_snd) h1
  have h3 := h2.comp (((measurable_pi_apply j.unpair.1).prodMk (measurable_pi_apply j.unpair.2)) : Measurable fun l : Labels => (l j.unpair.1, l j.unpair.2))
  convert h3 using 1
  funext l
  unfold P1786.orderOf
  simp only [Function.comp]
  generalize l j.unpair.1 = a
  generalize l j.unpair.2 = b
  cases a <;> cases b <;> rfl

theorem mZero (a : S12.Address) : MeasurableSet {T : S12.PrimaryInput | Zero T a} := by
  unfold P1786.Zero
  simp only [ofPred_forall]
  exact .iInter fun i => .iInter fun _ => measurableSet_eq_fun (P1786.continuous_nodeSource.measurable.comp (measurable_pi_apply _)) measurable_const

/-! ### Regular routes -/

theorem up_iff (v : S12.PrimaryNode) : (∀ t : ℝ≥0, (t : ℝ≥0∞) < nodeLife v → ∃ ρ > 0, P1291.Held (nodePath v) t ρ) ↔
    ∀ q : ℚ, ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < nodeLife v → ∃ n : ℕ, P1291.Held (nodePath v) (Real.toNNReal q) (1 / ((n : ℝ) + 1)) := by
  constructor
  · intro h q hq
    obtain ⟨ρ, h1, h2⟩ := h _ hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
    exact ⟨n, fun s hs a => hn.le.trans (h2 s hs a)⟩
  · intro h t ht
    obtain ⟨q, q1, q2⟩ := rat_between ht
    obtain ⟨n, hn⟩ := h q q2
    exact ⟨1 / ((n : ℝ) + 1), by positivity, fun s hs a => hn s (hs.trans (ENNReal.coe_lt_coe.1 q1).le) a⟩

theorem low_iff (v : S12.PrimaryNode) : (∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ q : ℝ≥0, nodeLife v ≤ ((q + ρ : ℝ≥0) : ℝ≥0∞) →
    ∀ a : Fin 2, |nodePath v q a| ≤ ε) ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ r : ℚ, nodeLife v ≤ ((Real.toNNReal r + 1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) →
    ∀ a : Fin 2, |nodePath v (Real.toNNReal r) a| ≤ 1 / ((n : ℝ) + 1) := by
  constructor
  · intro h n
    obtain ⟨ρ, h1, h2⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ρ from h1)
    refine ⟨m, fun r hr => h2 _ (hr.trans (ENNReal.coe_le_coe.2 (add_le_add_right ?_ _)))⟩
    rw [← NNReal.coe_le_coe]; push_cast; exact hm.le
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := h n
    refine ⟨1 / ((m : ℝ≥0) + 1), by positivity, fun q hq a => ?_⟩
    have hc : Tendsto (fun s => |nodePath v s a|) (𝓝[>] q) (𝓝 |nodePath v q a|) := by
      have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) => |u a| := by fun_prop
      exact (h1.tendsto _).comp ((to_right (nodePath v) q).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    by_contra hlt
    push Not at hlt
    have h2 := hc.eventually (lt_mem_nhds hlt)
    obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := q)).1 h2
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show (q : ℝ) < u from hu)
    have r0 : (0 : ℝ) ≤ r := q.2.trans r1.le
    have r3 : q < Real.toNNReal r := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ r0]; exact r1
    have r4 : Real.toNNReal (r : ℝ) < u := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ r0]; exact r2
    have := hm r (hq.trans (ENNReal.coe_le_coe.2 (add_le_add_left r3.le _))) a
    exact absurd (hu' ⟨r3, r4⟩) (not_lt.2 (this.trans hn.le))

theorem run_iff (v : S12.PrimaryNode) : Run v ↔ (∃ j r, FirstLabel (nodeLabels v) j r ∧ nodePath v 0 = nodePerim (.inr v) • P1785.vec r) ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < nodeLife v → ∃ ρ > 0, P1291.Held (nodePath v) t ρ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ q : ℝ≥0, nodeLife v ≤ ((q + ρ : ℝ≥0) : ℝ≥0∞) → ∀ a : Fin 2, |nodePath v q a| ≤ ε :=
  ⟨fun h => ⟨h.start, h.up, h.low⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem mRun : MeasurableSet {v | Run v} := by
  simp only [run_iff, up_iff, low_iff]
  refine .inter ?_ (.inter ?_ ?_)
  · have : {v : S12.PrimaryNode | ∃ j r, FirstLabel (nodeLabels v) j r ∧ nodePath v 0 = nodePerim (.inr v) • P1785.vec r} =
        ⋃ j, {v | ∃ r, nodeLabels v j = .inr r ∧ (0 < r ∧ r < 1 ∧ (∀ i < j, ∀ s, nodeLabels v i = .inr s → ¬ (0 < s ∧ s < 1)) ∧
          nodePath v 0 = nodePerim (.inr v) • P1785.vec r)} := by
      ext v; simp only [mem_ofPred_eq, mem_iUnion, P1294.FirstLabel, and_assoc]
    refine Eq.mpr (congrArg MeasurableSet this) ?_
    refine .iUnion fun j => ex_value (mLabels j) ?_
    refine .inter (measurableSet_lt measurable_const measurable_snd) (.inter (measurableSet_lt measurable_snd measurable_const) (.inter ?_ ?_))
    · have h : MeasurableSet {v : S12.PrimaryNode | ∀ i < j, ∀ s, nodeLabels v i = .inr s → ¬ (0 < s ∧ s < 1)} := by
        simp only [ofPred_forall]
        refine .iInter fun i => .iInter fun _ => ?_
        have := all_value (mLabels i) (R := fun _ s => ¬ ((0 : ℝ) < s ∧ s < 1))
          ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)).compl
        simpa only [ofPred_forall] using this
      exact h.preimage measurable_fst
    · have hv : Measurable P1785.vec := by
        have : Continuous P1785.vec := by
          unfold P1785.vec
          exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => by fin_cases a <;> simp <;> fun_prop)
        exact this.measurable
      exact measurableSet_eq_fun ((mAt 0).comp measurable_fst) ((mPerim'.comp measurable_fst).smul (hv.comp measurable_snd))
  · change MeasurableSet {v : S12.PrimaryNode | ∀ q : ℚ, _}
    simp only [ofPred_forall]
    refine .iInter fun q => MeasurableSet.imp (measurableSet_lt measurable_const mLife) ?_
    simp only [ofPred_exists]
    refine .iUnion fun n => ?_
    exact P1785.measurable_upto (f := fun v s => nodePath v s) (C := {u | ∀ a : Fin 2, 1 / ((n : ℝ) + 1) ≤ u a})
      (fun v s => P1785.right_cont _ s) (fun s => mAt s) (isClosed_iInter_iff n) _
  · change MeasurableSet {v : S12.PrimaryNode | ∀ n : ℕ, _}
    simp only [ofPred_forall, ofPred_exists]
    refine .iInter fun n => .iUnion fun m => .iInter fun r => MeasurableSet.imp (measurableSet_le mLife measurable_const) ?_
    simp only [ofPred_forall]
    refine .iInter fun a => measurableSet_le ?_ measurable_const
    have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) => |u a| := by fun_prop
    exact h1.measurable.comp (mAt _)
where
  isClosed_iInter_iff (n : ℕ) : IsClosed {u : EuclideanSpace ℝ (Fin 2) | ∀ a : Fin 2, 1 / ((n : ℝ) + 1) ≤ u a} :=
    by
      simp only [ofPred_forall]
      exact isClosed_iInter fun a => isClosed_le continuous_const (by fun_prop)

/-! ### The clauses -/

/-- Payload, mode, tree. -/
abbrev Entry := BlockPayload × EntryMode × S12.PrimaryInput

theorem mTree (a : S12.Address) : Measurable fun q : Entry => q.2.2 a := (measurable_pi_apply a).comp measurable_snd.snd
theorem mMode (m : ℕ) : Measurable fun q : Entry => q.2.1.2.2.1 m := (measurable_pi_apply m).comp measurable_snd.fst.snd.snd.fst
theorem mAsked (i : ℕ) (w : Plan) (a : S12.Address) : Measurable fun q : Entry => asked q.1 i w a := by
  unfold asked payloadTree; fun_prop
theorem mOwn (i : ℕ) : Measurable fun q : Entry => own q.1 i :=
  P1786.continuous_anyLabels.measurable.comp (mAsked i [] [])

theorem mPlain : MeasurableSet {q : Entry | Plain q.2.2} := by
  have : {q : Entry | Plain q.2.2} = {q | P1294.Numbered q.2.2} ∩ ({q | ∃ v, q.2.2 [] = .inr v ∧ v.2.2.2.1 = 0} ∩
      {q | ∀ a, a ≠ [] → q.2.2 a = .inl () ∨ 0 < nodePerim (q.2.2 a)}) := by
    ext q; exact ⟨fun h => ⟨h.number, h.root, h.pos⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [this]
  refine .inter ?_ (.inter ?_ ?_)
  · unfold P1294.Numbered
    simp only [ofPred_forall]
    refine .iInter fun a => ?_
    have := all_value (mTree a) (R := fun _ v => v.1 = Encodable.encode a) (measurableSet_eq_fun measurable_snd.fst measurable_const)
    simpa only [ofPred_forall] using this
  · exact ex_value (mTree []) (R := fun _ v => v.2.2.2.1 = 0) (measurableSet_eq_fun measurable_snd.snd.snd.snd.fst measurable_const)
  · simp only [ofPred_forall]
    refine .iInter fun a => .iInter fun _ => .union ?_ (measurableSet_lt measurable_const (mPerim.comp (mTree a)))
    have : {q : Entry | q.2.2 a = .inl ()} = (fun q : Entry => q.2.2 a) ⁻¹' range .inl := by
      ext q; simp only [mem_ofPred_eq, mem_preimage, mem_range]
      exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    exact Eq.mpr (congrArg MeasurableSet this) (mTree a measurableSet_range_inl)

theorem mZeroNode (b : S12.Address) {R : Entry → S12.PrimaryNode → Prop} (hR : MeasurableSet {q : Entry × S12.PrimaryNode | R q.1 q.2}) :
    MeasurableSet {q : Entry | Zero q.2.2 b → ∀ v, q.2.2 b = .inr v → R q v} :=
  MeasurableSet.imp ((mZero b).preimage measurable_snd.snd) (all_value (mTree b) hR)

theorem mReg : MeasurableSet {q : Entry | Reg q.2.1 q.2.2} := by
  have : {q : Entry | Reg q.2.1 q.2.2} = (⋂ (b : S12.Address) (k : ℕ), {q | Zero q.2.2 b → ∀ v, q.2.2 b = .inr v → ∀ v', q.2.2 (b ++ [k]) = .inr v' →
        ∃ s, RankedJump (nodePath v) (nodeLife v) k s ∧ jumpSize (nodePath v) s = nodePerim (.inr v')}) ∩
      ((⋂ (b : S12.Address) (_ : b ≠ []), {q | Zero q.2.2 b → ∀ v, q.2.2 b = .inr v → ∀ m, q.2.1.2.2.1 m = .inr 1 → nodeLabels v m = .inr 1}) ∩
      ((⋂ (b : S12.Address) (_ : b ≠ []), {q | Zero q.2.2 b → ∀ v, q.2.2 b = .inr v → (nodeMarks v).2.2.2 = orderOf (nodeLabels v)}) ∩
        ⋂ (b : S12.Address) (_ : b ≠ []), {q | Zero q.2.2 b → ∀ v, q.2.2 b = .inr v → Run v})) := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      exact ⟨fun b k hz v hv v' hv' => (h.kids b hz v k v' hv hv').imp fun s hs => ⟨hs.1, hs.2.symm⟩, h.out, h.order, h.run⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun b hz v k v' hv hv' => (h1 b k hz v hv v' hv').imp fun s hs => ⟨hs.1, hs.2.symm⟩, h2, h3, h4⟩
  rw [this]
  refine .inter (.iInter fun b => .iInter fun k => mZeroNode b ?_) (.inter (.iInter fun b => .iInter fun _ => mZeroNode b ?_)
    (.inter (.iInter fun b => .iInter fun _ => mZeroNode b ?_) (.iInter fun b => .iInter fun _ => mZeroNode b (mRun.preimage measurable_snd))))
  · refine all_value (X := Entry × S12.PrimaryNode) (f := fun q => q.1.2.2 (b ++ [k])) ((mTree _).comp measurable_fst)
      (R := fun q v' => ∃ s, RankedJump (nodePath q.2) (nodeLife q.2) k s ∧ jumpSize (nodePath q.2) s = nodePerim (.inr v')) ?_
    exact (measurable_ranked k).preimage (f := fun q : (Entry × S12.PrimaryNode) × S12.PrimaryNode => (nodePath q.1.2, nodeLife q.1.2, nodePerim (.inr q.2)))
      ((mPath.comp measurable_fst.snd).prodMk ((mLife.comp measurable_fst.snd).prodMk (mPerim'.comp measurable_snd)))
  · simp only [ofPred_forall]
    exact .iInter fun m => MeasurableSet.imp (measurableSet_eq_fun ((mMode m).comp measurable_fst) measurable_const)
      (measurableSet_eq_fun ((mLabels m).comp measurable_snd) measurable_const)
  · have h1 : Measurable fun v : S12.PrimaryNode => (nodeMarks v).2.2.2 := by unfold nodeMarks; fun_prop
    have h2 : Measurable nodeLabels := measurable_pi_iff.2 mLabels
    exact measurableSet_eq_fun (h1.comp measurable_snd) (order_measurable.comp (h2.comp measurable_snd))

theorem mTies (i : ℕ) : MeasurableSet {q : Entry | NoTies i q.1} := by
  unfold NoTies
  simp only [ofPred_forall]
  exact .iInter fun w => .iInter fun b => .iInter fun k => .iInter fun k' => .iInter fun _ =>
    MeasurableSet.imp (measurableSet_eq_fun (mPerim.comp (mAsked i w _)) (mPerim.comp (mAsked i w _)))
      (measurableSet_le (mPerim.comp (mAsked i w _)) measurable_const)

theorem mSpread (i : ℕ) : MeasurableSet {q : Entry | Spread q.2.1.2.2.1 (own q.1 i)} := by
  have mo : ∀ j, Measurable fun q : Entry => own q.1 i j := fun j => (measurable_pi_apply j).comp (mOwn i)
  have : {q : Entry | Spread q.2.1.2.2.1 (own q.1 i)} = (⋂ m, {q | ∃ x, q.2.1.2.2.1 m = .inr x ∧ 0 < x ∧ x ≤ 1}) ∩
      ((⋂ n : ℕ, ⋃ (m : ℕ) (_ : m ≥ n), {q | ∃ x, q.2.1.2.2.1 m = .inr x ∧ x < 1}) ∩ ((⋂ j, {q | ∃ y, own q.1 i j = .inr y ∧ Irrational y}) ∩
      ((⋂ (a : ℚ) (b : ℚ) (_ : (0 : ℝ) ≤ a ∧ (a : ℝ) < b ∧ (b : ℝ) ≤ 1), ⋃ j, {q | ∃ y, own q.1 i j = .inr y ∧ (a : ℝ) < y ∧ y < b}) ∩
        ⋂ (j : ℕ) (m : ℕ), {q | own q.1 i j ≠ q.2.1.2.2.1 m}))) := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · exact fun h => ⟨h.inside, h.many, h.real, fun a b hab => h.dense a b hab.1 hab.2.1 hab.2.2, h.apart⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, fun a b ha hab hb => ?_, h5⟩
      obtain ⟨c, c1, c2⟩ := exists_rat_btwn hab
      obtain ⟨d, d1, d2⟩ := exists_rat_btwn c2
      obtain ⟨j, y, e, y1, y2⟩ := h4 c d ⟨ha.trans c1.le, d1, d2.le.trans hb⟩
      exact ⟨j, y, e, c1.trans y1, y2.trans d2⟩
  rw [this]
  refine .inter (.iInter fun m => ex_value (mMode m) ?_) (.inter (.iInter fun n => .iUnion fun m => .iUnion fun _ => ex_value (mMode m) ?_)
    (.inter (.iInter fun j => ex_value (mo j) ?_) (.inter (.iInter fun a => .iInter fun b => .iInter fun _ => .iUnion fun j => ex_value (mo j) ?_)
      (.iInter fun j => .iInter fun m => (measurableSet_eq_fun (mo j) (mMode m)).compl))))
  · exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  · exact measurableSet_lt measurable_snd measurable_const
  · exact (Set.countable_range (fun r : ℚ => (r : ℝ))).measurableSet.compl.preimage measurable_snd
  · exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)

theorem link_iff (i : ℕ) (u : BlockPayload) (e : EntryMode) (T : S12.PrimaryInput) : Link i u e T ↔
    ∀ a : S12.Address, a ≠ [] → ∀ n : ℕ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ m : ℕ, ∀ w : Plan, w.length = K → Fit (1 / ((m : ℝ) + 1)) e.2.2.1 (own u i) w →
      ∃ a', Matched (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 1)) w T (asked u i w) a a' := by
  constructor
  · intro h a ha n
    obtain ⟨K₀, h1⟩ := h a ha (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨K₀, fun K hK => ?_⟩
    obtain ⟨κ, hκ, ε, hε, h2⟩ := h1 K hK
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hκ hε)
    refine ⟨m, fun w hw hf => ?_⟩
    obtain ⟨a', h3⟩ := h2 w hw (hf.mono (hm.le.trans (min_le_right _ _)))
    exact ⟨a', h3.mono (hm.le.trans (min_le_left _ _)) le_rfl⟩
  · intro h a ha δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨K₀, h1⟩ := h a ha n
    refine ⟨K₀, fun K hK => ?_⟩
    obtain ⟨m, h2⟩ := h1 K hK
    refine ⟨1 / ((m : ℝ) + 1), by positivity, 1 / ((m : ℝ) + 1), by positivity, fun w hw hf => ?_⟩
    obtain ⟨a', h3⟩ := h2 w hw hf
    exact ⟨a', h3.mono le_rfl hn.le⟩

theorem mLink (i : ℕ) : MeasurableSet {q : Entry | Link i q.1 q.2.1 q.2.2} := by
  simp only [link_iff]
  simp only [ofPred_forall, ofPred_exists]
  refine .iInter fun a => .iInter fun _ => .iInter fun n => .iUnion fun K₀ => .iInter fun K => .iInter fun _ => .iUnion fun m => .iInter fun w =>
    .iInter fun _ => MeasurableSet.imp ?_ ?_
  · have h : MeasurableSet {p : Labels × Labels | Fit (1 / ((m : ℝ) + 1)) p.1 p.2 w} := (open_fit continuous_fst continuous_snd _ w).measurableSet
    exact h.preimage (measurable_snd.fst.snd.snd.fst.prodMk (mOwn i))
  · simp only [ofPred_exists]
    exact .iUnion fun a' => (closed_matched _ _ w a a').measurableSet.preimage
      (measurable_snd.snd.prodMk (measurable_pi_iff.2 fun a => mAsked i w a))

/-- **Borel facts.** -/
theorem measurable_facts (i : ℕ) : MeasurableSet {q : Entry | Facts i q.1 q.2.1 q.2.2} := by
  have mf : ∀ β, MeasurableSet {q : Entry | q.2.1.1 = β} := fun β => measurableSet_eq_fun measurable_snd.fst.fst measurable_const
  have : {q : Entry | Facts i q.1 q.2.1 q.2.2} = {q | q.2.1.1 = true → ∀ a, a ≠ [] → payloadTree q.1 i 0 a = q.2.2 a} ∩
      ({q | q.2.1.1 = false → Plain q.2.2} ∩ ({q | q.2.1.1 = false → Reg q.2.1 q.2.2} ∩ ({q | q.2.1.1 = false → Link i q.1 q.2.1 q.2.2} ∩
        ({q | q.2.1.1 = false → NoTies i q.1} ∩ {q | q.2.1.1 = false → Spread q.2.1.2.2.1 (own q.1 i)})))) := by
    ext q; exact ⟨fun h => ⟨h.fresh, h.plain, h.reg, h.link, h.ties, h.spread⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  rw [this]
  refine .inter (MeasurableSet.imp (mf _) ?_) (.inter (MeasurableSet.imp (mf _) mPlain) (.inter (MeasurableSet.imp (mf _) mReg)
    (.inter (MeasurableSet.imp (mf _) (mLink i)) (.inter (MeasurableSet.imp (mf _) (mTies i)) (MeasurableSet.imp (mf _) (mSpread i))))))
  simp only [ofPred_forall]
  refine .iInter fun a => .iInter fun _ => measurableSet_eq_fun ?_ (mTree a)
  unfold payloadTree; fun_prop

end CriticalFK.P593
