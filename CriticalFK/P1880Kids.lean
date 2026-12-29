import CriticalFK.P1880Fair
import CriticalFK.P1470
import CriticalFK.P1785Entry
import CriticalFK.H21Limit

/-! P1880: the child number k of a node of an entry which continues a list is the jump of rank k of the route of the node,
for every node, also for the root (stopped terminals included). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1880
open S08 S48 I01 P656 P1153 P1291 P559 P1785 P1295
open P1294 (jumpSize nodePath nodeLife RankedJump)

/-! ### Primary callers -/

section node
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem low_last {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {P ε δ : ℝ} (hP : 1 < P) (hδ : 0 ≤ δ)
    (h : StepLow x c P ε δ) : ∀ i, (callerTrace x c).length ≤ i → ∀ a : F14.Side, ((P661.callerSides x c i).get a : ℝ) ≤ ε * P :=
  fun i hi a => h i (by
    have : ((callerTrace x c).length : ℝ) ≤ i := by exact_mod_cast hi
    have := mul_nonneg hδ (P163.clock_pos hP).le
    linarith) a

/-- Two large steps of a primary caller have different sizes. -/
theorem apart_node (g : P1311.Good p ω) (ht : P1159.TreeGood (p.limit ω).tree) {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c →
      ∀ i i', i ≠ i' → ε ≤ rise (p.finite j ω).2.1 c (p.scale j) i → ε ≤ rise (p.finite j ω).2.1 c (p.scale j) i' →
        1 / ((n : ℝ) + 1) ≤ |rise (p.finite j ω).2.1 c (p.scale j) i - rise (p.finite j ω).2.1 c (p.scale j) i'| := by
  set K := ((life v).toReal + 2).toNNReal with hK
  have hfin : {τ | τ ≤ K ∧ ε / 2 ≤ |G (path v) τ|}.Finite := P1153.finite_big (path v) K (half_pos hε)
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ σ ∈ hfin.toFinset, ∀ τ ∈ hfin.toFinset, σ ≠ τ → δ ≤ |(|G (path v) σ| - |G (path v) τ|)| := by
    have h1 : ∀ q ∈ hfin.toFinset ×ˢ hfin.toFinset, ∃ δ > 0, q.1 ≠ q.2 → δ ≤ |(|G (path v) q.1| - |G (path v) q.2|)| := fun q hq => by
      by_cases he : q.1 = q.2
      · exact ⟨1, one_pos, fun h => absurd he h⟩
      · refine ⟨_, abs_pos.2 (sub_ne_zero.2 fun h => he (ht.ties a v hv _ _ ?_ h)), fun _ => le_rfl⟩
        have := (hfin.mem_toFinset.1 (Finset.mem_product.1 hq).1).2
        exact abs_pos.1 (lt_of_lt_of_le (half_pos hε) this)
    choose! f f1 f2 using h1
    by_cases hne : (hfin.toFinset ×ˢ hfin.toFinset).Nonempty
    · obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ f hne
      exact ⟨f q, f1 q hq, fun σ hσ τ hτ h => (hmin (σ, τ) (Finset.mem_product.2 ⟨hσ, hτ⟩)).trans (f2 _ (Finset.mem_product.2 ⟨hσ, hτ⟩) h)⟩
    · exact ⟨1, one_pos, fun σ hσ τ hτ => absurd ⟨(σ, τ), Finset.mem_product.2 ⟨hσ, hτ⟩⟩ hne⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  set η := min (ε / 8) (δ / 16) with hη
  have hη0 : 0 < η := by positivity
  have e1 : η ≤ ε / 8 := min_le_left _ _
  have e2 : η ≤ δ / 16 := min_le_right _ _
  refine ⟨n, ?_⟩
  filter_upwards [good_matched g hv hη0, g.ring a η hη0, g.scale.eventually_gt_atTop 1,
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop g.scale).eventually_lt_const hη0] with j ⟨R, M⟩ hr hP h4 c hc i i' hne h1 h2
  have hP0 : 0 < p.scale j := by linarith
  have htr : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, hc]
  have key : ∀ i, ε ≤ rise (p.finite j ω).2.1 c (p.scale j) i → ∃ τ, R i τ ∧ τ ∈ hfin.toFinset ∧
      |rise (p.finite j ω).2.1 c (p.scale j) i - (|G (path v) τ|)| ≤ 3 * η := fun i hi => by
    have hlt : i < (callerTrace (p.finite j ω).2.1 c).length := by
      by_contra h
      rw [rise_end (not_lt.1 h)] at hi; linarith
    obtain ⟨τ, hτ⟩ := M.all i (by rw [htr]; exact hlt)
    have he := List.getElem?_eq_getElem hlt
    have a1 := M.size hτ (by rw [htr]; exact he)
    have a2 := (step_size (p.finite j ω).2.1 c hP0 he (hr _ (by rw [htr]; exact List.getElem_mem hlt)) hη0 rfl).1
    have a3 : |rise (p.finite j ω).2.1 c (p.scale j) i - (|G (path v) τ|)| ≤ 3 * η := by
      change |_ - rise (p.finite j ω).2.1 c (p.scale j) i| ≤ _ at a2
      rw [abs_le] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    exact ⟨τ, hτ, hfin.mem_toFinset.2 ⟨(M.dom hτ).2, by linarith [(abs_le.1 a3).2]⟩, a3⟩
  obtain ⟨τ, t1, t2, t3⟩ := key i h1
  obtain ⟨τ', s1, s2, s3⟩ := key i' h2
  have h5 := hgap τ t2 τ' s2 fun h => hne (M.right t1 (h ▸ s1))
  rw [abs_le] at t3 s3
  rcases le_abs.1 h5 with h6 | h6
  · exact le_trans (by linarith [t3.1, t3.2, s3.1, s3.2]) (le_abs_self _)
  · exact le_trans (by linarith [t3.1, t3.2, s3.1, s3.2]) (neg_le_abs _)

/-- For primary callers. -/
def Was (p : PrimaryData Ω) (ω : Ω) (ε : ℝ) : Prp p ω := fun n j d => 1 < p.scale j →
  Fair (p.finite j ω).2.1 d (p.scale j) ε n ∧ StepLow (p.finite j ω).2.1 d (p.scale j) ε ((n : ℝ) + 1)⁻¹

/-- For the entries. -/
def Is (p : PrimaryData Ω) (ω : Ω) (ε : ℝ) : Prp p ω := fun n j d => ∀ t, d.target (p.finite j ω).2.1 = some t → Was p ω ε n j d

theorem Was.mono {ε : ℝ} {n n' j d} (h : n ≤ n') (H : Was p ω ε n j d) : Was p ω ε n' j d :=
  fun hP => ⟨(H hP).1.mono hP h, (H hP).2.mono hP (inv_mono h)⟩

theorem passes (g : P1311.Good p ω) (ht : P1159.TreeGood (p.limit ω).tree) (hf : Falling p ω) {ε : ℝ} (hε : 0 < ε) :
    Passes p ω (Was p ω ε) (Is p ω ε) where
  mono j d h H := H.mono h
  mono' j d h H t ht := (H t ht).mono h
  weak j d H t _ := H
  stop j d l z hd hz H t ht hP := ⟨(H hP).1.stop hd.1 hz ht, (H hP).2.stop hd.1 hz ht⟩
  node a := by
    obtain ⟨v, hv, hfin, -⟩ := ht.node a
    obtain ⟨δ, hδ, hlow⟩ := (hf a v hv).low (half_pos hε)
    have h1 := node_low g.scale hv (g.node a) hfin hε hδ hlow
    obtain ⟨-, h2, -⟩ := node_parts g.scale hv (g.node a) hfin
    obtain ⟨n1, h3⟩ := apart_node g ht hv hε
    obtain ⟨n2, hn2⟩ := exists_nat_gt (life v).toReal
    obtain ⟨n3, hn3⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 4 by positivity)
    rw [one_div] at hn3
    refine ⟨max n1 (max n2 n3), ?_⟩
    filter_upwards [h1, h2.eventually_lt_const hn2, h3, g.ring a ε hε] with j h1 h2 h3 h4 d hd hP
    have htr : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 d := by simp [requestTrace, hd]
    rw [htr] at h2
    have hT := P163.clock_pos hP
    have e1 : (n1 : ℝ) ≤ (max n1 (max n2 n3) : ℕ) := by exact_mod_cast le_max_left _ _
    have e2 : (n2 : ℝ) ≤ (max n1 (max n2 n3) : ℕ) := by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨⟨fun e he => h4 e (htr ▸ he), low_last hP (by positivity) (h1 d hd), ?_, fun i i' hne a b => le_trans ?_ (h3 d hd i i' hne a b)⟩,
      (h1 d hd).mono hP ((inv_mono ((le_max_right _ _).trans (le_max_right _ _))).trans hn3.le)⟩
    · have := (div_lt_iff₀ hT).1 h2
      exact this.le.trans (mul_le_mul_of_nonneg_right e2 hT.le)
    · gcongr
end node

/-! ### The closed condition -/

theorem Spec.shift {k n : ℕ} {ε : ℝ} {w : S12.SidePath} {Y Y' : ℝ} (h : Spec k n ε (w, Y)) (hY : |Y - Y'| ≤ ε) : Spec k n (2 * ε) (w, Y') := by
  have h0 := abs_le.1 hY
  have hε : 0 ≤ ε := (abs_nonneg _).trans hY
  constructor
  · intro h1
    obtain ⟨s, s1, s2⟩ := h.up (by dsimp only at h1 ⊢; linarith [h0.1])
    exact ⟨s, s1, fun τ hτ => le_trans (by dsimp only; linarith [h0.1]) (s2 τ hτ)⟩
  · exact fun s hs => h.down s fun τ hτ => lt_of_le_of_lt (by dsimp only; linarith [h0.2]) (hs τ hτ)
  · exact fun σ τ hne h1 h2 => h.apart σ τ hne (by linarith) (by linarith)
  · exact h.stop

/-- Route and lifetime of a node. -/
def look : Unit ⊕ S12.PrimaryNode → S12.SidePath × ℝ≥0∞ := Sum.elim (fun _ => (GMCTilings.stepPath 1 (fun _ => 0), 0)) fun v => (nodePath v, nodeLife v)

theorem look_continuous : Continuous look := by
  refine continuous_const.sumElim ?_
  unfold nodePath nodeLife; fun_prop

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ}

def KidC (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (k : ℕ) (ε : ℝ) (n : ℕ) : Set (BlockJoint c) :=
  {y | (y.2.2.2.1 (some b) i).1 = true} ∪ ({y | continuation c b i y (a ++ [k]) = .inl ()} ∪
    ({y | ((look (continuation c b i y a)).1, nodePerim (continuation c b i y (a ++ [k]))) ∈ closure {q | Spec k (n + 1) ε q}} ∩
      {y | Low ε (((n : ℝ≥0) + 1)⁻¹ / 2) (look (continuation c b i y a))}))

theorem absent_closed (a : S12.Address) : IsClosed {y : BlockJoint c | continuation c b i y a = .inl ()} := by
  have := (P1562.present_open.preimage (continuous_cont (c := c) (b := b) (i := i) (a := a))).isClosed_compl
  convert this using 1
  ext x; simp

theorem fresh_closed : IsClosed {y : BlockJoint c | (y.2.2.2.1 (some b) i).1 = true} := by
  have h : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
  exact (isClosed_discrete {true}).preimage h

theorem isClosed_kidC (a : S12.Address) (k : ℕ) (ε : ℝ) (n : ℕ) : IsClosed (KidC c b i a k ε n) := by
  refine fresh_closed.union ((absent_closed _).union (IsClosed.inter ?_ ?_))
  · exact isClosed_closure.preimage ((look_continuous.comp continuous_cont).fst.prodMk (continuous_nodePerim.comp continuous_cont))
  · exact (isClosed_low ε _).preimage (look_continuous.comp continuous_cont)

theorem kidC_mono (a : S12.Address) (k : ℕ) (ε : ℝ) : Monotone (KidC c b i a k ε) := by
  rintro n n' h y (h1 | h1 | ⟨h1, h2⟩)
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨closure_mono (fun q hq => Spec.mono (by omega) hq) h1, Low.mono ?_ h2⟩)
    have : (n : ℝ≥0) ≤ n' := by exact_mod_cast h
    gcongr

theorem perim_near {k : ℕ} {x : FiniteSample k} (d : FanCaller (ST1.representative x.1.1)) (m : ℕ) {P : ℝ} (hP : 1 < P) (u : ℝ) :
    |(d.disk.filling.1 : ℝ) / P - nodePerim (.inr (callerNode x d m P u))| ≤ 2 / P := by
  have hP0 : 0 < P := by linarith
  have h0 : P661.callerSides x d 0 = callerSplit x d := by simp [P661.callerSides]
  have h1 : nodePerim (.inr (callerNode x d m P u)) = (((callerSplit x d).left : ℝ) + (callerSplit x d).right) / P := by
    change callerPath x d P 0 0 + callerPath x d P 0 1 = _
    rw [P661.callerPath_eq, P661.sidesPath_apply hP]
    simp [h0, add_div]
  have hb := P873.frame_lengths d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf ((d.target x).getD d.active))
  rw [boundary_length] at hb
  have b1 : ((callerSplit x d).left : ℝ) + (callerSplit x d).right ≤ d.disk.filling.1 := by exact_mod_cast hb.1
  have b2 : (d.disk.filling.1 : ℝ) ≤ (callerSplit x d).left + (callerSplit x d).right + 2 := by exact_mod_cast hb.2
  rw [h1, ← sub_div, abs_div, abs_of_pos hP0]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hP0.le

section limit
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

/-- Closed conditions with a constant, on the joint law of the chart. -/
theorem joint_limit (hp : IsBlockExtraction p F L) (hc : c.Separable) {C : ℕ → Set (BlockJoint c)}
    (hC : ∀ n, IsClosed (C n)) (hmono : Monotone C)
    (hf : ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound, ∃ n, ∀ᶠ j in atTop, finiteJointAt p F c j z ∈ C n) :
    ∀ᵐ x ∂jointEnvelope p L c, ∃ n, x ∈ C n := by
  have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  have key := closed_limit hp hm hC hmono hf
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have hms : MeasurableSet {x : BlockJoint c | ∃ n, x ∈ C n} := by
    have hbo := (P1290.nice_joint c).bo
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun n => (hC n).measurableSet
  exact (ae_map_iff (measurable_limitJointAt p F L hp c).aemeasurable hms).2 ((ae_allCharts p c _).1 key bound)

/-- The nodes below an entry which continues a list are fair callers. -/
theorem entries_fair {z : Ω × MosaicMarks} (H : Fine p c z) (ht : P1159.TreeGood (p.limit z.1).tree) {a : S12.Address}
    (hS : a ≠ [] → ∃ E : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
        cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i = some d → H21.Same E (p.finite j z.1) a d) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ᶠ j in atTop, ∀ d, blockEntry c b (p.finite j z.1) (p.scale j) z.2 i = some d → d.fresh = false →
      ∀ d', descendCaller (p.finite j z.1).2.1 d a = some d' → Is p z.1 ε n j d' := by
  have hpass := passes H.good ht H.falling hε
  by_cases ha : a = []
  · subst ha
    obtain ⟨n, hn⟩ := entries_pass (b := b) H.good hpass H.dense H.neutral H.bit H.real i
    exact ⟨n, hn.mono fun j hj d hd hf d' hd' => by cases hd'; exact hj d hd hf⟩
  · obtain ⟨E, hE⟩ := hS ha
    obtain ⟨n, hn⟩ := common_nat (ι := E) (Q := fun e n j => ∀ d, finiteCaller (p.finite j z.1) e = some d → Was p z.1 ε n j d)
      (fun r n n' j h1 h2 d hd => (h2 d hd).mono h1) (fun e => hpass.node e)
    refine ⟨n, ?_⟩
    filter_upwards [hE, hn] with j hE hn d hd _ d' hd'
    obtain ⟨e, he, -, h1⟩ := hE d hd d' hd'
    exact hpass.weak j d' (hn ⟨e, he⟩ d' h1)

theorem finite_kid {z : Ω × MosaicMarks} (H : Fine p c z) (ht : P1159.TreeGood (p.limit z.1).tree) {a : S12.Address}
    (hS : a ≠ [] → ∃ E : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
        cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i = some d → H21.Same E (p.finite j z.1) a d) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ᶠ j in atTop, finiteJointAt p F c j z ∈ KidC c b i a k (8 * ε) n := by
  obtain ⟨n, hn⟩ := entries_fair (b := b) (i := i) H ht hS hε
  refine ⟨n, ?_⟩
  have hsc := H.good.scale
  have e1 : ∀ᶠ j in atTop, 2 / p.scale j ≤ ε :=
    (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsc).eventually_lt_const hε).mono fun _ h => h.le
  have e2 : ∀ᶠ j in atTop, 2 ≤ ((n : ℝ) + 1)⁻¹ * F05.peelingTime (p.scale j) := by
    filter_upwards [(T_atTop hsc).eventually_ge_atTop (2 * ((n : ℝ) + 1))] with j hj
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hj
  filter_upwards [hn, e1, e2, hsc.eventually_gt_atTop 1] with j hn e1 e2 hP
  cases hmode : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 with
  | true => exact .inl hmode
  | false =>
    right
    obtain ⟨d, hd, hf⟩ := mode_entry p F c b j i z hmode
    have hd' : blockEntry c b (p.finite j z.1) (p.scale j) z.2 i = some d := hd
    have h2 : continuation c b i (finiteJointAt p F c j z) =
        callerTree (p.finite j z.1).2.1 d (p.scale j) (pairAreaUnit (p.scale j)) := by
      have := finite_continuation p F c b j i z
      rw [hd] at this; exact this
    cases h3 : descendCaller (p.finite j z.1).2.1 d (a ++ [k]) with
    | none => left; change continuation c b i _ _ = _; rw [h2]; simp only [callerTree, h3]
    | some e =>
      right
      cases h4 : descendCaller (p.finite j z.1).2.1 d a with
      | none => rw [P910.descend_append, h4] at h3; cases h3
      | some d' =>
        rw [P910.descend_snoc _ h4] at h3
        obtain ⟨t, h5⟩ : ∃ t, d'.target (p.finite j z.1).2.1 = some t := by
          cases h5 : d'.target (p.finite j z.1).2.1 with
          | none => rw [P1665.no_children h5] at h3; simp at h3
          | some t => exact ⟨t, rfl⟩
        obtain ⟨f1, f2⟩ := hn d hd' hf d' h4 t h5 hP
        have n1 : continuation c b i (finiteJointAt p F c j z) a =
            .inr (callerNode (p.finite j z.1).2.1 d' (Encodable.encode a) (p.scale j) (pairAreaUnit (p.scale j))) := by
          rw [h2]; simp only [callerTree, h4]
        have n2 : continuation c b i (finiteJointAt p F c j z) (a ++ [k]) =
            .inr (callerNode (p.finite j z.1).2.1 e (Encodable.encode (a ++ [k])) (p.scale j) (pairAreaUnit (p.scale j))) := by
          rw [h2]; simp only [callerTree, P910.descend_snoc _ h4, h3]
        constructor
        · refine subset_closure ?_
          change Spec _ _ _ (_, _)
          rw [n1, n2, show 8 * ε = 2 * (4 * ε) by ring]
          exact (f1.spec hP e1 h3).shift ((perim_near e _ hP _).trans (by linarith))
        · change Low _ _ (look _)
          rw [n1]
          have h6 := low_of_steps hP (δ := ((n : ℝ≥0) + 1)⁻¹) (by push_cast; exact e2) (by push_cast; exact f2)
          exact fun q hq a => (h6 q hq a).trans (by linarith)

/-- No jump from the end on. -/
theorem low_flat {w : S12.SidePath} {D : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ Low ε δ (w, D)) {s : ℝ≥0} (hs : D ≤ s) :
    jumpSize w s = 0 := by
  rcases eq_or_ne s 0 with rfl | h0
  · exact P593.size_zero w
  have hpos : 0 < s := pos_iff_ne_zero.2 h0
  have hz : ∀ u : EuclideanSpace ℝ (Fin 2), (∀ ε : ℝ, 0 < ε → ∀ a : Fin 2, |u a| ≤ ε) → u = 0 := fun u hu => by
    ext a; exact abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact hu ε hε a)
  have h1 : w s = 0 := hz _ fun ε hε a => by
    obtain ⟨δ, -, hd⟩ := h ε hε
    exact hd s (hs.trans (ENNReal.coe_le_coe.2 le_self_add)) a
  have h2 : Function.leftLim (fun t => w t) s = 0 := hz _ fun ε hε a => by
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    have hc : Continuous fun u : EuclideanSpace ℝ (Fin 2) => |u a| := by fun_prop
    refine le_of_tendsto ((hc.tendsto _).comp (P593.to_left w s)) ?_
    have h3 : ∀ᶠ q : ℝ≥0 in 𝓝[<] s, s < q + δ := by
      have : Tendsto (fun q : ℝ≥0 => q + δ) (𝓝 s) (𝓝 (s + δ)) := (continuous_id.add continuous_const).tendsto s
      exact (this.eventually (lt_mem_nhds (lt_add_of_pos_right s hδ))).filter_mono nhdsWithin_le_nhds
    filter_upwards [h3] with q hq
    exact hd q (hs.trans (ENNReal.coe_le_coe.2 hq.le)) a
  unfold jumpSize; rw [h1, h2, sub_self, norm_zero]

/-- **The clause `kids`**, for every node of an entry which continues a list. -/
theorem kids_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsBlockExtraction p F L)
    (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) : ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false →
      ∀ a v k v', continuation c b i x a = .inr v → continuation c b i x (a ++ [k]) = .inr v' →
        ∃ s, RankedJump (nodePath v) (nodeLife v) k s ∧ nodePerim (.inr v') = jumpSize (nodePath v) s := by
  have hg : ∀ᵐ ω ∂p.law, P1159.TreeGood (p.limit ω).tree := P1470.good_ae (κ := .free) h1 h3 hp.1
  have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have sM : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hall : ∀ (a : S12.Address) (k m : ℕ), ∀ᵐ x ∂jointEnvelope p L c, ∃ n, x ∈ KidC c b i a k (8 * (1 / (8 * ((m : ℝ) + 1)))) n :=
    fun a k m => joint_limit hp hc (isClosed_kidC a k _) (kidC_mono a k _) fun bound => by
      filter_upwards [fine_ae h1 h3 hp.1 c bound, H21.same_ae h1 h3 hp.1 c bound,
        ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hg)] with z H hS ht
      exact finite_kid H ht (hS (some b) i a) k (by positivity)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun k => ae_all_iff.2 (hall a k), P1562.absent_or_pos h1 h3 hp c hc b]
    with x hx hpos hmode a v k v' hv hv'
  have hX : 0 < nodePerim (.inr v') := by
    have := hpos i (a ++ [k]) (by simp)
    rw [hv'] at this
    exact this.resolve_left (by simp)
  have key : ∀ m : ℕ, ∃ n, (nodePath v, nodePerim (.inr v')) ∈ closure {q | Spec k (n + 1) (1 / ((m : ℝ) + 1)) q} ∧
      Low (1 / ((m : ℝ) + 1)) (((n : ℝ≥0) + 1)⁻¹ / 2) (nodePath v, nodeLife v) := fun m => by
    obtain ⟨n, hn⟩ := hx a k m
    have he : 8 * (1 / (8 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) := by field_simp
    rw [he] at hn
    rcases hn with hn | hn | ⟨hn, hn'⟩
    · exact absurd (hn.symm.trans hmode) (by simp)
    · exact absurd (hn.symm.trans hv') (by simp)
    · have e1 : look (continuation c b i x a) = (nodePath v, nodeLife v) := by rw [hv]; rfl
      simp only [mem_ofPred_eq, e1, hv'] at hn hn'
      exact ⟨n, hn, hn'⟩
  have hL : Limit k (nodePath v) (nodePerim (.inr v')) := fun m => let ⟨n, hn⟩ := key m; ⟨n + 1, hn.1⟩
  exact hL.ranked hX fun s hs => low_flat (fun ε hε => by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, -, hn⟩ := key m
    exact ⟨_, by positivity, fun q hq a => (hn q hq a).trans hm.le⟩) hs

end limit
end CriticalFK.P1880
