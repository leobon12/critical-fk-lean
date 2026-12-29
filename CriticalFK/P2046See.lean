import CriticalFK.P2046Defs
import CriticalFK.P593Rank
import CriticalFK.P593Facts
import CriticalFK.P1294Match
import CriticalFK.P1783Record
import CriticalFK.P1786Rules
import CriticalFK.P599Entry
import CriticalFK.I01StandardPaths

/-! P2046: that a hint fits is a Borel condition on the look at an entry, and it does not depend on the unit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856 P593
open P1294 (RankedJump jumpSize)

/-! ### Borel -/

theorem born_iff (w : S12.SidePath) (D : ℝ≥0∞) (i : ℕ) (q : ℝ≥0) : Born w D i q ↔
    ∃ x, (∃ s, RankedJump w D i s ∧ jumpSize w s = x) ∧ ∃ T : ℝ≥0, T ≤ q ∧ (T : ℝ≥0∞) < D ∧ ∃ s < T, jumpSize w s = x := by
  constructor
  · rintro ⟨s, h1, h2⟩
    obtain ⟨T, t1, t2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1.2.1
    refine ⟨_, ⟨s, h1, rfl⟩, min T q, min_le_right _ _, lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) t2,
      s, lt_min (ENNReal.coe_lt_coe.1 t1) h2, rfl⟩
  · rintro ⟨_, ⟨s, h1, rfl⟩, T, h2, h3, s', h4, h5⟩
    obtain rfl := h1.2.2.2.2.2 s' ((ENNReal.coe_lt_coe.2 h4).trans h3) h5
    exact ⟨_, h1, h4.trans_le h2⟩

/-- The size of a ranked jump up to D, seen before a rational time. -/
theorem born_kid (w : S12.SidePath) (D : ℝ≥0∞) (i : ℕ) (q : ℝ≥0) : Born w D i q ↔
    ∃ x, (∃ s, RankedJump w D i s ∧ jumpSize w s = x) ∧
      ∃ T : ℚ, Real.toNNReal T ≤ q ∧ ((Real.toNNReal T : ℝ≥0) : ℝ≥0∞) < D ∧ ∃ k, Kid w (Real.toNNReal T) k x := by
  constructor
  · rintro ⟨s, h1, h2⟩
    obtain ⟨T, t1, t2⟩ := rat_between (lt_min h1.2.1 (ENNReal.coe_lt_coe.2 h2))
    have t3 := ENNReal.coe_lt_coe.1 t1
    refine ⟨_, ⟨s, h1, rfl⟩, T, ENNReal.coe_le_coe.1 (t2.le.trans (min_le_right _ _)), t2.trans_le (min_le_left _ _), ?_⟩
    refine ⟨_, (kid_iff w _ _ _).2 ⟨s, (ranked_iff_big w).2 ⟨t3, h1.2.2.1, rfl, fun r hr he => ?_⟩, rfl⟩⟩
    exact h1.2.2.2.2.2 r ((ENNReal.coe_lt_coe.2 hr).trans (t2.trans_le (min_le_left _ _))) he
  · rintro ⟨x, h1, T, h2, h3, k, h4⟩
    obtain ⟨s, h5, h6⟩ := (kid_iff w _ _ _).1 h4
    exact (born_iff w D i q).2 ⟨x, h1, _, h2, h3, s, ENNReal.coe_lt_coe.1 h5.2.1, h6⟩

theorem born_measurable (i : ℕ) (q : ℝ≥0) : MeasurableSet {p : S12.SidePath × ℝ≥0∞ | Born p.1 p.2 i q} := by
  let B : Set ((S12.SidePath × ℝ≥0∞) × ℝ) := {p | (∃ s, RankedJump p.1.1 p.1.2 i s ∧ jumpSize p.1.1 s = p.2) ∧
      ∃ T : ℚ, Real.toNNReal T ≤ q ∧ ((Real.toNNReal T : ℝ≥0) : ℝ≥0∞) < p.1.2 ∧ ∃ k, Kid p.1.1 (Real.toNNReal T) k p.2}
  have m : Measurable fun p : (S12.SidePath × ℝ≥0∞) × ℝ => (p.1.1,p.1.2,p.2) := by fun_prop
  have hB : MeasurableSet B := by
    refine .inter (m (measurable_ranked i)) ?_
    have : {p : (S12.SidePath × ℝ≥0∞) × ℝ | ∃ T : ℚ, Real.toNNReal T ≤ q ∧ ((Real.toNNReal T : ℝ≥0) : ℝ≥0∞) < p.1.2 ∧ ∃ k, Kid p.1.1 (Real.toNNReal T) k p.2} =
        ⋃ T : ℚ, {p | Real.toNNReal T ≤ q} ∩ ({p | ((Real.toNNReal T : ℝ≥0) : ℝ≥0∞) < p.1.2} ∩ ⋃ k, {p | Kid p.1.1 (Real.toNNReal T) k p.2}) := by
      ext p; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    change MeasurableSet {p : (S12.SidePath × ℝ≥0∞) × ℝ | ∃ T : ℚ, _}
    rw [this]
    refine .iUnion fun T => .inter (.const _) (.inter (measurableSet_lt measurable_const measurable_fst.snd) (.iUnion fun k => ?_))
    exact (measurable_fst.fst.prodMk measurable_snd : Measurable fun p : (S12.SidePath × ℝ≥0∞) × ℝ => (p.1.1,p.2)) (measurable_kid _ k)
  have h : {p : S12.SidePath × ℝ≥0∞ | Born p.1 p.2 i q} = Prod.fst '' B := by
    ext p
    refine (born_kid p.1 p.2 i q).trans ⟨fun ⟨x, h⟩ => ⟨(p,x), h, rfl⟩, ?_⟩
    rintro ⟨⟨p', x⟩, h, rfl⟩; exact ⟨x, h⟩
  rw [h]
  refine hB.image_of_measurable_injOn measurable_fst ?_
  rintro ⟨p, x⟩ ⟨⟨s, h1, h2⟩, -⟩ ⟨p', x'⟩ ⟨⟨s', h3, h4⟩, -⟩ (rfl : p = p')
  obtain rfl := h1.time_unique h3
  exact Prod.ext rfl (h2.symm.trans h4)

theorem before_iff (w : S12.SidePath) (D : ℝ≥0∞) (i j : ℕ) : (∃ s t : ℝ≥0, s < t ∧ RankedJump w D i s ∧ RankedJump w D j t) ↔
    (∃ n : ℕ, Born w D j n) ∧ ∃ q : ℚ, Born w D i (Real.toNNReal q) ∧ ¬ Born w D j (Real.toNNReal q) := by
  constructor
  · rintro ⟨s, t, h, h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (s : ℝ) < t from h)
    have q0 : (0 : ℝ) ≤ q := s.2.trans q1.le
    refine ⟨⟨n, t, h2, hn⟩, q, ⟨s, h1, ?_⟩, ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ q0]; exact q1
    · rintro ⟨t', h3, h4⟩
      obtain rfl := h2.time_unique h3
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ q0] at h4
      exact lt_asymm q2 h4
  · rintro ⟨⟨n, t, h1, -⟩, q, ⟨s, h2, h3⟩, h4⟩
    exact ⟨s, t, h3.trans_le (not_lt.1 fun h => h4 ⟨t, h1, h⟩), h2, h1⟩

theorem pathOf_measurable : Measurable pathOf := measurable_fun_sum measurable_const measurable_snd.snd.snd.snd.snd.snd.fst
theorem lifeOf_measurable : Measurable lifeOf := measurable_fun_sum measurable_const measurable_snd.snd.snd.snd.fst
theorem labelsOf_measurable : Measurable labelsOf := measurable_fun_sum measurable_const measurable_snd.snd.snd.snd.snd.snd.snd.fst

theorem node_born (i : ℕ) (q : ℝ≥0) : Measurable fun v : Unit ⊕ S12.PrimaryNode => Born (pathOf v) (lifeOf v) i q :=
  measurableSet_setOfPred.1 ((pathOf_measurable.prodMk lifeOf_measurable) (born_measurable i q))

/-- Room before the jump number i. -/
theorem room_iff (w : S12.SidePath) (D : ℝ≥0∞) (i : ℕ) (x : ℝ) : (∃ q : ℝ≥0, Born w D i q ∧ ∀ t < q, ∀ o, x ≤ w t o) ↔
    ∃ q : ℚ, Born w D i (Real.toNNReal q) ∧ ∀ t : ℚ, Real.toNNReal t < Real.toNNReal q → ∀ o, x ≤ w (Real.toNNReal t) o := by
  constructor
  · rintro ⟨q, ⟨s, h1, h2⟩, h3⟩
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show (s : ℝ) < q from h2)
    have r0 : (0 : ℝ) ≤ r := s.2.trans r1.le
    have r3 : Real.toNNReal r < q := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ r0]; exact r2
    refine ⟨r, ⟨s, h1, ?_⟩, fun t ht => h3 _ (ht.trans r3)⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ r0]; exact r1
  · rintro ⟨q, h1, h2⟩
    refine ⟨_, h1, fun t ht o => ?_⟩
    have hc : ContinuousWithinAt (fun s => w s o) (Ioi t) t :=
      (EuclideanSpace.proj o : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.comp_continuousWithinAt
        (w.cadlag.isRightContinuous t)
    by_contra hlt
    push Not at hlt
    have h3 := (hc.eventually (gt_mem_nhds hlt)).and (Ioo_mem_nhdsGT ht)
    have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, ht⟩
    obtain ⟨u, hu1, hu2⟩ := mem_nhdsGT_iff_exists_Ioo_subset' ht |>.1 h3
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show (t : ℝ) < u from hu1)
    have r0 : (0 : ℝ) ≤ r := t.2.trans r1.le
    have r3 : Real.toNNReal r ∈ Ioo t u := by
      constructor <;> rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ r0] <;> assumption
    obtain ⟨a1, a2⟩ := hu2 r3
    exact absurd (h2 r a2.2 o) (not_le.2 a1)


/-! ### Tables -/

theorem listed_finite (h : Table) (a : S12.Address) : {i | Listed h a i}.Finite := by
  refine ((h.map Prod.fst).toFinset.finite_toSet.preimage (f := fun i : ℕ => a ++ [i]) ?_).subset ?_
  · intro i _ j _ hij
    simpa using hij
  · rintro i ⟨w, Bs, hi⟩
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, hi, rfl⟩)

/-- Number of the listed children with a Borel property. -/
theorem count_measurable {α : Type} [MeasurableSpace α] (h : Table) (a : S12.Address) {P : ℕ → α → Prop} (hP : ∀ i, Measurable (P i)) :
    Measurable fun v => {i | Listed h a i ∧ P i v}.ncard := by
  have e : (fun v => {i | Listed h a i ∧ P i v}.ncard) = fun v => ∑ i ∈ (listed_finite h a).toFinset, if P i v then 1 else 0 := by
    funext v
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1; ext i; simp
  rw [e]
  exact Finset.measurable_sum _ fun i _ => .ite (measurableSet_setOfPred.2 (hP i)) measurable_const measurable_const

theorem before_measurable (a : S12.Address) (i j : ℕ) : Measurable fun T : S12.PrimaryInput => Before T a i j := by
  have h : (fun T : S12.PrimaryInput => Before T a i j) = fun T => (∃ n : ℕ, Born (pathOf (T a)) (lifeOf (T a)) j n) ∧
      ∃ q : ℚ, Born (pathOf (T a)) (lifeOf (T a)) i (Real.toNNReal q) ∧ ¬ Born (pathOf (T a)) (lifeOf (T a)) j (Real.toNNReal q) := by
    funext T; exact propext (before_iff _ _ _ _)
  rw [h]
  have m (i : ℕ) (q : ℝ≥0) : Measurable fun T : S12.PrimaryInput => Born (pathOf (T a)) (lifeOf (T a)) i q :=
    (node_born i q).comp (measurable_pi_apply a)
  exact .and (.exists fun n => m j n) (.exists fun q => .and (m i _) (.not (m j _)))

theorem perim_measurable (a : S12.Address) : Measurable fun v : Look => P1295.nodePerim (v.2.1 a) :=
  P1295.continuous_nodePerim.measurable.comp ((measurable_pi_apply a).comp measurable_snd.fst)

theorem lt_prop {α : Type} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun v => f v < g v :=
  measurableSet_setOfPred.1 (measurableSet_lt hf hg)
theorem le_prop {α : Type} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun v => f v ≤ g v :=
  measurableSet_setOfPred.1 (measurableSet_le hf hg)

theorem within_measurable (a : S12.Address) (B : RationalBall) : Measurable fun v : Look => Within (v.2.2 a) B :=
  .forall fun i => .imp measurable_const ((measurable_of_countable fun b : Bool => b = false).comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply a).comp measurable_snd.snd)))

theorem shown_measurable (h : Table) : Measurable fun v : Look => Shown h v := by
  have e : (fun v : Look => Shown h v) = fun v => ((∃ w Bs, (([],w,Bs) : Row) ∈ h) ∧ (h.map Prod.fst).Nodup ∧
      (∀ a i, Listed h a i → ∃ w Bs, (a,w,Bs) ∈ h) ∧ ∀ r ∈ h, r.2.2.length = {i | Listed h r.1 i}.ncard + 1 ∧ ∀ B ∈ r.2.2, 0 < B.2.2) ∧
      (∀ r : Row, r ∈ h → 0 < P1295.nodePerim (v.2.1 r.1)) ∧
      (∀ (a : S12.Address) (i : ℕ) (p q : ℚ) (Bs : List RationalBall), (a ++ [i],(p,q),Bs) ∈ h → 0 < p ∧ ∀ j : ℕ,
        if j = i then (p : ℝ) * P1295.nodePerim (v.2.1 a) < P1295.nodePerim (v.2.1 (a ++ [j])) ∧
          P1295.nodePerim (v.2.1 (a ++ [j])) < q * P1295.nodePerim (v.2.1 a)
        else P1295.nodePerim (v.2.1 (a ++ [j])) < p * P1295.nodePerim (v.2.1 a) ∨
          (q : ℝ) * P1295.nodePerim (v.2.1 a) < P1295.nodePerim (v.2.1 (a ++ [j]))) ∧
      ∀ r : Row, r ∈ h → ∀ (j : ℕ) (B : RationalBall), ¬ Listed h r.1 j → r.2.2[{i | Listed h r.1 i ∧ Before v.2.1 r.1 i j}.ncard]? = some B →
        Within (v.2.2 (r.1 ++ [j])) B := by
    funext v
    exact propext ⟨fun g => ⟨⟨g.root, g.once, g.closed, g.balls⟩, g.nodes, g.window, g.inside⟩,
      fun ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7⟩ => ⟨a1, a2, a5, a3, a6, a4, a7⟩⟩
  rw [e]
  refine .and measurable_const (.and (.forall fun r => .imp measurable_const (lt_prop measurable_const (perim_measurable _)))
    (.and ?_ ?_))
  · refine .forall fun a => .forall fun i => .forall fun p => .forall fun q => .forall fun Bs => .imp measurable_const
      (.and measurable_const (.forall fun j => ?_))
    split_ifs
    · exact .and (lt_prop (measurable_const.mul (perim_measurable _)) (perim_measurable _))
        (lt_prop (perim_measurable _) (measurable_const.mul (perim_measurable _)))
    · exact .or (lt_prop (perim_measurable _) (measurable_const.mul (perim_measurable _)))
        (lt_prop (measurable_const.mul (perim_measurable _)) (perim_measurable _))
  · refine .forall fun r => .imp measurable_const (.forall fun j => .forall fun B => .imp measurable_const (.imp ?_ (within_measurable _ B)))
    exact (measurable_of_countable fun n : ℕ => r.2.2[n]? = some B).comp
      (count_measurable h r.1 fun i => (before_measurable r.1 i j).comp measurable_snd.fst)

/-! ### Guides -/

def isLab (y : Unit ⊕ ℝ) : Prop := ∃ r, y = .inr r
def labVal : Unit ⊕ ℝ → ℝ := Sum.elim (fun _ => 0) id

theorem isLab_measurable : Measurable isLab := by
  refine measurableSet_setOfPred.1 ?_
  have : {y : Unit ⊕ ℝ | isLab y} = range Sum.inr := by ext y; simp [isLab, eq_comm]
  rw [this]; exact measurableSet_range_inr

theorem labVal_measurable : Measurable labVal := measurable_const.sumElim measurable_id

theorem old_measurable (a : S12.Address) : Measurable fun T : S12.PrimaryInput => Old T a := by
  have h : Measurable I01.nodeSource := by
    have : I01.nodeSource = Sum.elim (fun _ => 0) fun v => v.2.2.2.1 := by funext y; cases y <;> rfl
    rw [this]; exact measurable_const.sumElim measurable_snd.snd.snd.fst
  exact .forall fun i => .imp measurable_const (measurableSet_setOfPred.1
    (measurableSet_eq_fun (h.comp (measurable_pi_apply _)) measurable_const))

theorem guided_measurable (h : Table) (g : Guide) : Measurable fun v : Look => Guided h g v := by
  have mf : Measurable fun v : Look => v.1.1 := measurable_fst.fst
  have ml (j : ℕ) : Measurable fun v : Look => v.1.2.2.1 j := (measurable_pi_apply j).comp measurable_fst.snd.snd.fst
  have mo (a : S12.Address) : Measurable fun v : Look => Old v.2.1 a := (old_measurable a).comp measurable_snd.fst
  have mr (a : S12.Address) (j : ℕ) : Measurable fun v : Look => onRim (labelsOf (v.2.1 a) j) :=
    P599.onRim_measurable.comp ((measurable_pi_apply j).comp (labelsOf_measurable.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
  have m0 : Measurable fun v : Look => v.1.1 = false := (measurable_of_countable fun b : Bool => b = false).comp mf
  have e : (fun v : Look => Guided h g v) = fun v => (g.1 = if v.1.1 then (true,v.1.2.1) else (false,false,false)) ∧ 0 < g.2.2 ∧
      (v.1.1 = false → ∀ (j : ℕ) (y : ℚ), g.2.1[j]? = some y → isLab (v.1.2.2.1 j) ∧ |labVal (v.1.2.2.1 j) - y| < g.2.2 ∧
        (g.2.2 : ℝ) < labVal (v.1.2.2.1 j) ∧ labVal (v.1.2.2.1 j) < 1 - g.2.2) ∧
      (v.1.1 = false → ∀ (j : ℕ) (y : ℚ), g.2.1[j]? = some y → ∃ l l' : ℕ, isLab (v.1.2.2.1 l) ∧ isLab (v.1.2.2.1 l') ∧
        labVal (v.1.2.2.1 l) < y ∧ y < labVal (v.1.2.2.1 l')) ∧
      (v.1.1 = false → ∀ r : Row, r ∈ h → Old v.2.1 r.1 → ∀ j : ℕ, j < g.2.1.length → ∀ l : ℕ, isLab (v.1.2.2.1 j) → isLab (v.1.2.2.1 l) →
        |labVal (v.1.2.2.1 j) - labVal (v.1.2.2.1 l)| ≤ 2 * g.2.2 → onRim (labelsOf (v.2.1 r.1) j) = onRim (labelsOf (v.2.1 r.1) l)) ∧
      (v.1.1 = false → ∀ r : Row, r ∈ h → Old v.2.1 r.1 → ∃ j : ℕ, j < g.2.1.length ∧ onRim (labelsOf (v.2.1 r.1) j) = true) ∧
      (v.1.1 = false → ∀ r : Row, r ∈ h → Old v.2.1 r.1 → ∀ i : ℕ, Listed h r.1 i → ∃ q : ℚ,
        Born (pathOf (v.2.1 r.1)) (lifeOf (v.2.1 r.1)) i (Real.toNNReal q) ∧ ∀ t : ℚ, Real.toNNReal t < Real.toNNReal q → ∀ o : Fin 2,
          3 * (g.2.2 : ℝ) * P1295.nodePerim (v.2.1 []) ≤ pathOf (v.2.1 r.1) (Real.toNNReal t) o) := by
    funext v
    refine propext ⟨fun a => ⟨a.sign, a.tol, fun hv j y hy => ?_, fun hv j y hy => ?_, fun hv r hr ho j hj l => ?_, fun hv r hr ho => ?_, fun hv r hr ho i hi =>
      (room_iff _ _ _ _).1 (a.room hv r hr ho i hi)⟩, fun ⟨a1, a2, a3, a7, a4, a5, a6⟩ => ⟨a1, a2, fun hv j y hy => ?_, fun hv j y hy => ?_, fun hv r hr ho j hj l s t hs ht hst => ?_,
        fun hv r hr ho => ?_, fun hv r hr ho i hi => (room_iff _ _ _ _).2 (a6 hv r hr ho i hi)⟩⟩
    · obtain ⟨r, h1, h2⟩ := a.close hv j y hy
      rw [h1]; exact ⟨⟨r, rfl⟩, h2⟩
    · obtain ⟨l, l', s, t, h1, h2, h3⟩ := a.between hv j y hy
      exact ⟨l, l', ⟨s, h1⟩, ⟨t, h2⟩, by rw [h1, h2]; exact h3⟩
    · rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
      rw [hs, ht] at hst
      exact a.apart hv r hr ho j hj l s t hs ht hst
    · obtain ⟨j, hj, h1⟩ := a.seen hv r hr ho; exact ⟨j, hj, h1⟩
    · obtain ⟨⟨r, h1⟩, h2⟩ := a3 hv j y hy
      rw [h1] at h2; exact ⟨r, h1, h2⟩
    · obtain ⟨l, l', ⟨s, h1⟩, ⟨t, h2⟩, h3⟩ := a7 hv j y hy
      rw [h1, h2] at h3; exact ⟨l, l', s, t, h1, h2, h3⟩
    · exact a4 hv r hr ho j hj l ⟨s, hs⟩ ⟨t, ht⟩ (by rw [hs, ht]; exact hst)
    · obtain ⟨j, hj, h1⟩ := a5 hv r hr ho; exact ⟨j, hj, h1⟩
  rw [e]
  have mv (j : ℕ) : Measurable fun v : Look => labVal (v.1.2.2.1 j) := labVal_measurable.comp (ml j)
  have mi (j : ℕ) : Measurable fun v : Look => isLab (v.1.2.2.1 j) := isLab_measurable.comp (ml j)
  refine .and ?_ (.and measurable_const (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))))
  · exact (measurable_of_countable fun q : Bool × (Bool × Bool) => g.1 = if q.1 then (true,q.2) else (false,false,false)).comp
      (mf.prodMk measurable_fst.snd.fst)
  · exact .imp m0 (.forall fun j => .forall fun y => .imp measurable_const (.and (mi j) (.and (lt_prop ((mv j).sub measurable_const).abs measurable_const)
      (.and (lt_prop measurable_const (mv j)) (lt_prop (mv j) measurable_const)))))
  · exact .imp m0 (.forall fun j => .forall fun y => .imp measurable_const (.exists fun l => .exists fun l' => .and (mi l) (.and (mi l')
      (.and (lt_prop (mv l) measurable_const) (lt_prop measurable_const (mv l'))))))
  · refine .imp m0 (.forall fun r => .imp measurable_const (.imp (mo _) (.forall fun j => .imp measurable_const (.forall fun l =>
      .imp (mi j) (.imp (mi l) (.imp (le_prop ((mv j).sub (mv l)).abs measurable_const) ?_))))))
    exact (measurable_of_countable fun q : Bool × Bool => q.1 = q.2).comp ((mr _ _).prodMk (mr _ _))
  · exact .imp m0 (.forall fun r => .imp measurable_const (.imp (mo _) (.exists fun j => .and measurable_const
      ((measurable_of_countable fun q : Bool => q = true).comp (mr _ _)))))
  · refine .imp m0 (.forall fun r => .imp measurable_const (.imp (mo _) (.forall fun i => .imp measurable_const (.exists fun q => .and
      ((node_born i _).comp ((measurable_pi_apply _).comp measurable_snd.fst)) (.forall fun t => .imp measurable_const (.forall fun o =>
        le_prop (measurable_const.mul (perim_measurable _)) ?_))))))
    have h1 : Measurable fun w : S12.SidePath => w (Real.toNNReal t) o :=
      (EuclideanSpace.proj o : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable.comp (GMCTilings.CadlagPath.measurable_eval _)
    exact h1.comp (pathOf_measurable.comp ((measurable_pi_apply r.1).comp measurable_snd.fst))

theorem fits_measurable (n : ℕ) (t : Hint) : MeasurableSet {v | Fits n t v} := by
  refine measurableSet_setOfPred.2 ?_
  rcases t with _ | ⟨h, g⟩
  · have h1 : MeasurableSet {y : Unit ⊕ S12.PrimaryNode | y = .inl ()} := by
      have : {y : Unit ⊕ S12.PrimaryNode | y = .inl ()} = range Sum.inl := by
        ext y; exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨u, h⟩ => h.symm⟩
      rw [this]; exact measurableSet_range_inl
    have m : Measurable fun v : Look => v.2.1 [] := (measurable_pi_apply (X := fun _ : S12.Address => Unit ⊕ S12.PrimaryNode) []).comp measurable_snd.fst
    exact measurableSet_setOfPred.1 (m h1)
  · exact .and (shown_measurable h) (.and (guided_measurable h g) measurable_const)

end CriticalFK.P2046
