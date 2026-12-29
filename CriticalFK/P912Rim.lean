import CriticalFK.P660Law
import CriticalFK.P912Seeds

/-! P912: the rims of a limit fan are measurable up to a null set. Ranks and lowest heights are read on typical paths only. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P912
open S48 S07

/-- `n` is the number of the jump with exactly `i` larger ones. -/
def IsRank (v : CornerPath) (i n : ℕ) : Prop :=
  (jumpEnumeration v n).isSome ∧ {m | jumpSize v n < jumpSize v m}.Finite ∧ {m | jumpSize v n < jumpSize v m}.ncard = i

theorem rank_unique {v : CornerPath} (hv : v ∈ P660.RankSet) {i n m : ℕ} (hn : IsRank v i n) (hm : IsRank v i m) : n = m := by
  have key : ∀ {n m : ℕ}, IsRank v i n → IsRank v i m → ¬ jumpSize v n < jumpSize v m := by
    intro n m hn hm h
    have h1 : {l | jumpSize v m < jumpSize v l} ⊂ {l | jumpSize v n < jumpSize v l} :=
      (ssubset_iff_of_subset fun l (hl : _ < _) => h.trans hl).2 ⟨m, h, fun h' => lt_irrefl (jumpSize v m) h'⟩
    have h2 := ncard_lt_ncard h1 hn.2.1
    rw [hn.2.2, hm.2.2] at h2
    exact lt_irrefl _ h2
  exact hv.1 n m hn.1 hm.1 (le_antisymm (not_lt.1 (key hm hn)) (not_lt.1 (key hn hm)))

theorem measurableSet_some (n : ℕ) : MeasurableSet {v : CornerPath | (jumpEnumeration v n).isSome} := by
  have : {v : CornerPath | (jumpEnumeration v n).isSome} = (fun v => (P142.code (jumpEnumeration v n)).1) ⁻¹' {1} := by
    ext v; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, P142.code]; split_ifs <;> simp_all
  rw [this]; exact (P142.measurable_code n).fst (measurableSet_singleton 1)

theorem measurableSet_rank (i n : ℕ) : MeasurableSet {v | IsRank v i n} := by
  have : {v | IsRank v i n} = {v | (jumpEnumeration v n).isSome} ∩
      ⋃ F : Finset ℕ, ⋃ _ : F.card = i, ⋂ m : ℕ, {v | m ∈ F ↔ jumpSize v n < jumpSize v m} := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, exists_prop]
    refine and_congr_right fun _ => ⟨fun h => ⟨h.1.toFinset, ?_, fun m => by simp⟩, ?_⟩
    · exact (ncard_eq_toFinset_card _ h.1).symm.trans h.2
    · rintro ⟨F, hF, h⟩
      have he : {m | jumpSize v n < jumpSize v m} = (F : Set ℕ) := by ext m; exact (h m).symm
      rw [he]
      exact ⟨F.finite_toSet, by rw [ncard_coe_finset, hF]⟩
  rw [this]
  refine (measurableSet_some n).inter (.iUnion fun F => .iUnion fun _ => .iInter fun m => ?_)
  have h1 : MeasurableSet {v : CornerPath | jumpSize v n < jumpSize v m} :=
    measurableSet_lt (P156.measurable_jumpSize n) (P156.measurable_jumpSize m)
  by_cases hm : m ∈ F
  · simpa [hm] using h1
  · have he : {v : CornerPath | m ∈ F ↔ jumpSize v n < jumpSize v m} = {v | jumpSize v n < jumpSize v m}ᶜ := by
      ext v; simp only [mem_ofPred_eq, mem_compl_iff, hm, false_iff]
    rw [he]; exact h1.compl

/-- A measurable version of `bySize`. -/
def rankM (v : CornerPath) (i : ℕ) : ℕ := (if h : ∃ n, IsRank v i n then some (Nat.find h) else none).getD 0

theorem measurable_rankM (i : ℕ) : Measurable fun v => rankM v i :=
  (measurable_of_countable fun o : Option ℕ => o.getD 0).comp (firstNat_measurable (fun v n => IsRank v i n) (measurableSet_rank i))

theorem bySize_eq {v : CornerPath} (hv : v ∈ P660.RankSet) (i : ℕ) : bySize v i = rankM v i := by
  unfold bySize rankM
  by_cases h : ∃ n, IsRank v i n
  · have h' : ∃ n, (jumpEnumeration v n).isSome ∧ {m | jumpSize v n < jumpSize v m}.Finite ∧
      {m | jumpSize v n < jumpSize v m}.ncard = i := h
    rw [dite_eq_left h', dite_eq_left h]
    exact rank_unique hv h'.choose_spec (Nat.find_spec h)
  · have h' : ¬ ∃ n, (jumpEnumeration v n).isSome ∧ {m | jumpSize v n < jumpSize v m}.Finite ∧
      {m | jumpSize v n < jumpSize v m}.ncard = i := h
    rw [dite_eq_right h', dite_eq_right h]
    rfl

/-! Lowest heights. -/

/-- The lowest height read at a countable dense set of times. -/
def lowM (v : CornerPath) (a : Side) (t : ℝ≥0) : ℝ :=
  ⨅ n : ℕ, max 0 (if TopologicalSpace.denseSeq ℝ≥0 n < t then sidePath v a (TopologicalSpace.denseSeq ℝ≥0 n) else sidePath v a 0)

theorem measurable_lowM (a : Side) : Measurable fun p : CornerPath × ℝ≥0 => lowM p.1 a p.2 := by
  unfold lowM
  exact Measurable.iInf fun n => measurable_const.max (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((P142.measurable_side a _).comp measurable_fst) ((P142.measurable_side a _).comp measurable_fst))

theorem lowest_eq {v : CornerPath} (hv : ∀ a t, 0 ≤ sidePath v a t) (a : Side) {t : ℝ≥0} (ht : 0 < t) : lowest v a t = lowM v a t := by
  have hb : BddBelow (sidePath v a '' {s | s < t}) := ⟨0, by rintro _ ⟨s, -, rfl⟩; exact hv a s⟩
  have hc : BddBelow (range fun n : ℕ => max 0 (if TopologicalSpace.denseSeq ℝ≥0 n < t then
      sidePath v a (TopologicalSpace.denseSeq ℝ≥0 n) else sidePath v a 0)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact le_max_left _ _⟩
  apply le_antisymm
  · refine le_ciInf fun n => ?_
    split_ifs with h
    · rw [max_eq_right (hv a _)]; exact csInf_le hb ⟨_, h, rfl⟩
    · rw [max_eq_right (hv a _)]; exact csInf_le hb ⟨0, ht, rfl⟩
  · refine le_csInf ⟨_, 0, ht, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    by_contra! hlt
    have h1 : ContinuousWithinAt (sidePath v a) (Ioi s) s := (P142.cadlag_side v a).isRightContinuous s
    have h2 : ∀ᶠ r in 𝓝[>] s, sidePath v a r < lowM v a t := h1.tendsto.eventually_lt_const hlt
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    obtain ⟨n, hr⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := s) (b := min u t))
      (nonempty_Ioo.2 (lt_min hu hs))
    have h3 := hsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have h4 := ciInf_le hc n
    rw [ite_eq_left (hr.2.trans_le (min_le_right _ _)), max_eq_right (hv a _)] at h4
    exact absurd (h4.trans_lt h3) (lt_irrefl _)

/-! One step of the rim, in coordinates. -/

abbrev Coord := List ℕ × ℝ × ℝ × ℝ × ℝ

def toCoord (R : Rim) : Coord := (R.birth, R.lo, R.hi, R.origin, R.rate)
def ofCoord (c : Coord) : Rim := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩

theorem of_to (R : Rim) : ofCoord (toCoord R) = R := rfl

/-- The three positions of a window, by the side of the jump. -/
def ends (v : CornerPath) (t : ℝ≥0) (l : Bool) : ℝ × ℝ × ℝ :=
  if l = true then (sidePath v .left 0 - lowM v .left t, sidePath v .left 0 - sidePath v .left t, sidePath v .left 0 - sideLeft v .left t)
  else (sidePath v .left 0 + sidePath v .right t, sidePath v .left 0 + lowM v .right t, sidePath v .left 0 + sidePath v .right t)

def passM (b : List ℕ) (c : Coord) (w : ℝ × ℝ × ℝ) (h : ℝ) : Coord :=
  if max c.2.1 (w.1 / c.2.2.2.2 + c.2.2.2.1) < min c.2.2.1 (w.2.1 / c.2.2.2.2 + c.2.2.2.1) then
    (c.1, max c.2.1 (w.1 / c.2.2.2.2 + c.2.2.2.1), min c.2.2.1 (w.2.1 / c.2.2.2.2 + c.2.2.2.1), w.2.2 / c.2.2.2.2 + c.2.2.2.1, c.2.2.2.2 / |h|)
  else (b, 0, 1, 0, 1)

def childM (b : List ℕ) (n : ℕ) (c : Coord) (v : CornerPath) : Coord :=
  if (jumpEnumeration v n).isSome then
    if 0 < sideJump v (P660.jumpAt v n).2 (P660.jumpAt v n).1 then (b, 0, 1, 0, 1)
    else passM b c (ends v (P660.jumpAt v n).1 (decide ((P660.jumpAt v n).2 = .left))) (sideJump v (P660.jumpAt v n).2 (P660.jumpAt v n).1)
  else (b, 0, 1, 0, 1)

theorem measurable_passM (b : List ℕ) : Measurable fun p : Coord × (ℝ × ℝ × ℝ) × ℝ => passM b p.1 p.2.1 p.2.2 := by
  unfold passM
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

theorem measurable_ends : ∀ l, Measurable fun p : CornerPath × ℝ≥0 => ends p.1 p.2 l := by
  have h0 : Measurable fun p : CornerPath × ℝ≥0 => sidePath p.1 .left 0 := (P142.measurable_side .left 0).comp measurable_fst
  have h1 (a : Side) := P142.measurable_side_joint a
  have h2 (a : Side) := P142.measurable_left_joint a
  have h3 (a : Side) := measurable_lowM a
  intro l
  cases l
  · simp only [ends, Bool.false_eq_true, ite_false]
    exact (h0.add (h1 _)).prodMk ((h0.add (h3 _)).prodMk (h0.add (h1 _)))
  · simp only [ends, ite_true]
    exact (h0.sub (h3 _)).prodMk ((h0.sub (h1 _)).prodMk (h0.sub (h2 _)))

theorem measurable_childM (b : List ℕ) (n : ℕ) : Measurable fun p : Coord × CornerPath => childM b n p.1 p.2 := by
  have hj : Measurable fun p : Coord × CornerPath => P660.jumpAt p.2 n := (P660.measurable_jumpAt n).comp measurable_snd
  have hh : Measurable fun p : Coord × CornerPath => sideJump p.2 (P660.jumpAt p.2 n).2 (P660.jumpAt p.2 n).1 :=
    (P660.measurable_height n).comp measurable_snd
  have hl : Measurable fun p : Coord × CornerPath => decide ((P660.jumpAt p.2 n).2 = .left) :=
    (measurable_of_countable (fun a : Bool => a)).comp
      ((show Measurable fun a : Side => decide (a = .left) from fun _ _ => trivial).comp hj.snd)
  have he : Measurable fun p : Coord × CornerPath => ends p.2 (P660.jumpAt p.2 n).1 (decide ((P660.jumpAt p.2 n).2 = .left)) :=
    measurable_varying (f := fun (p : Coord × CornerPath) l => ends p.2 (P660.jumpAt p.2 n).1 l)
      (fun l => (measurable_ends l).comp (measurable_snd.prodMk hj.fst)) hl
  unfold childM
  exact Measurable.ite (measurable_snd (measurableSet_some n)) (Measurable.ite (measurableSet_lt measurable_const hh) measurable_const
    ((measurable_passM b).comp (measurable_fst.prodMk (he.prodMk hh)))) measurable_const

theorem child_eq {v : CornerPath} (h0 : ∀ a t, 0 ≤ sidePath v a t) (hv : v ∈ P660.RankSet) (R : Rim) (i : ℕ) (b : List ℕ) :
    toCoord (R.child v i b) = childM b (rankM v i) (toCoord R) v := by
  rw [← bySize_eq hv]
  unfold Rim.child childM P660.jumpAt
  cases h : jumpEnumeration v (bySize v i) with
  | none => simp [toCoord, Rim.whole]
  | some j =>
    have hj : 0 < j.1 := (((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, h⟩).1
    simp only [Option.isSome_some, ite_true, Option.getD_some]
    split_ifs with hp
    · rfl
    · obtain ⟨t, a⟩ := j
      cases a
      · simp only [Rim.pass, passM, ends, toCoord, Rim.back, Rim.whole, lowest_eq h0 _ hj, decide_true, ite_true]
        split_ifs <;> rfl
      · simp only [Rim.pass, passM, ends, toCoord, Rim.back, Rim.whole, lowest_eq h0 _ hj, reduceCtorEq, decide_false,
          Bool.false_eq_true, ite_false]
        split_ifs <;> rfl

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Almost every fan has typical paths at all addresses. -/
theorem paths_ae {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ z ∂Φ.law, ∀ a, (∀ s t, 0 ≤ sidePath (Φ.path z a) s t) ∧ Φ.path z a ∈ P660.RankSet := by
  have h1 := P660.rankSet_ae
  rw [← (P488.path_law h.1).map_eq] at h1
  have h2 : ∀ᵐ z ∂Φ.law, ∀ a, Φ.path z a ∈ P660.RankSet := ae_all_iff.2 fun a =>
    ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))
  filter_upwards [P660.fan_good h, h2] with z h3 h4 a
  exact ⟨(h3 a).2.1.1, h4 a⟩

/-- **The rim at an address is measurable up to a null set.** -/
theorem rim_aemeasurable {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : AEMeasurable (fun z => toCoord (Φ.rim z a)) Φ.law := by
  induction a using List.reverseRecOn with
  | nil => exact (measurable_const (a := toCoord (startRim Φ.start))).aemeasurable
  | append_singleton a i ih =>
    have hp : Measurable fun z => Φ.path z a := h.1.2.2.1.comp (h.2.2.2.2.1 a)
    have hm : Measurable fun q : (Coord × CornerPath) => childM (a ++ [i]) (rankM q.2 i) q.1 q.2 :=
      measurable_varying (f := fun (q : Coord × CornerPath) n => childM (a ++ [i]) n q.1 q.2)
        (measurable_childM _) ((measurable_rankM i).comp measurable_snd)
    refine (hm.comp_aemeasurable (ih.prodMk hp.aemeasurable)).congr ?_
    filter_upwards [paths_ae h] with z hz
    rw [P660.rim_snoc, child_eq (hz a).1 (hz a).2]
    rfl

theorem birth_aemeasurable {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : AEMeasurable (fun z => (Φ.rim z a).birth) Φ.law :=
  (measurable_fst (α := List ℕ) (β := ℝ × ℝ × ℝ × ℝ)).comp_aemeasurable (rim_aemeasurable h a)

/-- The number `j` of the list which is read at `a`. -/
theorem entry_aemeasurable {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (j : ℕ) :
    AEMeasurable (fun z => Φ.marks z (Φ.rim z a).birth j) Φ.law := by
  have hm : Measurable fun q : (List ℕ → ℕ → ℝ) × List ℕ => q.1 q.2 j :=
    measurable_from_prod_countable_left fun b => (measurable_pi_apply j).comp (measurable_pi_apply b)
  have h1 : AEMeasurable (fun z => (Φ.marks z, (Φ.rim z a).birth)) Φ.law := h.2.2.2.2.2.1.aemeasurable.prodMk (birth_aemeasurable h a)
  exact hm.comp_aemeasurable h1

#print axioms rim_aemeasurable
end CriticalFK.P912
