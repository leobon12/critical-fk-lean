import CriticalFK.P1560

/-! P1825: few large children at EVERY address of the tree of one question (`P1560.childTight` is the case of the root), and
so finitely many addresses for the nodes which are large together with all nodes above them. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 P967 P559 P1560
open P1295 (nodePerim finitePayload)
open F14 (Step)

theorem descend_append {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (a : List ℕ) (i : ℕ) :
    descendCaller x c (a ++ [i]) = (descendCaller x c a).bind fun d => (callerChildren x d)[i]? := by
  induction a generalizing c with
  | nil => simp [descendCaller]
  | cons j a ih =>
    simp only [List.cons_append, descendCaller, ih]
    cases (callerChildren x c)[j]? <;> rfl

theorem tree_append {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (a b : List ℕ) :
    descendCaller x c (a ++ b) = (descendCaller x c a).bind fun d => descendCaller x d b := by
  induction a generalizing c with
  | nil => simp [descendCaller]
  | cons j a ih =>
    simp only [List.cons_append, descendCaller, ih]
    cases (callerChildren x c)[j]? <;> rfl

theorem place_at {X : S48.FanInput} {P unit δ : ℝ} (hP : 1 < P) (hδ : 0 < δ) {k i : ℕ} {a : S12.Address}
    (h : δ ≤ nodePerim (diskTree X.1 X.2 P unit k (a ++ [i]))) :
    ∃ r, nodeRecord X k a = some (true,r) ∧ i ≤ (bigSteps (δ * P) r.2).card := by
  have hP0 : 0 < P := by linarith
  have key : ∀ (J : JoinedDisk X.1.1 X.1.2) (T : Unit ⊕ S12.PrimaryNode), joinedDisk X.1.2 = some J →
      T = (match descendCaller (J.sample,X.2) (queryStart J X.2 k) (a ++ [i]) with
        | none => .inl ()
        | some c => .inr (callerNode (J.sample,X.2) c (Encodable.encode (a ++ [i])) P unit)) →
      δ ≤ nodePerim T →
      ∃ r, nodeRecord X k a = some (true,r) ∧ i ≤ (bigSteps (δ * P) r.2).card := by
    intro J T hJ hT hle
    cases hd : descendCaller (J.sample,X.2) (queryStart J X.2 k) (a ++ [i]) with
    | none =>
      rw [hd] at hT
      rw [hT] at hle
      exact absurd hle (not_le.2 hδ)
    | some d =>
      rw [hd] at hT
      rw [hT] at hle
      rw [descend_append, Option.bind_eq_some_iff] at hd
      obtain ⟨c, hc, h1⟩ := hd
      have h2 : δ * P ≤ d.disk.filling.1 := by
        refine le_trans ?_ (perim_le d (Encodable.encode (a ++ [i])) (unit := unit) hP)
        gcongr
      obtain ⟨h3, h4⟩ := child_place h1 h2
      refine ⟨(S48.callerSplit (J.sample,X.2) c, S48.callerSteps (J.sample,X.2) c), ?_, h4⟩
      unfold nodeRecord
      rw [hJ]
      simp [hc, h3]
  cases hJ : joinedDisk X.1.2 with
  | none =>
    exfalso
    have : diskTree X.1 X.2 P unit k (a ++ [i]) = .inl () := by
      cases k <;> simp [diskTree, diskFreshTree, diskQueryTree, hJ, S12.emptyPrimary]
    rw [this] at h
    exact absurd h (not_le.2 hδ)
  | some J =>
    refine key J _ hJ ?_ h
    cases k <;> simp only [diskTree, diskFreshTree, diskQueryTree, hJ, queryStart] <;>
      (split <;> rename_i h9 <;> rw [h9])

/-- `P1560.query_children` at the node a. -/
theorem children_at (P : ℕ → ℝ) (hP : ∀ j, 0 < P j) (hl : Tendsto P atTop atTop) (K : ℝ) (k : ℕ) (a : S12.Address)
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ N : ℕ, ∀ᶠ j in atTop, ∀ n : ℕ, (n:ℝ) ≤ K * P j →
      S48.fanLaw n {X | ∃ i ≥ N, δ ≤ nodePerim
        (diskTree X.1 X.2 (P j) (pairAreaUnit (P j)) k (a ++ [i]))} ≤ η := by
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨M, L, h3⟩ := P1663.Gap3_of k a (η/2) hη2
  obtain ⟨C, hC, h2⟩ := P1662.Gap2_of k a M
  let R : ℝ := L * (|K| + 1)
  have hθ : 0 < η / 2 / (C+1) := ENNReal.div_pos hη2.ne' (by finiteness)
  obtain ⟨N, h1⟩ := words_few P hP hl R L hδ hθ
  refine ⟨N + 1, ?_⟩
  filter_upwards [h1, hl.eventually_gt_atTop 1] with j hj hj1 n hn
  let A : Set (S08.SideLengths × List Step) :=
    {r | ((r.1.perimeter:ℝ) ≤ R * P j ∧ ∀ s, r.1.perimeter ≤ L * (r.1.get s + 1)) ∧
      N < (bigSteps (δ * P j) r.2).card}
  have hA := h2 n A (η / 2 / (C+1)) fun b => by
    by_cases hb : (b.perimeter:ℝ) ≤ R * P j ∧ ∀ s, b.perimeter ≤ L * (b.get s + 1)
    · exact (measure_mono fun s hs => hs.2).trans (hj b hb.1 hb.2)
    · have : {s : S08.PeelingSequence | (b,S48.stopWord s) ∈ A} = ∅ :=
        eq_empty_of_forall_notMem fun s hs => hb hs.1
      rw [this, measure_empty]
      exact zero_le
  refine (measure_mono (t := _ ∪ _) fun X hX => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h3 n) (hA.trans ?_)).trans (ENNReal.add_halves η).le))
  · by_cases hg : SurvivorAbove X k a M ∨ ∃ t r, nodeRecord X k a = some (t,r) ∧
        (L * (n+1) < r.1.perimeter ∨ t = true ∧ ∃ s, L * (r.1.get s + 1) < r.1.perimeter)
    · exact Or.inl hg
    · push Not at hg
      right
      obtain ⟨i, hi, hle⟩ := hX
      obtain ⟨r, hr, hc⟩ := place_at hj1 hδ hle
      have g1 := (hg.2 true r hr).1
      have hsize : (r.1.perimeter:ℝ) ≤ R * P j := by
        have e1 : (r.1.perimeter:ℝ) ≤ L * (n+1) := by exact_mod_cast g1
        refine e1.trans ?_
        have e2 : (n:ℝ) + 1 ≤ (|K| + 1) * P j := by
          nlinarith [le_abs_self K, hP j]
        calc (L:ℝ) * (n+1) ≤ L * ((|K| + 1) * P j) := by gcongr
          _ = R * P j := by ring
      exact ⟨hg.1, r, ⟨⟨hsize, (hg.2 true r hr).2 rfl⟩, by omega⟩, hr⟩
  · calc C * (η / 2 / (C+1)) ≤ (C+1) * (η / 2 / (C+1)) := by gcongr; exact le_self_add
      _ = η / 2 := ENNReal.mul_div_cancel (by positivity) (by finiteness)

theorem large_at (P unit δ : ℝ) (k N : ℕ) (a : S12.Address) :
    MeasurableSet {X : S48.FanInput | ∃ i ≥ N, δ ≤ nodePerim (P967.diskTree X.1 X.2 P unit k (a ++ [i]))} := by
  have h (i : ℕ) : MeasurableSet {X : S48.FanInput | δ ≤ nodePerim (P967.diskTree X.1 X.2 P unit k (a ++ [i]))} :=
    measurableSet_le measurable_const (P1295.continuous_nodePerim.measurable.comp
      ((measurable_pi_apply (a ++ [i])).comp (P967.diskTree_measurable P unit k)))
  have e : {X : S48.FanInput | ∃ i ≥ N, δ ≤ nodePerim (P967.diskTree X.1 X.2 P unit k (a ++ [i]))} =
      ⋃ i, ⋃ _ : i ≥ N, {X | δ ≤ nodePerim (P967.diskTree X.1 X.2 P unit k (a ++ [i]))} := by ext; simp
  rw [e]
  exact .iUnion fun i => .iUnion fun _ => h i

section Payload
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

/-- `P1560.childTight` at the node a. -/
theorem tight_at (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (b : Fin c.blocks)
    (bound i q : ℕ) (a : S12.Address) {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ N : ℕ, ∀ᶠ j in atTop,
      finiteChartMeasure p c bound j {z | ∃ k ≥ N,
        δ ≤ nodePerim (payloadTree (finitePayload p F c b j z) i (q+1) (a ++ [k]))} ≤ η := by
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη4 : 0 < η / 2 / 2 := ENNReal.half_pos hη2.ne'
  have hP : ∀ j, 0 < p.scale j := fun j => (hp.1.1.2.1 j).1
  have hm := fun j => P551.finiteJointAt_measurable P505.FiniteFanRealization_of P967.readout_borel
    P967.cut_borel p hp.1 F hp.2.1.1 c j
  have := (P1290.nice_joint c).bo
  let g : BlockJoint c → ℝ := fun x => ((x.2.1 b).2.1 i).2.2.1 3
  have hg : Continuous g := by fun_prop
  obtain ⟨K, hK⟩ := weak_bounded (hp.2.2.2.2.2 c bound).2.2.2.1 hg hη2
  obtain ⟨C, hC, h2⟩ := P1664.Gap4_of Ω p hp.1 c bound b i K (η/2/2) hη4
  have hθ : 0 < η / 2 / 2 / (C+1) := ENNReal.div_pos hη4.ne' (by finiteness)
  obtain ⟨N, h1⟩ := children_at p.scale hP hp.1.1.1 K (q+1) a hδ hθ
  refine ⟨N, ?_⟩
  filter_upwards [h1, h2, hK] with j g1 g2 g0
  have g3 := g2 _ (large_at (p.scale j) (pairAreaUnit (p.scale j)) δ (q+1) N a) _ g1
  have g4 : C * (η / 2 / 2 / (C+1)) ≤ η / 2 / 2 := by
    calc _ ≤ (C+1) * (η / 2 / 2 / (C+1)) := by gcongr; exact le_self_add
      _ = _ := ENNReal.mul_div_cancel (by positivity) (by finiteness)
  have g5 := g3.trans ((add_le_add le_rfl g4).trans (ENNReal.add_halves (η/2)).le)
  have g6 : finiteChartMeasure p c bound j {z | (K : ℝ) < g (finiteJointAt p F c j z)} ≤ η / 2 := by
    change (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) {x | (K : ℝ) < g x} ≤ _ at g0
    rwa [Measure.map_apply (hm j) (isOpen_lt continuous_const hg).measurableSet] at g0
  refine (measure_mono (t := _ ∪ _) fun z hz => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add g6 g5).trans (ENNReal.add_halves η).le))
  by_cases hs : ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1.1 : ℝ) /
      p.scale j ≤ K
  · refine Or.inr ⟨(div_le_iff₀ (hP j)).1 hs, ?_⟩
    obtain ⟨k, hk, hle⟩ := hz
    refine ⟨k, hk, ?_⟩
    unfold finitePayload actualBlockPair at hle
    rwa [P1560.payload_tree] at hle
  · exact Or.inl (not_le.1 hs)

/-- **Finitely many addresses.** The nodes of length n which are large, together with all nodes above them, are found in a finite
set, outside of small mass. -/
theorem deep_tight (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (b : Fin c.blocks)
    (bound i q n : ℕ) {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ A : Finset S12.Address, ∀ᶠ j in atTop,
      finiteChartMeasure p c bound j {z | ∃ a : S12.Address, a.length = n ∧ a ∉ A ∧
        ∀ l, 1 ≤ l → l ≤ n → δ ≤ nodePerim (payloadTree (finitePayload p F c b j z) i (q+1) (a.take l))} ≤ η := by
  induction n generalizing η with
  | zero =>
    refine ⟨{[]}, .of_forall fun j => ?_⟩
    have : {z : Ω × MosaicMarks | ∃ a : S12.Address, a.length = 0 ∧ a ∉ ({[]} : Finset S12.Address) ∧
        ∀ l, 1 ≤ l → l ≤ 0 → δ ≤ nodePerim (payloadTree (finitePayload p F c b j z) i (q+1) (a.take l))} = ∅ := by
      ext z; simp
    rw [this, measure_empty]; exact zero_le
  | succ n ih =>
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨A, hA⟩ := ih hη2
    obtain ⟨θ, hθ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hη2.ne' A
    choose N hN using fun a : A => tight_at (F := F) hp c b bound i q a.1 hδ (show (0:ℝ≥0∞) < θ a from by exact_mod_cast hθ a)
    refine ⟨A.attach.biUnion fun a => (Finset.range (N a)).image fun k => a.1 ++ [k], ?_⟩
    filter_upwards [hA, eventually_all.2 hN] with j h1 h2
    refine (measure_mono (t := _ ∪ ⋃ a : A, _) fun z hz => ?_).trans ((measure_union_le _ _).trans
      ((add_le_add h1 (((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum h2)).trans hsum.le)).trans (ENNReal.add_halves η).le))
    obtain ⟨a, hl, ha, h⟩ := hz
    have hn : n < a.length := by omega
    have e : a = a.take n ++ [a[n]] := by
      rw [← List.take_succ_eq_append_getElem hn, List.take_of_length_le (by omega)]
    by_cases hm : a.take n ∈ A
    · refine Or.inr (mem_iUnion.2 ⟨⟨_, hm⟩, a[n], ?_, ?_⟩)
      · by_contra hlt
        refine ha (Finset.mem_biUnion.2 ⟨⟨_, hm⟩, Finset.mem_attach _ _, Finset.mem_image.2 ⟨a[n], Finset.mem_range.2 (not_le.1 hlt), e.symm⟩⟩)
      · have := h (n+1) (by omega) le_rfl
        rwa [List.take_of_length_le (by omega), e] at this
    · refine Or.inl ⟨a.take n, List.length_take_of_le hn.le, hm, fun l h1 h2 => ?_⟩
      rw [List.take_take, min_eq_left h2]
      exact h l h1 (by omega)
end Payload
end CriticalFK.P1825
