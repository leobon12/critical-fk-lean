import CriticalFK.P1881Words
import CriticalFK.P1825Plan

/-! P1881: `P1825.Gap4`, in the tree of one question two children of one node do not have the same positive perimeter. Two children with
perimeters at least κP are two large steps of the word of their parent (the survivor of the route is bounded, `P1663.Gap3_of`), and
two large steps of a peeling word do not have almost the same size (`twins_small`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1881
open I01 P967 P559 P1560
open P1295 (nodePerim finitePayload)
open F14 (Step)

/-- Two entries at different places of a list have different places in every permutation of it. -/
theorem two_places {α : Type*} {l l' : List α} (h : l.Perm l') {k k' : ℕ} (hk : k ≠ k') {d d' : α} (h1 : l[k]? = some d)
    (h2 : l[k']? = some d') : ∃ i i' : ℕ, i ≠ i' ∧ l'[i]? = some d ∧ l'[i']? = some d' := by
  induction h generalizing k k' with
  | nil => simp at h1
  | cons x h ih =>
    rcases k with _ | k <;> rcases k' with _ | k'
    · exact absurd rfl hk
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h1 h2
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (h.mem_iff.1 (List.mem_of_getElem? h2))
      exact ⟨0, i + 1, by omega, by simpa using h1, by simpa using hi⟩
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h1 h2
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (h.mem_iff.1 (List.mem_of_getElem? h1))
      exact ⟨i + 1, 0, by omega, by simpa using hi, by simpa using h2⟩
    · simp only [List.getElem?_cons_succ] at h1 h2
      obtain ⟨i, i', h3, h4, h5⟩ := ih (by omega) h1 h2
      exact ⟨i + 1, i' + 1, by omega, by simpa using h4, by simpa using h5⟩
  | swap x y l =>
    let f : ℕ → ℕ := fun n => match n with | 0 => 1 | 1 => 0 | n + 2 => n + 2
    have hf : ∀ n, (x :: y :: l)[f n]? = (y :: x :: l)[n]? := fun n => by
      rcases n with _ | _ | n <;> simp [f]
    refine ⟨f k, f k', ?_, (hf k).trans h1, (hf k').trans h2⟩
    rcases k with _ | _ | k <;> rcases k' with _ | _ | k' <;> simp [f] at hk ⊢ <;> omega
  | trans _ _ ih1 ih2 =>
    obtain ⟨i, i', h3, h4, h5⟩ := ih1 hk h1 h2
    exact ih2 h3 h4 h5

/-- A node which is not small: its caller, the caller of its parent, its perimeter up to two slots. -/
theorem tree_caller {X : S48.FanInput} {P unit κ : ℝ} (hP : 1 < P) (hκ : 0 < κ) {q i : ℕ} {a : S12.Address}
    (h : κ ≤ nodePerim (diskTree X.1 X.2 P unit q (a ++ [i]))) :
    ∃ J, joinedDisk X.1.2 = some J ∧ ∃ c d, descendCaller (J.sample,X.2) (queryStart J X.2 q) a = some c ∧
      (callerChildren (J.sample,X.2) c)[i]? = some d ∧
      nodePerim (diskTree X.1 X.2 P unit q (a ++ [i])) * P ≤ d.disk.filling.1 ∧
      (d.disk.filling.1 : ℝ) ≤ nodePerim (diskTree X.1 X.2 P unit q (a ++ [i])) * P + 2 := by
  have hP0 : 0 < P := by linarith
  have key : ∀ (J : JoinedDisk X.1.1 X.1.2) (T : Unit ⊕ S12.PrimaryNode), joinedDisk X.1.2 = some J →
      T = (match descendCaller (J.sample,X.2) (queryStart J X.2 q) (a ++ [i]) with
        | none => .inl ()
        | some c => .inr (callerNode (J.sample,X.2) c (Encodable.encode (a ++ [i])) P unit)) →
      κ ≤ nodePerim T → ∃ J, joinedDisk X.1.2 = some J ∧ ∃ c d, descendCaller (J.sample,X.2) (queryStart J X.2 q) a = some c ∧
        (callerChildren (J.sample,X.2) c)[i]? = some d ∧ nodePerim T * P ≤ d.disk.filling.1 ∧
        (d.disk.filling.1 : ℝ) ≤ nodePerim T * P + 2 := by
    intro J T hJ hT hle
    cases hd : descendCaller (J.sample,X.2) (queryStart J X.2 q) (a ++ [i]) with
    | none =>
      rw [hd] at hT
      rw [hT] at hle
      exact absurd hle (not_le.2 hκ)
    | some d =>
      rw [hd] at hT
      have hd' := hd
      rw [P1825.descend_append, Option.bind_eq_some_iff] at hd'
      obtain ⟨c, hc, h1⟩ := hd'
      refine ⟨J, hJ, c, d, hc, h1, by rw [hT]; exact perim_le d _ hP, ?_⟩
      have h0 := route_at hP (S48.callerSplit (J.sample,X.2) d) (S48.callerSteps (J.sample,X.2) d) 0
      have h2 : callerPath (J.sample,X.2) d P 0 = WithLp.toLp 2 ![((S48.callerSplit (J.sample,X.2) d).left : ℝ) / P,
          ((S48.callerSplit (J.sample,X.2) d).right : ℝ) / P] := by
        rw [P967.callerPath_route]
        simpa [S08.runLengths] using h0
      have h3 := (P1663.split_bounds (x := (J.sample,X.2)) d).1
      rw [hT]
      change _ ≤ (callerPath (J.sample,X.2) d P 0 0 + callerPath (J.sample,X.2) d P 0 1) * P + 2
      rw [h2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← add_div, div_mul_cancel₀ _ hP0.ne']
      unfold S08.SideLengths.perimeter at h3
      exact_mod_cast h3
  cases hJ : joinedDisk X.1.2 with
  | none =>
    exfalso
    have : diskTree X.1 X.2 P unit q (a ++ [i]) = .inl () := by
      cases q <;> simp [diskTree, diskFreshTree, diskQueryTree, hJ, S12.emptyPrimary]
    rw [this] at h
    exact absurd h (not_le.2 hκ)
  | some J =>
    rw [← hJ]
    refine key J _ hJ ?_ h
    cases q <;> simp only [diskTree, diskFreshTree, diskQueryTree, hJ, queryStart] <;>
      (split <;> rename_i h9 <;> rw [h9])

/-- A child which is not the survivor of the route is the detached disk of one step. -/
theorem step_of {n : ℕ} {x : FiniteSample n} {c d : FanCaller (ST1.representative x.1.1)} {i : ℕ}
    (h : ((callerTrace x c).map (detachedCaller x c) ++ (terminalCaller x c).toList)[i]? = some d)
    (hn : terminalCaller x c ≠ some d) : ∃ s : Step, (S48.callerSteps x c)[i]? = some s ∧ s.child = d.disk.filling.1 := by
  rcases lt_or_ge i ((callerTrace x c).map (detachedCaller x c)).length with hi | hi
  · rw [List.getElem?_append_left hi, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    refine ⟨e.step, by simp [S48.callerSteps, he], ?_⟩
    rw [P943.detached_disk, event_of (List.mem_of_getElem? he)]
  · rw [List.getElem?_append_right hi] at h
    have := List.mem_of_getElem? h
    rw [Option.mem_toList] at this
    exact absurd this hn

/-- Two children of almost the same perimeter come from two steps of almost the same size, or one of them is a survivor. -/
theorem twins_of {X : S48.FanInput} {P unit κ δ : ℝ} (hP : 1 < P) (hκ : 0 < κ) (hδP : 2 ≤ δ * P) {q k k' M M' : ℕ} (hk : k ≠ k')
    {a : S12.Address} (hM : (M : ℝ) < κ * P) (hM' : (M' : ℝ) < κ * P)
    (h1 : κ ≤ nodePerim (diskTree X.1 X.2 P unit q (a ++ [k]))) (h2 : κ ≤ nodePerim (diskTree X.1 X.2 P unit q (a ++ [k'])))
    (h3 : |nodePerim (diskTree X.1 X.2 P unit q (a ++ [k])) - nodePerim (diskTree X.1 X.2 P unit q (a ++ [k']))| ≤ δ)
    (h4 : ¬ SurvivorAbove X q (a ++ [k]) M) (h5 : ¬ SurvivorAbove X q (a ++ [k']) M') :
    ∃ r, nodeRecord X q a = some (true,r) ∧ Twins κ (2 * δ) P r.2 := by
  have hP0 : 0 < P := by linarith
  obtain ⟨J, hJ, c, d, hc, hd, b1, b2⟩ := tree_caller hP hκ h1
  obtain ⟨J', hJ', c', d', hc', hd', b3, b4⟩ := tree_caller hP hκ h2
  obtain rfl : J = J' := Option.some.inj (hJ.symm.trans hJ')
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  set u := nodePerim (diskTree X.1 X.2 P unit q (a ++ [k]))
  set u' := nodePerim (diskTree X.1 X.2 P unit q (a ++ [k']))
  have g1 : κ * P ≤ u * P := by gcongr
  have g2 : κ * P ≤ u' * P := by gcongr
  have n1 : terminalCaller (J.sample,X.2) c ≠ some d := fun ht =>
    h4 ⟨J, hJ, a, k, [], rfl, c, d, hc, ht, hd, by exact_mod_cast hM.trans_le (g1.trans b1)⟩
  have n2 : terminalCaller (J.sample,X.2) c ≠ some d' := fun ht =>
    h5 ⟨J, hJ, a, k', [], rfl, c, d', hc, ht, hd', by exact_mod_cast hM'.trans_le (g2.trans b3)⟩
  have ht : (c.target (J.sample,X.2)).isSome := by
    by_contra hn
    rw [P1663.no_children (by simpa using hn)] at hd
    simp at hd
  obtain ⟨i, i', hi, e1, e2⟩ := two_places (List.mergeSort_perm _ _) hk hd hd'
  obtain ⟨s, s1, s2⟩ := step_of e1 n1
  obtain ⟨s', s3, s4⟩ := step_of e2 n2
  refine ⟨(S48.callerSplit (J.sample,X.2) c, S48.callerSteps (J.sample,X.2) c), ?_, i, i', s, s', hi, s1, s3, ?_, ?_, ?_⟩
  · unfold nodeRecord
    rw [hJ]
    simp [hc, ht]
  · rw [s2]; exact g1.trans b1
  · rw [s4]; exact g2.trans b3
  · rw [s2, s4]
    have h6 := abs_le.1 h3
    have h7 : (u - u') * P ≤ δ * P := by gcongr; exact h6.2
    have h8 : -δ * P ≤ (u - u') * P := by gcongr; exact h6.1
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Two children with perimeters above κ and nearer than δ. -/
def Close (κ δ : ℝ) (x y : Unit ⊕ S12.PrimaryNode) : Prop := κ < nodePerim x ∧ κ < nodePerim y ∧ |nodePerim x - nodePerim y| < δ

/-- One critical disk, uniformly in its perimeter. -/
theorem close_disk (P : ℕ → ℝ) (hl : Tendsto P atTop atTop) (K : ℝ) (q : ℕ) (a : S12.Address)
    {k k' : ℕ} (hk : k ≠ k') {κ : ℝ} (hκ : 0 < κ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ δ > 0, ∀ᶠ j in atTop, ∀ n : ℕ, (n:ℝ) ≤ K * P j →
      S48.fanLaw n {X | Close κ δ (diskTree X.1 X.2 (P j) (pairAreaUnit (P j)) q (a ++ [k]))
        (diskTree X.1 X.2 (P j) (pairAreaUnit (P j)) q (a ++ [k']))} ≤ η := by
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη6 : 0 < η / 2 / 3 := ENNReal.div_pos hη2.ne' (by norm_num)
  obtain ⟨M, L, h3⟩ := P1663.Gap3_of q a _ hη6
  obtain ⟨M₁, L₁, h4⟩ := P1663.Gap3_of q (a ++ [k]) _ hη6
  obtain ⟨M₂, L₂, h5⟩ := P1663.Gap3_of q (a ++ [k']) _ hη6
  obtain ⟨C, hC, h2⟩ := P1662.Gap2_of q a M
  let R : ℝ := L * (|K| + 1)
  have hθ : 0 < η / 2 / (C+1) := ENNReal.div_pos hη2.ne' (by finiteness)
  obtain ⟨δ, hδ, h1⟩ := twins_small P hl R L hκ hθ
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [h1, hl.eventually_gt_atTop 1, hl.eventually_gt_atTop (M₁ / κ), hl.eventually_gt_atTop (M₂ / κ),
    hl.eventually_ge_atTop (4 / δ)] with j hj hj1 hj2 hj3 hj4 n hn
  have hPj : 0 < P j := by linarith
  rw [div_lt_iff₀' hκ] at hj2 hj3
  rw [div_le_iff₀' hδ] at hj4
  let A : Set (S08.SideLengths × List Step) :=
    {r | ((r.1.perimeter:ℝ) ≤ R * P j ∧ ∀ s, r.1.perimeter ≤ L * (r.1.get s + 1)) ∧ Twins κ δ (P j) r.2}
  have hA := h2 n A (η / 2 / (C+1)) fun b => by
    by_cases hb : (b.perimeter:ℝ) ≤ R * P j ∧ ∀ s, b.perimeter ≤ L * (b.get s + 1)
    · exact (measure_mono fun s hs => hs.2).trans (hj b hb.1 hb.2)
    · have : {s : S08.PeelingSequence | (b,S48.stopWord s) ∈ A} = ∅ :=
        eq_empty_of_forall_notMem fun s hs => hb hs.1
      rw [this, measure_empty]
      exact zero_le
  have hbad := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add (h3 n) (h4 n))) (h5 n))
  rw [ENNReal.add_thirds] at hbad
  refine (measure_mono (t := _ ∪ _) fun X hX => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hbad (hA.trans ?_)).trans (ENNReal.add_halves η).le))
  · by_cases hg : SurvivorAbove X q a M ∨ ∃ t r, nodeRecord X q a = some (t,r) ∧
        (L * (n+1) < r.1.perimeter ∨ t = true ∧ ∃ s, L * (r.1.get s + 1) < r.1.perimeter)
    · exact Or.inl (Or.inl (Or.inl hg))
    by_cases hs1 : SurvivorAbove X q (a ++ [k]) M₁
    · exact Or.inl (Or.inl (Or.inr (Or.inl hs1)))
    by_cases hs2 : SurvivorAbove X q (a ++ [k']) M₂
    · exact Or.inl (Or.inr (Or.inl hs2))
    push Not at hg
    right
    obtain ⟨c1, c2, c3⟩ := hX
    obtain ⟨r, hr, hc⟩ := twins_of hj1 hκ (δ := δ / 2) (by linarith) hk hj2 hj3 c1.le c2.le c3.le hs1 hs2
    rw [mul_div_cancel₀ _ two_ne_zero] at hc
    have g1 := (hg.2 true r hr).1
    have hsize : (r.1.perimeter:ℝ) ≤ R * P j := by
      have e1 : (r.1.perimeter:ℝ) ≤ L * (n+1) := by exact_mod_cast g1
      refine e1.trans ?_
      have e2 : (n:ℝ) + 1 ≤ (|K| + 1) * P j := by
        nlinarith [le_abs_self K, hPj]
      calc (L:ℝ) * (n+1) ≤ L * ((|K| + 1) * P j) := by gcongr
        _ = R * P j := by ring
    exact ⟨hg.1, r, ⟨⟨hsize, (hg.2 true r hr).2 rfl⟩, hc⟩, hr⟩
  · calc C * (η / 2 / (C+1)) ≤ (C+1) * (η / 2 / (C+1)) := by gcongr; exact le_self_add
      _ = η / 2 := ENNReal.mul_div_cancel (by positivity) (by finiteness)

theorem perim_continuous : Continuous (nodePerim : Unit ⊕ S12.PrimaryNode → ℝ) := P1295.continuous_nodePerim

theorem close_open {X : Type*} [TopologicalSpace X] {f g : X → Unit ⊕ S12.PrimaryNode} (hf : Continuous f) (hg : Continuous g)
    (κ δ : ℝ) : IsOpen {x | Close κ δ (f x) (g x)} := by
  have h1 := perim_continuous.comp hf
  have h2 := perim_continuous.comp hg
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_const h2).inter (isOpen_lt (h1.sub h2).abs continuous_const))

theorem close_measurable (P unit κ δ : ℝ) (q k k' : ℕ) (a : S12.Address) :
    MeasurableSet {X : S48.FanInput | Close κ δ (diskTree X.1 X.2 P unit q (a ++ [k])) (diskTree X.1 X.2 P unit q (a ++ [k']))} := by
  have h (i : ℕ) : Measurable fun X : S48.FanInput => nodePerim (P967.diskTree X.1 X.2 P unit q (a ++ [i])) :=
    P1295.continuous_nodePerim.measurable.comp ((measurable_pi_apply (a ++ [i])).comp (P967.diskTree_measurable P unit q))
  exact (measurableSet_lt measurable_const (h k)).inter ((measurableSet_lt measurable_const (h k')).inter
    (measurableSet_lt ((h k).sub (h k')).abs measurable_const))

section Payload
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

/-- The payload of a block. -/
theorem close_payload (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (b : Fin c.blocks)
    (bound i q : ℕ) (a : S12.Address) {k k' : ℕ} (hk : k ≠ k') {κ : ℝ} (hκ : 0 < κ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ j in atTop, finiteChartMeasure p c bound j {z |
        Close κ δ (payloadTree (finitePayload p F c b j z) i (q+1) (a ++ [k]))
          (payloadTree (finitePayload p F c b j z) i (q+1) (a ++ [k']))} ≤ η := by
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
  obtain ⟨δ, hδ, h1⟩ := close_disk p.scale hp.1.1.1 K (q+1) a hk hκ hθ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, h2, hK] with j g1 g2 g0
  have g3 := g2 _ (close_measurable (p.scale j) (pairAreaUnit (p.scale j)) κ δ (q+1) k k' a) _ g1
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
    unfold finitePayload actualBlockPair at hz
    simp only [mem_ofPred_eq, P1560.payload_tree] at hz
    exact hz
  · exact Or.inl (not_le.1 hs)

/-- In the limit two children of one node of one question do not have the same perimeter above κ. -/
theorem no_ties (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (b : Fin c.blocks) (i q : ℕ) (a : S12.Address) {k k' : ℕ}
    (hk : k ≠ k') : ∀ᵐ x ∂jointEnvelope p L c,
      nodePerim (payloadTree (localInput c b x).1 i (q+1) (a ++ [k])) = nodePerim (payloadTree (localInput c b x).1 i (q+1) (a ++ [k'])) →
        nodePerim (payloadTree (localInput c b x).1 i (q+1) (a ++ [k])) ≤ 0 := by
  have hm := fun j => P551.finiteJointAt_measurable P505.FiniteFanRealization_of P967.readout_borel
    P967.cut_borel p hp.1 F hp.2.1.1 c j
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have hcont (s : S12.Address) : Continuous fun x : BlockJoint c => payloadTree (localInput c b x).1 i (q+1) s := by
    change Continuous fun x : BlockJoint c => payloadTree (x.2.1 b).2 i (q+1) s
    unfold payloadTree; fun_prop
  have key : ∀ n : ℕ, ∀ᵐ x ∂limitChartJoint p L c bound,
      ¬ (1 / ((n:ℝ) + 1) < nodePerim (payloadTree (localInput c b x).1 i (q+1) (a ++ [k])) ∧
        nodePerim (payloadTree (localInput c b x).1 i (q+1) (a ++ [k])) =
          nodePerim (payloadTree (localInput c b x).1 i (q+1) (a ++ [k']))) := fun n => by
    refine measure_eq_zero_iff_ae_notMem.1 (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le)
    rw [zero_add]
    obtain ⟨δ, hδ, h⟩ := close_payload hp c b bound i q a hk (κ := 1 / ((n:ℝ) + 1)) (by positivity) (η := ε) (by exact_mod_cast hε)
    refine (measure_mono ?_).trans (P1295.joint_open_le hp hm bound (close_open (hcont (a ++ [k])) (hcont (a ++ [k'])) (1 / ((n:ℝ) + 1)) δ)
      ENNReal.coe_ne_top h)
    rintro x ⟨h1, h2⟩
    exact ⟨h1, h2 ▸ h1, by rw [h2, sub_self, abs_zero]; exact hδ⟩
  filter_upwards [ae_all_iff.2 key] with x hx he
  by_contra h0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.1 h0)
  exact hx n ⟨hn, he⟩
end Payload

/-- **The piece `Gap4` of the plan of P1825.** The two premises are not used. -/
theorem Gap4_of : CriticalFK.P1825.Gap4 := by
  intro _ _ Ω _ p F L hp c _ b i
  have h : ∀ᵐ x ∂jointEnvelope p L c, P1825.NoTies i (localInput c b x).1 := by
    unfold P1825.NoTies P1825.asked
    refine ae_all_iff.2 fun w => ae_all_iff.2 fun a => ae_all_iff.2 fun k => ae_all_iff.2 fun k' => ae_all_iff.2 fun hk => ?_
    exact no_ties hp c b i _ a hk
  exact h.mono fun x hx _ => hx

end CriticalFK.P1881

#print axioms CriticalFK.P1881.Gap4_of
