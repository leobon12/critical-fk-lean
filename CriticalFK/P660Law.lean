import CriticalFK.P660Rays

/-! P660: the law of every node of a fan is absolutely continuous to the law of the tree. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open S48 S07

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem frame_script (T : TreeSpace Ω) {s s' : ℕ → Line} (V : ℕ → Ω) : ∀ j, (∀ i ≤ j, s i = s' i) → frame T s V j = frame T s' V j
  | 0, _ => rfl
  | j + 1, h => by
    have h1 := frame_script T V j fun i hi => h i (hi.trans (Nat.le_succ j))
    unfold frame
    rw [h1, h (j + 1) le_rfl]

theorem askOf_script (T : TreeSpace Ω) (a : List ℕ) {s s' : ℕ → Line} (j : ℕ) (h : ∀ i ≤ j, s i = s' i) (x : Past Ω) :
    askOf T a s j x = askOf T a s' j x := by
  have h1 : diskOf T a s j x = diskOf T a s' j x := by
    cases j with
    | zero => rfl
    | succ j => simp only [diskOf, h (j + 1) le_rfl]
  unfold askOf
  rw [h1, frame_script T x.1 j h, h j le_rfl]

/-- The scripts which are used: a finite list, then nothing. -/
def ofList (l : List Line) (j : ℕ) : Line := l.getD j (0, false, [], 0)

theorem exists_list (s : ℕ → Line) (d : ℕ) : ∃ l : List Line, ∀ i ≤ d, ofList l i = s i := by
  refine ⟨(List.range (d + 1)).map s, fun i hi => ?_⟩
  have : i < d + 1 := by omega
  simp [ofList, List.getD_eq_getElem?_getD, List.getElem?_range this]

/-- The clause of the disks. -/
def Gives (Φ : FanSpace T Z) (z : Z) : Prop := ∀ a i, T.disk (Φ.node z (a ++ [i])) = Φ.given z a i

theorem script_ask {Φ : FanSpace T Z} (hw : ∀ w, Φ.start = some w → 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) {a : List ℕ} {z : Z} {d : ℕ}
    (hd : d ≤ a.length) (hg : RayGood Φ a z d) (ha : Aims Φ z) (hy : Gives Φ z) (ω0 : Ω) {j d' : ℕ} (hj : j ≤ d) (hj' : j ≤ d') :
    ask T (Φ.node z (a.take j)) = askOf T a (scriptOf Φ a z) j (past Φ a ω0 d' z) := by
  have hs := state hw hd hg ha j hj
  refine Prod.ext ?_ ?_
  · change T.disk _ = diskOf _ _ _ _ _
    cases j with
    | zero => rfl
    | succ j =>
      have hjl : j < a.length := by omega
      have h1 : (past Φ a ω0 d' z).1 j = Φ.node z (a.take j) := by
        have : j < d' := by omega
        simp [past, this]
      unfold diskOf
      dsimp only
      rw [h1]
      have h2 := hy (a.take j) (a.getD j 0)
      rw [← take_step hjl] at h2
      rw [h2]
      unfold FanSpace.given
      rw [← take_step hjl]
      have h3 : Φ.Fresh z (a.take (j + 1)) ↔ (scriptOf Φ a z (j + 1)).2.1 = true := by
        have : a.take (j + 1) ≠ [] := by rw [take_step hjl]; simp
        simp [FanSpace.Fresh, scriptOf, this]
      by_cases hf : Φ.Fresh z (a.take (j + 1))
      · rw [ite_eq_left hf, ite_eq_left (h3.1 hf)]; rfl
      · rw [ite_eq_right hf, ite_eq_right (fun h => hf (h3.2 h))]; rfl
  · change sidePath (Φ.path z (a.take j)) .left 0 = _
    rw [(aim ha a j).2]
    unfold askOf Rim.own
    dsimp only
    have h1 : frame T (scriptOf Φ a z) (past Φ a ω0 d' z).1 j = frame T (scriptOf Φ a z) (fun i => Φ.node z (a.take i)) j :=
      frame_congr T _ j fun i hi => by simp [past, hi.trans_le hj']
    rw [h1, hs.frame]
    rfl

theorem affine_null {E : Set ℝ} (hE : (volume : Measure ℝ) E = 0) (o : ℝ) {r : ℝ} (hr : r ≠ 0) :
    I01.seedLaw {t | (t - o) * r ∈ E} = 0 := by
  have h1 : (volume : Measure ℝ) {t | (t - o) * r ∈ E} = 0 := by
    have : {t : ℝ | (t - o) * r ∈ E} = (fun t => t + -o) ⁻¹' ((fun t => t * r) ⁻¹' E) := by ext t; simp [sub_eq_add_neg]
    rw [this, measure_preimage_add_right, Real.volume_preimage_mul_right hr, hE, mul_zero]
  exact Measure.restrict_apply_le _ _ |>.trans h1.le |>.antisymm bot_le

theorem unit_prob (hT : IsDiskTree T) : IsProbabilityMeasure unitLaw := by
  rw [← hT.2.2.2.2.2.1]; have := hT.1; exact (Measure.isProbabilityMeasure_map_iff hT.2.1.aemeasurable).2 inferInstance

/-- The three almost sure clauses along a ray. -/
theorem ray_ae {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (d : ℕ)
    (hac : ∀ j < d, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law) : ∀ᵐ z ∂Φ.law, RayGood Φ a z d ∧ Aims Φ z ∧ Gives Φ z := by
  have h1 : ∀ᵐ z ∂Φ.law, ∀ j < d, GoodStep T (Φ.node z (a.take j)) := by
    rw [ae_all_iff]; intro j
    by_cases hj : j < d
    · filter_upwards [ae_of_ae_map (h.2.2.2.2.1 _).aemeasurable ((hac j hj).ae_le (goodStep_ae h.1))] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hj
  filter_upwards [h1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1] with z a b c using ⟨a, c, b⟩

theorem disk_law {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {d : ℕ} (hd : d ≤ a.length)
    (hac : ∀ j < d, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law) :
    Φ.law.map (fun z => T.disk (Φ.node z (a.take d))) ≪ unitLaw := by
  have hT := h.1
  have hu := unit_prob hT
  have hp := h.2.2.2.1
  have hn := h.2.2.2.2.1
  refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
  rw [Measure.map_apply (f := fun z => T.disk (Φ.node z (a.take d))) (hT.2.1.comp (hn _)) hB]
  cases d with
  | zero =>
    have h1 := congrArg Measure.fst h.2.2.2.2.2.2.1
    have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (hT.2.1.comp (hn [])).prodMk h.2.2.2.2.2.1
    have : IsProbabilityMeasure (Measure.infinitePi fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw) := by infer_instance
    rw [Measure.fst_prod, Measure.fst, Measure.map_map measurable_fst hm] at h1
    rw [← h1, Measure.map_apply (measurable_fst.comp hm) hB] at h0
    exact h0
  | succ d =>
    have htu : MeasurableSet {q : LoopDisk × ℝ | turn q.2 q.1 ∈ B} := (measurable_turn2.comp measurable_swap) hB
    let Bad : Set LoopDisk := {y | I01.seedLaw {t | turn t y ∈ B} ≠ 0}
    have hBad : MeasurableSet Bad := (measurable_measure_prodMk_left htu (measurableSet_singleton 0)).compl
    have hBad0 : unitLaw Bad = 0 := by
      have hm : MeasurableSet {q : ℝ × LoopDisk | turn q.1 q.2 ∈ B} := measurable_turn2 hB
      have h1 : (I01.seedLaw.prod unitLaw) {q | turn q.1 q.2 ∈ B} = 0 := by
        rw [Measure.measure_prod_null hm]
        refine Filter.Eventually.of_forall fun t => ?_
        change unitLaw (turn t ⁻¹' B) = 0
        rw [← Measure.map_apply (P651.measurable_turn t) hB, P651.turn_law]; exact h0
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hm] at h1
      exact ae_iff.1 ((Measure.measure_prod_null (measurable_swap hm)).1 h1)
    have h2 : ∀ᵐ z ∂Φ.law, ∀ n, T.disk (T.shift n (Φ.node z (a.take d))) ∉ B ∧ T.disk (T.shift n (Φ.node z (a.take d))) ∉ Bad := by
      have h3 : ∀ᵐ ω ∂T.law, ∀ n, T.disk (T.shift n ω) ∉ B ∧ T.disk (T.shift n ω) ∉ Bad := by
        rw [ae_all_iff]; intro n
        have h4 : ∀ᵐ y ∂T.law.map T.disk, y ∉ B ∧ y ∉ Bad := by
          rw [hT.2.2.2.2.2.1]; exact (measure_eq_zero_iff_ae_notMem.1 h0).and (measure_eq_zero_iff_ae_notMem.1 hBad0)
        have h5 := ae_of_ae_map hT.2.1.aemeasurable h4
        rw [← shift_law hT n] at h5
        exact ae_of_ae_map (hT.2.2.2.1 n).aemeasurable h5
      exact ae_of_ae_map (hn _).aemeasurable ((hac d (Nat.lt_succ_self d)).ae_le h3)
    let S : ℕ → Set (Past Ω) := fun n => {x | T.disk (T.shift n (x.1 d)) ∉ Bad ∧ turn (x.2.2 (a.take (d + 1)) 0) (T.disk (T.shift n (x.1 d))) ∈ B}
    have hSm : ∀ n, MeasurableSet (S n) := fun n => by
      have hp : Measurable fun x : Past Ω => T.disk (T.shift n (x.1 d)) :=
        hT.2.1.comp ((hT.2.2.2.1 _).comp ((measurable_pi_apply d).comp measurable_fst))
      exact (hp hBad).compl.inter ((measurable_turn2.comp ((measurable_mark _ _).prodMk hp)) hB)
    have hS0 : ∀ n, NullFor (a.take (d + 1), 0) (S n) := fun n V y m => by
      by_cases hb : T.disk (T.shift n (V d)) ∈ Bad
      · have : {t | (V, y, put m (a.take (d + 1), 0) t) ∈ S n} = ∅ := by
          ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun h => h.1 hb
        rw [this, measure_empty]
      · refine measure_mono_null (fun t ht => ?_) (not_not.1 hb)
        have := ht.2
        change turn (put m (a.take (d + 1), 0) t (a.take (d + 1)) 0) _ ∈ B at this
        rw [put_same m (a.take (d + 1), 0) t] at this
        exact this
    have h3 : ∀ᵐ z ∂Φ.law, ∀ q : List Line × ℕ, Follows Φ a ω0 (ofList q.1) (d + 1) z → past Φ a ω0 (d + 1) z ∉ S q.2 := by
      rw [ae_all_iff]; rintro ⟨l, n⟩
      refine unread_null h a ω0 (ofList l) (d + 1) hd hac (fun j hj hr => ?_) _ (hSm n) (hS0 n)
      rcases hr with hr | ⟨-, hr⟩
      · exact absurd (congrArg Prod.snd hr) (by simp)
      · have := congrArg List.length (congrArg Prod.fst hr)
        simp only [List.length_take] at this
        omega
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h2, h3, ray_ae h a d fun j hj => hac j (by omega)] with z h4 h5 ⟨h6, h7, h8⟩ hzB
    change T.disk (Φ.node z (a.take (d + 1))) ∈ B at hzB
    have hdl : d < a.length := by omega
    have h9 := h8 (a.take d) (a.getD d 0)
    rw [← take_step hdl] at h9
    rw [h9] at hzB
    unfold FanSpace.given at hzB
    rw [← take_step hdl] at hzB
    dsimp only at hzB
    split_ifs at hzB with hf
    · obtain ⟨l, hl⟩ := exists_list (scriptOf Φ a z) d
      refine h5 (l, bySize (Φ.path z (a.take d)) (a.getD d 0)) (fun j hj => ?_) ?_
      · rw [script_ask h.2.2.1 (by omega) h6 h7 h8 ω0 (Nat.lt_succ_iff.1 hj) hj.le]
        exact (askOf_script T a j (fun i hi => hl i (by omega)) _).symm
      · have e : (past Φ a ω0 (d + 1) z).1 d = Φ.node z (a.take d) := by simp [past]
        change T.disk (T.shift _ ((past Φ a ω0 (d + 1) z).1 d)) ∉ Bad ∧
          turn (Φ.marks z (a.take (d + 1)) 0) (T.disk (T.shift _ ((past Φ a ω0 (d + 1) z).1 d))) ∈ B
        rw [e]
        exact ⟨(h4 _).2, hzB⟩
    · exact (h4 _).1 hzB

theorem ask_law {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {d : ℕ} (hd : d ≤ a.length)
    (hac : ∀ j < d, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law) :
    Φ.law.map (fun z => ask T (Φ.node z (a.take d))) ≪ unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hT := h.1
  have hu := unit_prob hT
  have hn := h.2.2.2.2.1
  have hk := measurable_ask hT
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply (f := fun z => ask T (Φ.node z (a.take d))) (hk.comp (hn _)) hN]
  let Bad : Set LoopDisk := {y | (volume.restrict (Ioo (0 : ℝ) 1)) (Prod.mk y ⁻¹' N) ≠ 0}
  have hBad : MeasurableSet Bad := (measurable_measure_prodMk_left hN (measurableSet_singleton 0)).compl
  have hBad0 : unitLaw Bad = 0 := ae_iff.1 ((Measure.measure_prod_null hN).1 h0)
  have h1 : ∀ᵐ z ∂Φ.law, T.disk (Φ.node z (a.take d)) ∉ Bad :=
    ae_of_ae_map (hT.2.1.comp (hn _)).aemeasurable ((disk_law h a ω0 hd hac).ae_le (measure_eq_zero_iff_ae_notMem.1 hBad0))
  let S : List Line → Set (Past Ω) := fun l => {x | diskOf T a (ofList l) d x ∉ Bad ∧ (frame T (ofList l) x.1 d).2 ≠ 0 ∧
    (askOf T a (ofList l) d x).2 ∈ Ioo (0 : ℝ) 1 ∧ askOf T a (ofList l) d x ∈ N}
  have hSm : ∀ l, MeasurableSet (S l) := fun l => by
    have m1 := measurable_askOf hT a (ofList l) d
    exact (measurable_diskOf hT a (ofList l) d hBad).compl.inter
      (((((measurable_frame hT (ofList l) d).comp measurable_fst).snd) (measurableSet_singleton 0)).compl.inter
        ((m1.snd measurableSet_Ioo).inter (m1 hN)))
  have hS0 : ∀ l, NullFor ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1) (S l) := fun l V y m => by
    set e : List ℕ × ℕ := ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1) with he
    have hy : ∀ t, diskOf T a (ofList l) d (V, y, put m e t) = diskOf T a (ofList l) d (V, y, m) :=
      diskOf_put T a (ofList l) d (fun _ h => absurd (congrArg Prod.snd h) (by simp [he])) V y m
    by_cases hb : diskOf T a (ofList l) d (V, y, m) ∈ Bad ∨ (frame T (ofList l) V d).2 = 0
    · have : {t | (V, y, put m e t) ∈ S l} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨g1, g2, -⟩
        rw [hy] at g1
        exact hb.elim g1 g2
      rw [this, measure_empty]
    · rw [not_or] at hb
      have h2 : (volume : Measure ℝ) (Prod.mk (diskOf T a (ofList l) d (V, y, m)) ⁻¹' N ∩ Ioo 0 1) = 0 := by
        have := not_not.1 hb.1
        rwa [Measure.restrict_apply (measurable_prodMk_left hN)] at this
      refine measure_mono_null (fun t ht => ?_) (affine_null h2 (frame T (ofList l) V d).1 hb.2)
      obtain ⟨-, -, g3, g4⟩ := ht
      have g5 : askOf T a (ofList l) d (V, y, put m e t) =
          (diskOf T a (ofList l) d (V, y, m), (t - (frame T (ofList l) V d).1) * (frame T (ofList l) V d).2) := by
        unfold askOf
        rw [hy]
        have := put_same m e t
        dsimp only [he] at this ⊢
        rw [this]
      rw [g5] at g3 g4
      exact ⟨g4, g3⟩
  have h3 : ∀ᵐ z ∂Φ.law, ∀ l : List Line, (∀ j < d, ¬ Reads a (ofList l) j ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1)) →
      Follows Φ a ω0 (ofList l) d z → past Φ a ω0 d z ∉ S l := by
    rw [ae_all_iff]; intro l
    by_cases hr : ∀ j < d, ¬ Reads a (ofList l) j ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1)
    · filter_upwards [unread_null h a ω0 (ofList l) d hd hac hr _ (hSm l) (hS0 l)] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hr
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1, h3, ray_ae h a d hac] with z h4 h5 ⟨h6, h7, h8⟩ hzN
  obtain ⟨l, hl⟩ := exists_list (scriptOf Φ a z) d
  have hst := state h.2.2.1 hd h6 h7 d le_rfl
  have ham := aim h7 a d
  have hq : ∀ j ≤ d, ask T (Φ.node z (a.take j)) = askOf T a (ofList l) j (past Φ a ω0 d z) := fun j hj => by
    rw [script_ask h.2.2.1 hd h6 h7 h8 ω0 hj hj]
    exact (askOf_script T a j (fun i hi => hl i (by omega)) _).symm
  refine h5 l (fun j hj hr => ?_) (fun j hj => hq j hj.le) ⟨?_, ?_, ?_, ?_⟩
  · rw [hl d le_rfl] at hr
    rcases hr with hr | ⟨-, hr⟩
    · rw [hl j hj.le] at hr
      have e1 := congrArg Prod.fst hr
      have e2 := congrArg Prod.snd hr
      dsimp only at e1 e2
      refine hst.old j hj e1.symm ?_
      rw [← e1, ← e2]
      exact ham.1
    · exact absurd (congrArg Prod.snd hr) (by simp)
  · have := congrArg Prod.fst (hq d le_rfl)
    change diskOf _ _ _ _ _ ∉ Bad
    change T.disk _ = diskOf _ _ _ _ _ at this
    rw [← this]; exact h4
  · have e1 : frame T (ofList l) (past Φ a ω0 d z).1 d = frame T (scriptOf Φ a z) (fun i => Φ.node z (a.take i)) d := by
      rw [frame_script T _ d hl]
      exact frame_congr T _ d fun i hi => by simp [past, hi]
    change (frame T (ofList l) (past Φ a ω0 d z).1 d).2 ≠ 0
    rw [e1, hst.frame]
    exact hst.rate.ne'
  · rw [← hq d le_rfl]
    change sidePath (Φ.path z (a.take d)) .left 0 ∈ _
    rw [ham.2]
    exact hst.inside _ ham.1
  · rw [← hq d le_rfl]; exact hzN

/-- **Every node of a fan is absolutely continuous to the sample of the tree.** -/
theorem node_law {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : Φ.law.map (fun z => Φ.node z a) ≪ T.law := by
  have hT := h.1
  have hp := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have key : ∀ d ≤ a.length, Φ.law.map (fun z => Φ.node z (a.take d)) ≪ T.law := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      have h1 := ask_law h a ω0 hd fun j hj => ih j hj (by omega)
      rw [← h.2.1] at h1
      have hf := h
      obtain ⟨-, -, -, -, h2, -, -, -, -, κ, hκ, hlaw⟩ := h
      refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
      rw [Measure.map_apply (h2 _) hB]
      have h3 := h1.ae_le (redraw_ae hT hκ (P := fun ω => ω ∉ B) (measure_eq_zero_iff_ae_notMem.1 h0))
      have h4 := ae_of_ae_map ((measurable_ask hT).comp (h2 _)).aemeasurable h3
      have h5 := ray_law hf a ω0 hlaw hd (A := univ) MeasurableSet.univ hB
      rw [preimage_univ, univ_inter, Measure.restrict_univ] at h5
      rw [h5, lintegral_eq_zero_iff' (f := fun z => κ (ask T (Φ.node z (a.take d))) B) ((Kernel.measurable_coe κ hB).comp ((measurable_ask hT).comp (h2 _))).aemeasurable]
      filter_upwards [h4] with z hz
      exact measure_eq_zero_iff_ae_notMem.2 hz
  have := key a.length le_rfl
  simpa using this

theorem fan_good {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ a, GoodStep T (Φ.node z a) := by
  rw [ae_all_iff]; intro a
  exact ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((node_law h a).ae_le (goodStep_ae h.1))

end CriticalFK.P660
#print axioms CriticalFK.P660.fan_good
