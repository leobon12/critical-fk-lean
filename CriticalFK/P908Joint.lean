import CriticalFK.P660Law

/-! P908: jointly with ALL paths above it, a node of a fan is absolutely continuous to a free sample of the tree. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P908
open S48 S07 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The paths at the depths `< d` of the ray `a`. -/
def above (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) (z : Z) (i : ℕ) : CornerPath := T.path ((past Φ a ω0 d z).1 i)

theorem above_succ (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) (z : Z) :
    above Φ a ω0 (d + 1) z = Function.update (above Φ a ω0 d z) d (T.path (Φ.node z (a.take d))) := by
  funext i
  by_cases hi : i = d
  · subst hi; simp [above, past]
  · have : i < d + 1 ↔ i < d := by omega
    rw [Function.update_of_ne hi]
    simp only [above, past, this]

theorem measurable_paths (hT : IsDiskTree T) : Measurable fun V : ℕ → Ω => fun i => T.path (V i) :=
  Measurable.of_eval fun i => hT.2.2.1.comp (measurable_pi_apply i)

theorem measurable_above {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) (d : ℕ) : Measurable (above Φ a ω0 d) :=
  (measurable_paths h.1).comp (measurable_past h a ω0 d).fst

theorem path_shift_law (hT : IsDiskTree T) (n : ℕ) :
    MeasurePreserving (fun ω => (T.path ω, T.disk (T.shift n ω))) T.law ((uniformSplitLaw 1).prod unitLaw) := by
  have := hT.1
  have := P488.split_prob hT
  have hm : Measurable fun ω => (T.path ω, fun n => T.shift n ω) := hT.2.2.1.prodMk (Measurable.of_eval hT.2.2.2.1)
  have h1 : MeasurePreserving (fun ω => (T.path ω, fun n => T.shift n ω)) T.law
    ((uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => T.law)) := ⟨hm, hT.2.2.2.2.2.2.1⟩
  have h2 := measurePreserving_eval_infinitePi (fun _ : ℕ => T.law) n
  have h3 : MeasurePreserving T.disk T.law unitLaw := ⟨hT.2.1, hT.2.2.2.2.2.1⟩
  have := unit_prob hT
  exact ((MeasurePreserving.id (uniformSplitLaw 1)).prod (h3.comp h2)).comp h1

/-- A draw of a kernel avoids a set whose sections are null for the kernel. -/
theorem draw_null {X L : Type} [MeasurableSpace X] [MeasurableSpace L]
    {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel L Ω} [IsMarkovKernel κ] {x : Z → X} {node : Z → Ω} {q : Z → L}
    (hx : Measurable x) (hn : Measurable node) (hq : Measurable q)
    (law : ∀ A B, MeasurableSet A → MeasurableSet B → P (x ⁻¹' A ∩ node ⁻¹' B) = ∫⁻ z in x ⁻¹' A, κ (q z) B ∂P)
    {S : Set (X × Ω)} (hS : MeasurableSet S) (h : ∀ᵐ z ∂P, κ (q z) (Prod.mk (x z) ⁻¹' S) = 0) : ∀ᵐ z ∂P, (x z, node z) ∉ S := by
  let κ' : Kernel Z Ω := κ.comap q hq
  have : IsMarkovKernel κ' := by unfold κ'; infer_instance
  have m1 : Measurable fun p : Z × Ω => (x p.1, p.2) := (hx.comp measurable_fst).prodMk measurable_snd
  have e : P.map (fun z => (x z, node z)) = (P ⊗ₘ κ').map fun p => (x p.1, p.2) := by
    have : IsProbabilityMeasure (P.map fun z => (x z, node z)) :=
      (Measure.isProbabilityMeasure_map_iff (hx.prodMk hn).aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hx.prodMk hn) (hA.prod hB), Measure.map_apply m1 (hA.prod hB)]
    have e2 : (fun p : Z × Ω => (x p.1, p.2)) ⁻¹' A ×ˢ B = (x ⁻¹' A) ×ˢ B := rfl
    rw [e2, Measure.compProd_apply_prod (hx hA) hB]
    exact law A B hA hB
  have h0 : (P.map fun z => (x z, node z)) S = 0 := by
    rw [e, Measure.map_apply m1 hS, Measure.compProd_apply (m1 hS), lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (m1 hS))]
    exact h
  exact measure_eq_zero_iff_ae_notMem.1 (by rwa [Measure.map_apply (hx.prodMk hn) hS] at h0)

abbrev Vec := ℕ → CornerPath

/-- The statement at depth `d`. -/
def Joint (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) : Prop :=
  ∀ S : Set (Vec × Ω), MeasurableSet S → (∀ p, T.law (Prod.mk p ⁻¹' S) = 0) →
    ∀ᵐ z ∂Φ.law, (above Φ a ω0 d z, Φ.node z (a.take d)) ∉ S

theorem disk_joint {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {d : ℕ} (hd : d + 1 ≤ a.length) (ih : Joint Φ a ω0 d)
    {B : Set (Vec × LoopDisk)} (hB : MeasurableSet B) (h0 : ∀ p, unitLaw (Prod.mk p ⁻¹' B) = 0) :
    ∀ᵐ z ∂Φ.law, (above Φ a ω0 (d + 1) z, T.disk (Φ.node z (a.take (d + 1)))) ∉ B := by
  have hT := h.1
  have hu := unit_prob hT
  have hsp := P488.split_prob hT
  have hac : ∀ j < d + 1, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law := fun j _ => node_law h _
  let Bad : Set (Vec × LoopDisk) := {q | I01.seedLaw {t | (q.1, turn t q.2) ∈ B} ≠ 0}
  have hBad : MeasurableSet Bad := by
    have hm : Measurable fun q : (Vec × LoopDisk) × ℝ => (q.1.1, turn q.2 q.1.2) :=
      (measurable_fst.fst).prodMk (measurable_turn2.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (measurable_measure_prodMk_left (hm hB) (measurableSet_singleton 0)).compl
  have hBad0 : ∀ p, unitLaw (Prod.mk p ⁻¹' Bad) = 0 := fun p => by
    have hBp : MeasurableSet (Prod.mk p ⁻¹' B) := measurable_prodMk_left hB
    have hm : MeasurableSet {q : ℝ × LoopDisk | (p, turn q.1 q.2) ∈ B} := measurable_turn2 hBp
    have h1 : (I01.seedLaw.prod unitLaw) {q | (p, turn q.1 q.2) ∈ B} = 0 := by
      rw [Measure.measure_prod_null hm]
      refine Filter.Eventually.of_forall fun t => ?_
      change unitLaw (turn t ⁻¹' (Prod.mk p ⁻¹' B)) = 0
      rw [← Measure.map_apply (P651.measurable_turn t) hBp, P651.turn_law]; exact h0 p
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hm] at h1
    exact ae_iff.1 ((Measure.measure_prod_null (measurable_swap hm)).1 h1)
  have h2 : ∀ C : Set (Vec × LoopDisk), MeasurableSet C → (∀ p, unitLaw (Prod.mk p ⁻¹' C) = 0) →
      ∀ᵐ z ∂Φ.law, ∀ n, (above Φ a ω0 (d + 1) z, T.disk (T.shift n (Φ.node z (a.take d)))) ∉ C := by
    intro C hC hC0
    rw [ae_all_iff]; intro n
    have mu : Measurable fun q : Vec × Ω => (Function.update q.1 d (T.path q.2), T.disk (T.shift n q.2)) :=
      ((measurable_update (X := CornerPath) d).comp (measurable_fst.prodMk (hT.2.2.1.comp measurable_snd))).prodMk
        (hT.2.1.comp ((hT.2.2.2.1 n).comp measurable_snd))
    have := ih _ (mu hC) fun p => by
      have m2 : Measurable fun q : CornerPath × LoopDisk => (Function.update p d q.1, q.2) :=
        ((measurable_update (X := CornerPath) d).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
      have h3 : ((uniformSplitLaw 1).prod unitLaw) ((fun q : CornerPath × LoopDisk => (Function.update p d q.1, q.2)) ⁻¹' C) = 0 := by
        rw [Measure.measure_prod_null (m2 hC)]
        refine Filter.Eventually.of_forall fun v => ?_
        change unitLaw (Prod.mk (Function.update p d v) ⁻¹' C) = 0
        exact hC0 _
      rw [← (path_shift_law hT n).measure_preimage (m2 hC).nullMeasurableSet] at h3
      exact h3
    filter_upwards [this] with z hz
    rw [above_succ]; exact hz
  let S : ℕ → Set (Past Ω) := fun n => {x | ((fun i => T.path (x.1 i) : Vec), T.disk (T.shift n (x.1 d))) ∉ Bad ∧
    ((fun i => T.path (x.1 i) : Vec), turn (x.2.2 (a.take (d + 1)) 0) (T.disk (T.shift n (x.1 d)))) ∈ B}
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    have hp : Measurable fun x : Past Ω => T.disk (T.shift n (x.1 d)) :=
      hT.2.1.comp ((hT.2.2.2.1 _).comp ((measurable_pi_apply d).comp measurable_fst))
    have hv : Measurable fun x : Past Ω => (fun i => T.path (x.1 i) : Vec) := (measurable_paths hT).comp measurable_fst
    exact ((hv.prodMk hp) hBad).compl.inter ((hv.prodMk (measurable_turn2.comp ((measurable_mark _ _).prodMk hp))) hB)
  have hS0 : ∀ n, NullFor (a.take (d + 1), 0) (S n) := fun n V y m => by
    by_cases hb : ((fun i => T.path (V i) : Vec), T.disk (T.shift n (V d))) ∈ Bad
    · have : {t | (V, y, put m (a.take (d + 1), 0) t) ∈ S n} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun h => h.1 hb
      rw [this, measure_empty]
    · refine measure_mono_null (fun t ht => ?_) (not_not.1 hb)
      have := ht.2
      change (_, turn (put m (a.take (d + 1), 0) t (a.take (d + 1)) 0) _) ∈ B at this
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
  filter_upwards [h2 B hB h0, h2 Bad hBad hBad0, h3, ray_ae h a d fun j hj => hac j (by omega)] with z h4 h4' h5 ⟨h6, h7, h8⟩ hzB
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
      change ((above Φ a ω0 (d + 1) z), T.disk (T.shift _ ((past Φ a ω0 (d + 1) z).1 d))) ∉ Bad ∧
        ((above Φ a ω0 (d + 1) z), turn (Φ.marks z (a.take (d + 1)) 0) (T.disk (T.shift _ ((past Φ a ω0 (d + 1) z).1 d)))) ∈ B
      rw [e]
      exact ⟨h4' _, hzB⟩
  · exact h4 _ hzB

theorem ask_joint {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {d : ℕ} (hd : d ≤ a.length)
    (hy : ∀ B : Set (Vec × LoopDisk), MeasurableSet B → (∀ p, unitLaw (Prod.mk p ⁻¹' B) = 0) →
      ∀ᵐ z ∂Φ.law, (above Φ a ω0 d z, T.disk (Φ.node z (a.take d))) ∉ B)
    {N : Set (Vec × (LoopDisk × ℝ))} (hN : MeasurableSet N) (h0 : ∀ p, (unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))) (Prod.mk p ⁻¹' N) = 0) :
    ∀ᵐ z ∂Φ.law, (above Φ a ω0 d z, ask T (Φ.node z (a.take d))) ∉ N := by
  have hT := h.1
  have hu := unit_prob hT
  have hac : ∀ j < d, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law := fun j _ => node_law h _
  let Bad : Set (Vec × LoopDisk) := {q | (volume.restrict (Ioo (0 : ℝ) 1)) {u | (q.1, (q.2, u)) ∈ N} ≠ 0}
  have hBad : MeasurableSet Bad := by
    have hm : Measurable fun q : (Vec × LoopDisk) × ℝ => (q.1.1, (q.1.2, q.2)) := by fun_prop
    exact (measurable_measure_prodMk_left (hm hN) (measurableSet_singleton 0)).compl
  have hBad0 : ∀ p, unitLaw (Prod.mk p ⁻¹' Bad) = 0 := fun p =>
    ae_iff.1 ((Measure.measure_prod_null (measurable_prodMk_left hN)).1 (h0 p))
  let vec : (ℕ → Ω) → Vec := fun V i => T.path (V i)
  have hvec : Measurable vec := measurable_paths hT
  let S : List Line → Set (Past Ω) := fun l => {x | (vec x.1, diskOf T a (ofList l) d x) ∉ Bad ∧ (frame T (ofList l) x.1 d).2 ≠ 0 ∧
    (askOf T a (ofList l) d x).2 ∈ Ioo (0 : ℝ) 1 ∧ (vec x.1, askOf T a (ofList l) d x) ∈ N}
  have hSm : ∀ l, MeasurableSet (S l) := fun l => by
    have m1 := measurable_askOf hT a (ofList l) d
    have hv : Measurable fun x : Past Ω => vec x.1 := hvec.comp measurable_fst
    exact ((hv.prodMk (measurable_diskOf hT a (ofList l) d)) hBad).compl.inter
      (((((measurable_frame hT (ofList l) d).comp measurable_fst).snd) (measurableSet_singleton 0)).compl.inter
        ((m1.snd measurableSet_Ioo).inter ((hv.prodMk m1) hN)))
  have hS0 : ∀ l, NullFor ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1) (S l) := fun l V y m => by
    set e : List ℕ × ℕ := ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1) with he
    have hy : ∀ t, diskOf T a (ofList l) d (V, y, put m e t) = diskOf T a (ofList l) d (V, y, m) :=
      diskOf_put T a (ofList l) d (fun _ h => absurd (congrArg Prod.snd h) (by simp [he])) V y m
    by_cases hb : (vec V, diskOf T a (ofList l) d (V, y, m)) ∈ Bad ∨ (frame T (ofList l) V d).2 = 0
    · have : {t | (V, y, put m e t) ∈ S l} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨g1, g2, -⟩
        rw [hy] at g1
        exact hb.elim g1 g2
      rw [this, measure_empty]
    · rw [not_or] at hb
      have h2 : (volume : Measure ℝ) ({u | (vec V, (diskOf T a (ofList l) d (V, y, m), u)) ∈ N} ∩ Ioo 0 1) = 0 := by
        have := not_not.1 hb.1
        dsimp only at this
        have hms : MeasurableSet {u | (vec V, (diskOf T a (ofList l) d (V, y, m), u)) ∈ N} :=
          measurable_prodMk_left (measurable_prodMk_left hN)
        rwa [Measure.restrict_apply hms] at this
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
  filter_upwards [hy Bad hBad hBad0, h3, ray_ae h a d hac] with z h4 h5 ⟨h6, h7, h8⟩ hzN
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
    change (above Φ a ω0 d z, diskOf _ _ _ _ _) ∉ Bad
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
  · change (above Φ a ω0 d z, _) ∈ N
    rw [← hq d le_rfl]; exact hzN

/-- **Jointly with the paths above, a node is absolutely continuous to a free sample.** -/
theorem joint {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) : ∀ d ≤ a.length, Joint Φ a ω0 d := by
  have hT := h.1
  have hf := h
  obtain ⟨-, htf, -, hp, h2, -, -, -, -, κ, hκ, hlaw⟩ := h
  have hmk : IsMarkovKernel κ := hκ.1
  intro d
  induction d with
  | zero =>
    intro _ S hS h0
    have e : ∀ z, above Φ a ω0 0 z = fun _ => T.path ω0 := fun z => by funext i; simp [above, past]
    have h1 := ae_of_ae_map (h2 (a.take 0)).aemeasurable ((node_law hf (a.take 0)).ae_le
      (measure_eq_zero_iff_ae_notMem.1 (h0 fun _ => T.path ω0)))
    filter_upwards [h1] with z hz
    rw [e]; exact hz
  | succ d ih =>
    intro hd S hS h0
    have ih := ih (by omega)
    let Bad : Set (Vec × (LoopDisk × ℝ)) := {q | κ q.2 (Prod.mk q.1 ⁻¹' S) ≠ 0}
    have hBad : MeasurableSet Bad := by
      have hm : Measurable fun q : (Vec × (LoopDisk × ℝ)) × Ω => (q.1.1, q.2) := by fun_prop
      have : Measurable fun q : Vec × (LoopDisk × ℝ) => (κ.comap Prod.snd measurable_snd) q (Prod.mk q ⁻¹' ((fun q : (Vec × (LoopDisk × ℝ)) × Ω => (q.1.1, q.2)) ⁻¹' S)) :=
        Kernel.measurable_kernel_prodMk_left (hm hS)
      exact (this (measurableSet_singleton 0)).compl
    have hBad0 : ∀ p, (unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))) (Prod.mk p ⁻¹' Bad) = 0 := fun p => by
      have h1 := redraw_ae hT hκ (P := fun ω => ω ∉ Prod.mk p ⁻¹' S) (measure_eq_zero_iff_ae_notMem.1 (h0 p))
      rw [htf] at h1
      refine ae_iff.1 (h1.mono fun q hq => ?_)
      exact measure_eq_zero_iff_ae_notMem.2 hq
    have h3 := ask_joint hf a ω0 hd (fun B hB hB0 => disk_joint hf a ω0 hd ih hB hB0) hBad hBad0
    refine draw_null (measurable_above hf a ω0 (d + 1)) (h2 _) ((measurable_ask hT).comp (h2 (a.take (d + 1)))) (fun A B hA hB => ?_) hS
      (h3.mono fun z hz => not_not.1 hz)
    exact ray_law hf a ω0 hlaw hd (((measurable_paths hT).comp measurable_fst) hA) hB

end CriticalFK.P908
#print axioms CriticalFK.P908.joint
