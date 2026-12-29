import CriticalFK.P1311Jump
import CriticalFK.P660Law
import CriticalFK.P661Times

/-! P1311: the length and the node at an address of a fan. The node is typical for the tree also when the
length is known, so the size of a jump times the length has no atom. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S48 S07 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Product of the sizes of the jumps with the numbers `ns` along a ray of samples. -/
def len (T : TreeSpace Ω) (ns : ℕ → ℕ) (V : ℕ → Ω) : ℕ → ℝ
  | 0 => 1
  | d + 1 => len T ns V d * jumpSize (T.path (V d)) (ns d)

theorem len_congr (ns : ℕ → ℕ) {V W : ℕ → Ω} : ∀ d, (∀ i < d, V i = W i) → len T ns V d = len T ns W d
  | 0, _ => rfl
  | d + 1, h => by
    unfold len
    rw [len_congr ns d fun i hi => h i (hi.trans (Nat.lt_succ_self d)), h d (Nat.lt_succ_self d)]

theorem len_measurable (hT : IsDiskTree T) (ns : ℕ → ℕ) : ∀ d, Measurable fun V : ℕ → Ω => len T ns V d
  | 0 => measurable_const
  | d + 1 => (len_measurable hT ns d).mul ((P156.measurable_jumpSize _).comp (hT.2.2.1.comp (measurable_pi_apply d)))

/-- The ray of nodes. -/
def ray (Φ : FanSpace T Z) (a : List ℕ) (z : Z) : ℕ → Ω := fun i => Φ.node z (a.take i)

theorem ray_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : Measurable (ray Φ a) :=
  Measurable.of_eval fun _ => h.2.2.2.2.1 _

/-- A set of pairs with null sections. -/
def Thin {X : Type} [MeasurableSpace X] (μ : Measure X) (N : Set (ℝ × X)) : Prop :=
  MeasurableSet N ∧ ∀ s, μ (Prod.mk s ⁻¹' N) = 0

/-- The random variable `f` is typical for `μ`, also when the length is known. -/
def Typical {X : Type} [MeasurableSpace X] (Φ : FanSpace T Z) (a : List ℕ) (ns : ℕ → ℕ) (d : ℕ) (μ : Measure X) (f : Z → X) :
    Prop := ∀ N, Thin μ N → ∀ᵐ z ∂Φ.law, (len T ns (ray Φ a z) d, f z) ∉ N

/-- One draw, for sets which depend on the past. -/
theorem draw_free {X L : Type} [MeasurableSpace X] [MeasurableSpace L] {P : Measure Z} [IsProbabilityMeasure P]
    {κ : Kernel L Ω} [IsMarkovKernel κ] {x : Z → X} {node : Z → Ω} {q : Z → L}
    (hx : Measurable x) (hn : Measurable node) (hq : Measurable q)
    (law : ∀ A B, MeasurableSet A → MeasurableSet B → P (x ⁻¹' A ∩ node ⁻¹' B) = ∫⁻ z in x ⁻¹' A, κ (q z) B ∂P)
    {S : Set (X × Ω)} (hS : MeasurableSet S) (h : ∀ᵐ z ∂P, κ (q z) {ω | (x z, ω) ∈ S} = 0) :
    ∀ᵐ z ∂P, (x z, node z) ∉ S := by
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
  have key : ∀ᵐ r ∂P.map (fun z => (x z, node z)), r ∉ S := by
    rw [e, ae_map_iff m1.aemeasurable hS.compl]
    refine (Measure.ae_compProd_iff (m1 hS.compl)).2 ?_
    filter_upwards [h] with z hz
    exact measure_eq_zero_iff_ae_notMem.1 hz
  exact ae_of_ae_map (hx.prodMk hn).aemeasurable key

/-- From disk and target to the whole sample. -/
theorem node_typical {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ns : ℕ → ℕ) {d : ℕ} (hd : d ≤ a.length)
    (hA : Typical Φ a ns d (unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))) fun z => ask T (Φ.node z (a.take d))) :
    Typical Φ a ns d T.law fun z => Φ.node z (a.take d) := by
  intro N ⟨hN, h0⟩
  have hf := h
  obtain ⟨hT, hF, -, hp, h2, -, -, -, -, κ, hκ, hlaw⟩ := h
  have hk : IsMarkovKernel κ := hκ.1
  have := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have hask := measurable_ask hT
  let S : Set (Past Ω × Ω) := {p | (len T ns p.1.1 d, p.2) ∈ N}
  have hS : MeasurableSet S := (((len_measurable hT ns d).comp measurable_fst.fst).prodMk measurable_snd) hN
  have e : ∀ z, len T ns (past Φ a ω0 d z).1 d = len T ns (ray Φ a z) d := fun z =>
    len_congr ns d fun i hi => by simp [past, ray, hi]
  let G : Set (ℝ × (LoopDisk × ℝ)) := {r | κ r.2 (Prod.mk r.1 ⁻¹' N) ≠ 0}
  have hG : MeasurableSet G := by
    have hN' : MeasurableSet {r : (ℝ × (LoopDisk × ℝ)) × Ω | (r.1.1, r.2) ∈ N} :=
      (measurable_fst.fst.prodMk measurable_snd) hN
    have : Measurable fun r : ℝ × (LoopDisk × ℝ) => (κ.comap Prod.snd measurable_snd) r
        (Prod.mk r ⁻¹' {r : (ℝ × (LoopDisk × ℝ)) × Ω | (r.1.1, r.2) ∈ N}) := Kernel.measurable_kernel_prodMk_left hN'
    exact (this (measurableSet_singleton 0)).compl
  have hG0 : ∀ s, (unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))) (Prod.mk s ⁻¹' G) = 0 := fun s => by
    have h1 := redraw_ae hT hκ (P := fun ω => ω ∉ Prod.mk s ⁻¹' N) (measure_eq_zero_iff_ae_notMem.1 (h0 s))
    rw [hF] at h1
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h1] with q hq hm
    exact hm (measure_eq_zero_iff_ae_notMem.2 hq)
  have key := draw_free (measurable_past hf a ω0 d) (h2 (a.take d)) (hask.comp (h2 (a.take d)))
    (fun A B hA hB => ray_law hf a ω0 hlaw hd hA hB) hS ?_
  · filter_upwards [key] with z hz hm
    refine hz ?_
    change (len T ns (past Φ a ω0 d z).1 d, _) ∈ N
    rw [e]; exact hm
  · filter_upwards [hA G ⟨hG, hG0⟩] with z hz
    have h3 : κ (ask T (Φ.node z (a.take d))) (Prod.mk (len T ns (ray Φ a z) d) ⁻¹' N) = 0 := not_not.1 hz
    have h4 : {ω | (past Φ a ω0 d z, ω) ∈ S} = Prod.mk (len T ns (ray Φ a z) d) ⁻¹' N := by
      ext ω; change (len T ns (past Φ a ω0 d z).1 d, ω) ∈ N ↔ _; rw [e]; rfl
    rw [h4]; exact h3

/-- Path and piece of a sample are independent. -/
theorem pieces_free (hT : IsDiskTree T) (n : ℕ) :
    T.law.map (fun ω => (T.path ω, T.disk (T.shift n ω))) = (uniformSplitLaw 1).prod unitLaw := by
  have := hT.1
  have h1 := congrArg (Measure.map (fun p : CornerPath × (ℕ → Ω) => (p.1, T.disk (p.2 n)))) hT.2.2.2.2.2.2.1
  have m1 : Measurable fun ω => (T.path ω, fun n => T.shift n ω) :=
    hT.2.2.1.prodMk (Measurable.of_eval hT.2.2.2.1)
  have m2 : Measurable fun f : ℕ → Ω => T.disk (f n) := hT.2.1.comp (measurable_pi_apply n)
  have m3 : Measurable fun p : CornerPath × (ℕ → Ω) => (p.1, T.disk (p.2 n)) :=
    measurable_fst.prodMk (m2.comp measurable_snd)
  rw [Measure.map_map m3 m1] at h1
  have hs : IsProbabilityMeasure (uniformSplitLaw 1) := by
    rw [← (P488.path_law hT).map_eq]; exact (Measure.isProbabilityMeasure_map_iff hT.2.2.1.aemeasurable).2 inferInstance
  have h2 := Measure.map_prod_map (uniformSplitLaw 1) (Measure.infinitePi fun _ : ℕ => T.law) measurable_id m2
  have h3 : (Measure.infinitePi fun _ : ℕ => T.law).map (fun f => T.disk (f n)) = unitLaw := by
    have h4 := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => T.law) hT.2.1 (measurable_pi_apply n)
    rw [Measure.infinitePi_map_eval, hT.2.2.2.2.2.1] at h4
    exact h4.symm
  rw [Measure.map_id, h3] at h2
  exact h1.trans h2.symm

/-- The disk of the next node. -/
theorem disk_typical {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ns : ℕ → ℕ) {d : ℕ} (hd : d + 1 ≤ a.length)
    (hd' : Typical Φ a ns d T.law fun z => Φ.node z (a.take d)) :
    Typical Φ a ns (d + 1) unitLaw fun z => T.disk (Φ.node z (a.take (d + 1))) := by
  intro B ⟨hB, h0⟩
  have hT := h.1
  have hu := unit_prob hT
  have hp := h.2.2.2.1
  have hn := h.2.2.2.2.1
  have := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have hac : ∀ j, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law := fun j => node_law h _
  have tm : Measurable fun q : (ℝ × LoopDisk) × ℝ => (q.1.1, turn q.2 q.1.2) :=
    measurable_fst.fst.prodMk (measurable_turn2.comp (measurable_snd.prodMk measurable_fst.snd))
  let Bad : Set (ℝ × LoopDisk) := {y | I01.seedLaw {t | (y.1, turn t y.2) ∈ B} ≠ 0}
  have hBad : MeasurableSet Bad := (measurable_measure_prodMk_left (tm hB) (measurableSet_singleton 0)).compl
  have hBad0 : ∀ s, unitLaw (Prod.mk s ⁻¹' Bad) = 0 := fun s => by
    have hm : MeasurableSet {q : ℝ × LoopDisk | (s, turn q.1 q.2) ∈ B} := (measurable_const.prodMk measurable_turn2) hB
    have h1 : (I01.seedLaw.prod unitLaw) {q | (s, turn q.1 q.2) ∈ B} = 0 := by
      rw [Measure.measure_prod_null hm]
      refine Filter.Eventually.of_forall fun t => ?_
      change unitLaw (turn t ⁻¹' (Prod.mk s ⁻¹' B)) = 0
      rw [← Measure.map_apply (P651.measurable_turn t) (measurable_prodMk_left hB), P651.turn_law]; exact h0 s
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hm] at h1
    exact ae_iff.1 ((Measure.measure_prod_null (measurable_swap hm)).1 h1)
  -- one step of the length together with a piece
  have step : ∀ C, Thin unitLaw C → ∀ n, Thin T.law {p : ℝ × Ω | (p.1 * jumpSize (T.path p.2) (ns d), T.disk (T.shift n p.2)) ∈ C} := by
    intro C ⟨hC, hC0⟩ n
    have m1 : Measurable fun p : ℝ × (CornerPath × LoopDisk) => (p.1 * jumpSize p.2.1 (ns d), p.2.2) :=
      (measurable_fst.mul ((P156.measurable_jumpSize _).comp measurable_snd.fst)).prodMk measurable_snd.snd
    have m2 : Measurable fun ω => (T.path ω, T.disk (T.shift n ω)) := hT.2.2.1.prodMk (hT.2.1.comp (hT.2.2.2.1 n))
    refine ⟨(m1.comp (measurable_fst.prodMk (m2.comp measurable_snd))) hC, fun s => ?_⟩
    have h1 : MeasurableSet {q : CornerPath × LoopDisk | (s * jumpSize q.1 (ns d), q.2) ∈ C} :=
      (m1.comp measurable_prodMk_left) hC
    have h2 : T.law ((fun ω => (T.path ω, T.disk (T.shift n ω))) ⁻¹' {q | (s * jumpSize q.1 (ns d), q.2) ∈ C}) = 0 := by
      rw [← Measure.map_apply m2 h1, pieces_free hT n, Measure.measure_prod_null h1]
      exact Filter.Eventually.of_forall fun v => hC0 (s * jumpSize v (ns d))
    exact h2
  have h2 : ∀ᵐ z ∂Φ.law, ∀ n, (len T ns (ray Φ a z) (d + 1), T.disk (T.shift n (Φ.node z (a.take d)))) ∉ B ∧
      (len T ns (ray Φ a z) (d + 1), T.disk (T.shift n (Φ.node z (a.take d)))) ∉ Bad := by
    rw [ae_all_iff]; intro n
    filter_upwards [hd' _ (step B ⟨hB, h0⟩ n), hd' _ (step Bad ⟨hBad, hBad0⟩ n)] with z h3 h4 using ⟨h3, h4⟩
  let S : ℕ → Set (Past Ω) := fun n => {x | (len T ns x.1 (d + 1), T.disk (T.shift n (x.1 d))) ∉ Bad ∧
    (len T ns x.1 (d + 1), turn (x.2.2 (a.take (d + 1)) 0) (T.disk (T.shift n (x.1 d)))) ∈ B}
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    have m1 : Measurable fun x : Past Ω => T.disk (T.shift n (x.1 d)) :=
      hT.2.1.comp ((hT.2.2.2.1 _).comp ((measurable_pi_apply d).comp measurable_fst))
    have m2 : Measurable fun x : Past Ω => len T ns x.1 (d + 1) := (len_measurable hT ns (d + 1)).comp measurable_fst
    exact ((m2.prodMk m1) hBad).compl.inter ((m2.prodMk (measurable_turn2.comp ((measurable_mark _ _).prodMk m1))) hB)
  have hS0 : ∀ n, NullFor (a.take (d + 1), 0) (S n) := fun n V y m => by
    by_cases hb : (len T ns V (d + 1), T.disk (T.shift n (V d))) ∈ Bad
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
    refine unread_null h a ω0 (ofList l) (d + 1) hd (fun j _ => hac j) (fun j hj hr => ?_) _ (hSm n) (hS0 n)
    rcases hr with hr | ⟨-, hr⟩
    · exact absurd (congrArg Prod.snd hr) (by simp)
    · have := congrArg List.length (congrArg Prod.fst hr)
      simp only [List.length_take] at this
      omega
  filter_upwards [h2, h3, ray_ae h a d fun j _ => hac j] with z h4 h5 ⟨h6, h7, h8⟩ hzB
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
      have e' : len T ns (past Φ a ω0 (d + 1) z).1 (d + 1) = len T ns (ray Φ a z) (d + 1) :=
        len_congr ns (d + 1) fun i hi => by simp only [past, ray, ite_eq_left hi]
      change (len T ns (past Φ a ω0 (d + 1) z).1 (d + 1), T.disk (T.shift _ ((past Φ a ω0 (d + 1) z).1 d))) ∉ Bad ∧
        (len T ns (past Φ a ω0 (d + 1) z).1 (d + 1),
          turn (Φ.marks z (a.take (d + 1)) 0) (T.disk (T.shift _ ((past Φ a ω0 (d + 1) z).1 d)))) ∈ B
      rw [e, e']
      exact ⟨(h4 _).2, hzB⟩
  · exact (h4 _).1 hzB

/-- Disk and target of the next node. -/
theorem ask_typical {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ns : ℕ → ℕ) {d : ℕ} (hd : d ≤ a.length)
    (hD : Typical Φ a ns d unitLaw fun z => T.disk (Φ.node z (a.take d))) :
    Typical Φ a ns d (unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))) fun z => ask T (Φ.node z (a.take d)) := by
  intro N ⟨hN, h0⟩
  have hT := h.1
  have hu := unit_prob hT
  have hn := h.2.2.2.2.1
  have := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have hac : ∀ j, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law := fun j => node_law h _
  have as : Measurable fun q : (ℝ × LoopDisk) × ℝ => (q.1.1, (q.1.2, q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  let Bad : Set (ℝ × LoopDisk) := {y | (volume.restrict (Ioo (0 : ℝ) 1)) {t | (y.1, (y.2, t)) ∈ N} ≠ 0}
  have hBad : MeasurableSet Bad := (measurable_measure_prodMk_left (as hN) (measurableSet_singleton 0)).compl
  have hBad0 : ∀ s, unitLaw (Prod.mk s ⁻¹' Bad) = 0 := fun s =>
    ae_iff.1 ((Measure.measure_prod_null (measurable_prodMk_left hN)).1 (h0 s))
  have h1 := hD Bad ⟨hBad, hBad0⟩
  let S : List Line → Set (Past Ω) := fun l => {x | (len T ns x.1 d, diskOf T a (ofList l) d x) ∉ Bad ∧ (frame T (ofList l) x.1 d).2 ≠ 0 ∧
    (askOf T a (ofList l) d x).2 ∈ Ioo (0 : ℝ) 1 ∧ (len T ns x.1 d, askOf T a (ofList l) d x) ∈ N}
  have mL : Measurable fun x : Past Ω => len T ns x.1 d := (len_measurable hT ns d).comp measurable_fst
  have hSm : ∀ l, MeasurableSet (S l) := fun l => by
    have m1 := measurable_askOf hT a (ofList l) d
    exact ((mL.prodMk (measurable_diskOf hT a (ofList l) d)) hBad).compl.inter
      (((((measurable_frame hT (ofList l) d).comp measurable_fst).snd) (measurableSet_singleton 0)).compl.inter
        ((m1.snd measurableSet_Ioo).inter ((mL.prodMk m1) hN)))
  have hS0 : ∀ l, NullFor ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1) (S l) := fun l V y m => by
    set e : List ℕ × ℕ := ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1) with he
    have hy : ∀ t, diskOf T a (ofList l) d (V, y, put m e t) = diskOf T a (ofList l) d (V, y, m) :=
      diskOf_put T a (ofList l) d (fun _ h => absurd (congrArg Prod.snd h) (by simp [he])) V y m
    by_cases hb : (len T ns V d, diskOf T a (ofList l) d (V, y, m)) ∈ Bad ∨ (frame T (ofList l) V d).2 = 0
    · have : {t | (V, y, put m e t) ∈ S l} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨g1, g2, -⟩
        rw [hy] at g1
        exact hb.elim g1 g2
      rw [this, measure_empty]
    · rw [not_or] at hb
      have mt : Measurable fun t : ℝ => (len T ns V d, (diskOf T a (ofList l) d (V, y, m), t)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      have h2 : (volume : Measure ℝ) ({t | (len T ns V d, (diskOf T a (ofList l) d (V, y, m), t)) ∈ N} ∩ Ioo 0 1) = 0 := by
        have h5 := Measure.restrict_apply (μ := volume) (s := Ioo (0 : ℝ) 1) (mt hN)
        exact h5.symm.trans (not_not.1 hb.1)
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
    · filter_upwards [unread_null h a ω0 (ofList l) d hd (fun j _ => hac j) hr _ (hSm l) (hS0 l)] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hr
  filter_upwards [h1, h3, ray_ae h a d fun j _ => hac j] with z h4 h5 ⟨h6, h7, h8⟩ hzN
  obtain ⟨l, hl⟩ := exists_list (scriptOf Φ a z) d
  have hst := state h.2.2.1 hd h6 h7 d le_rfl
  have ham := aim h7 a d
  have eL : len T ns (past Φ a ω0 d z).1 d = len T ns (ray Φ a z) d :=
    len_congr ns d fun i hi => by simp only [past, ray, ite_eq_left hi]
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
    change (_, diskOf _ _ _ _ _) ∉ Bad
    change T.disk _ = diskOf _ _ _ _ _ at this
    rw [← this, eL]; exact h4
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
  · rw [← hq d le_rfl, eL]; exact hzN

/-- **Every node is typical, also when its length is known.** -/
theorem all_typical {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ns : ℕ → ℕ) :
    ∀ d ≤ a.length, Typical Φ a ns d T.law fun z => Φ.node z (a.take d) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine node_typical h a ns (Nat.zero_le _) (ask_typical h a ns (Nat.zero_le _) fun B hB => ?_)
    have := h.1.1
    obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
    exact ae_of_ae_map (h.1.2.1.comp (h.2.2.2.2.1 _)).aemeasurable
      ((disk_law h a ω0 (Nat.zero_le _) fun j hj => absurd hj (by omega)).ae_le (measure_eq_zero_iff_ae_notMem.1 (hB.2 1)))
  | succ d ih =>
    intro hd
    exact node_typical h a ns hd (ask_typical h a ns hd (disk_typical h a ns hd (ih (by omega))))

theorem size_len (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : ∀ d ≤ a.length,
    Φ.size z (a.take d) = len T (fun j => bySize (Φ.path z (a.take j)) (a.getD j 0)) (ray Φ a z) d := by
  have snoc : ∀ (a b : List ℕ) (i : ℕ), Φ.sizeFrom z b (a ++ [i]) =
      Φ.sizeFrom z b a * jumpSize (Φ.path z (b ++ a)) (bySize (Φ.path z (b ++ a)) i) := by
    intro a
    induction a with
    | nil => intro b i; simp [FanSpace.sizeFrom]
    | cons k a ih => intro b i; simp only [List.cons_append, FanSpace.sizeFrom, ih, List.append_assoc, List.nil_append, mul_assoc]
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    rw [take_step (show d < a.length by omega)]
    unfold FanSpace.size at ih ⊢
    rw [snoc, ih (by omega)]
    rfl

/-- **No jump has a fixed size, in the unit of the root.** -/
theorem size_avoids {Φ : FanSpace T Z} (h : IsFan Φ) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ z ∂Φ.law, ∀ a n, Φ.size z a * jumpSize (Φ.path z a) n ≠ c := by
  have hT := h.1
  have := hT.1
  have key : ∀ᵐ z ∂Φ.law, ∀ (a : List ℕ) (n : ℕ) (l : List ℕ),
      len T (fun j => l.getD j 0) (ray Φ a z) a.length * jumpSize (T.path (Φ.node z (a.take a.length))) n ≠ c := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun n => ae_all_iff.2 fun l => ?_
    refine all_typical h a (fun j => l.getD j 0) a.length le_rfl {p | p.1 * jumpSize (T.path p.2) n = c} ⟨?_, fun s => ?_⟩
    · exact (measurable_fst.mul ((P156.measurable_jumpSize n).comp (hT.2.2.1.comp measurable_snd))) (measurableSet_singleton c)
    · rcases le_or_gt s 0 with hs | hs
      · have : Prod.mk s ⁻¹' {p : ℝ × Ω | p.1 * jumpSize (T.path p.2) n = c} = ∅ := by
          ext ω
          simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h1
          have h2 : 0 ≤ jumpSize (T.path ω) n := by
            unfold jumpSize; split
            · exact le_rfl
            · exact abs_nonneg _
          nlinarith [mul_nonneg (neg_nonneg.2 hs) h2]
        rw [this, measure_empty]
      · have h1 := split_misses (div_pos hc hs) n
        have hm : MeasurableSet {v : CornerPath | jumpSize v n = c / s} := P156.measurable_jumpSize n (measurableSet_singleton _)
        rw [← (P488.path_law hT).map_eq, Measure.map_apply hT.2.2.1 hm] at h1
        refine measure_mono_null (fun ω hω => ?_) h1
        exact (eq_div_iff hs.ne').2 ((mul_comm _ _).trans hω)
  filter_upwards [key] with z hz a n
  have h1 := size_len Φ z a a.length le_rfl
  rw [List.take_length] at h1
  set ns : ℕ → ℕ := fun j => bySize (Φ.path z (a.take j)) (a.getD j 0)
  have h2 := hz a n ((List.range a.length).map ns)
  rw [List.take_length] at h2
  have h3 : ∀ d ≤ a.length, len T (fun j => ((List.range a.length).map ns).getD j 0) (ray Φ a z) d = len T ns (ray Φ a z) d := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have h4 : d < a.length := by omega
      simp only [len]
      rw [ih (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_range h4]
  rw [h3 _ le_rfl, ← h1] at h2
  exact h2

end CriticalFK.P1311
