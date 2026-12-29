import CriticalFK.P908Joint
import CriticalFK.P908Read

/-! P1272: along a ray of a fan, an entry of the lists which was not read before depth `d` may be drawn again
without changing the law of the past (integral form of `P660.unread_null`). -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1272
open S48 S07 P660 P908

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The nodes of the ray, put at all addresses of the same length. -/
def lift (x : Past Ω) : Data Ω := (fun b => x.1 b.length, x.2)

theorem measurable_lift : Measurable (lift (Ω := Ω)) :=
  (Measurable.of_eval fun b => (measurable_pi_apply b.length).comp measurable_fst).prodMk measurable_snd

def rimX (T : TreeSpace Ω) (c0 : Coord) (a : List ℕ) (j : ℕ) (x : Past Ω) : Coord := rimAt T c0 (a.take j) (lift x)
def askX (T : TreeSpace Ω) (c0 : Coord) (a : List ℕ) (j : ℕ) (x : Past Ω) : LoopDisk × ℝ := askAt T c0 (a.take j) (lift x)

theorem short {a c : List ℕ} {j : ℕ} (h : c <+: a.take j) (hn : c ≠ a.take j) : c.length < j := by
  have h1 := h.length_le
  have h2 : c.length ≠ (a.take j).length := fun h' => hn (h.eq_of_length h')
  have h3 := List.length_take_le j a
  omega

theorem rimX_congr (T : TreeSpace Ω) (c0 : Coord) (a : List ℕ) {j : ℕ} {x y : Past Ω} (h : ∀ i < j, x.1 i = y.1 i) :
    rimX T c0 a j x = rimX T c0 a j y :=
  rimM_congr (a.take j) [] c0 fun c hc hn => by
    change T.path (x.1 ([] ++ c).length) = T.path (y.1 ([] ++ c).length)
    rw [List.nil_append, h _ (short hc hn)]

/-- The rim number `j` has the list `q.1`, and its first eligible entry is the entry `q.2`. -/
def Hit (T : TreeSpace Ω) (c0 : Coord) (a : List ℕ) (j : ℕ) (q : List ℕ × ℕ) (x : Past Ω) : Prop :=
  (rimX T c0 a j x).1 = q.1 ∧ Elig (rimX T c0 a j x) x.2.2 q.2 ∧ ∀ i < q.2, ¬ Elig (rimX T c0 a j x) x.2.2 i

def Run (T : TreeSpace Ω) (c0 : Coord) (a : List ℕ) (l : ℕ → List ℕ × ℕ) (d : ℕ) (x : Past Ω) : Prop :=
  ∀ j < d, Hit T c0 a j (l j) x

/-- Another value at the entry `e`. -/
def again (e : List ℕ × ℕ) (x : Past Ω) (t : ℝ) : Past Ω := (x.1, x.2.1, put x.2.2 e t)

theorem measurable_again (e : List ℕ × ℕ) : Measurable fun p : Past Ω × ℝ => again e p.1 p.2 :=
  measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk ((measurable_put e).comp (measurable_fst.snd.snd.prodMk measurable_snd)))

/-- The entry `e` comes after everything which `q` reads. -/
def Later (q e : List ℕ × ℕ) : Prop := q.1 = e.1 → q.2 + 1 < e.2

theorem rimX_again (c0 : Coord) (a : List ℕ) (j : ℕ) (e : List ℕ × ℕ) (x : Past Ω) (t : ℝ) :
    rimX T c0 a j (again e x t) = rimX T c0 a j x := rimX_congr T c0 a fun _ _ => rfl

theorem elig_put {c : Coord} {m : Marks} {q e : List ℕ × ℕ} (hq : c.1 = q.1) (hl : Later q e) {i : ℕ} (hi : i ≤ q.2) (t : ℝ) :
    put m e t c.1 (i + 1) = m c.1 (i + 1) := put_ne m t fun h => by
  have h1 : c.1 = e.1 := congrArg Prod.fst h
  have h2 : i + 1 = e.2 := congrArg Prod.snd h
  have := hl (hq.symm.trans h1)
  omega

theorem hit_again {c0 : Coord} {a : List ℕ} {j : ℕ} {q e : List ℕ × ℕ} (hl : Later q e) (x : Past Ω) (t : ℝ) :
    Hit T c0 a j q (again e x t) ↔ Hit T c0 a j q x := by
  unfold Hit Elig
  rw [rimX_again]
  refine and_congr_right fun hq => ?_
  change (put x.2.2 e t _ _ ∈ _ ∧ ∀ i < q.2, put x.2.2 e t _ _ ∉ _) ↔ _
  rw [elig_put hq hl le_rfl]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  rw [elig_put hq hl hi.le]

theorem idx_of {c : Coord} {m : Marks} {k : ℕ} (h : Elig c m k) (h' : ∀ i < k, ¬ Elig c m i) : idxM c m = k := by
  unfold idxM
  have he : ∃ j, Elig c m j := ⟨k, h⟩
  rw [dite_eq_left he]
  exact (Nat.find_eq_iff he).2 ⟨h, h'⟩

theorem ask_again {c0 : Coord} {a : List ℕ} {j : ℕ} {q e : List ℕ × ℕ} (h0 : e.2 ≠ 0) (hl : Later q e) {x : Past Ω}
    (h : Hit T c0 a j q x) (t : ℝ) : askX T c0 a j (again e x t) = askX T c0 a j x := by
  have h' := (hit_again hl x t).2 h
  have hr : rimAt T c0 (a.take j) (lift (again e x t)) = rimAt T c0 (a.take j) (lift x) := rimX_again c0 a j e x t
  have i1 : idxM (rimAt T c0 (a.take j) (lift x)) (lift x).2.2 = q.2 := idx_of h.2.1 h.2.2
  have i2 : idxM (rimAt T c0 (a.take j) (lift x)) (lift (again e x t)).2.2 = q.2 := by
    have := idx_of h'.2.1 h'.2.2
    rwa [rimX_again] at this
  unfold askX askAt
  refine Prod.ext ?_ ?_
  · unfold diskAt
    rw [hr]
    have : (lift (again e x t)).2.2 (a.take j) 0 = (lift x).2.2 (a.take j) 0 :=
      put_ne x.2.2 t fun h => h0 (congrArg Prod.snd h).symm
    rw [this]; rfl
  · dsimp only
    rw [hr, i1, i2]
    have : (lift (again e x t)).2.2 (rimAt T c0 (a.take j) (lift x)).1 (q.2 + 1) =
        (lift x).2.2 (rimAt T c0 (a.take j) (lift x)).1 (q.2 + 1) := elig_put (m := x.2.2) h.1 hl le_rfl t
    rw [this]

theorem measurable_rimX (hT : IsDiskTree T) (c0 : Coord) (a : List ℕ) (j : ℕ) : Measurable (rimX T c0 a j) :=
  (measurable_rimAt hT c0 _).comp measurable_lift

theorem measurable_askX (hT : IsDiskTree T) (c0 : Coord) (a : List ℕ) (j : ℕ) : Measurable (askX T c0 a j) :=
  (measurable_askAt hT c0 _).comp measurable_lift

theorem measurableSet_hit (hT : IsDiskTree T) (c0 : Coord) (a : List ℕ) (j : ℕ) (q : List ℕ × ℕ) :
    MeasurableSet {x | Hit T c0 a j q x} := by
  have hr := measurable_rimX hT c0 a j
  have he : ∀ i, MeasurableSet {x : Past Ω | Elig (rimX T c0 a j x) x.2.2 i} := fun i => by
    have h1 : Measurable fun x : Past Ω => x.2.2 (rimX T c0 a j x).1 (i + 1) :=
      measurable_entry.comp ((measurable_snd.snd.prodMk hr.fst).prodMk measurable_const)
    exact (measurableSet_lt hr.snd.fst h1).inter (measurableSet_lt h1 hr.snd.snd.fst)
  have : {x | Hit T c0 a j q x} = {x | (rimX T c0 a j x).1 = q.1} ∩ ({x | Elig (rimX T c0 a j x) x.2.2 q.2} ∩
      ⋂ i : ℕ, ⋂ _ : i < q.2, {x | Elig (rimX T c0 a j x) x.2.2 i}ᶜ) := by
    ext x; simp [Hit]
  rw [this]
  exact (hr.fst (measurableSet_singleton q.1)).inter ((he _).inter (.iInter fun i => .iInter fun _ => (he i).compl))

theorem measurableSet_run (hT : IsDiskTree T) (c0 : Coord) (a : List ℕ) (l : ℕ → List ℕ × ℕ) (d : ℕ) :
    MeasurableSet {x | Run T c0 a l d x} := by
  have : {x | Run T c0 a l d x} = ⋂ j : ℕ, ⋂ _ : j < d, {x | Hit T c0 a j (l j) x} := by ext x; simp [Run]
  rw [this]
  exact .iInter fun j => .iInter fun _ => measurableSet_hit hT c0 a j _

/-- One entry of the table drawn again, for integrals. -/
theorem marks_lint (e : List ℕ × ℕ) {G : Marks → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ m, G m ∂marksLaw = ∫⁻ m, ∫⁻ t, G (put m e t) ∂I01.seedLaw ∂marksLaw := by
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => I01.seedLaw
  have e1 : (marksLaw.prod ν).map (fun p => Function.update p.1 e.1 p.2) = marksLaw := resample_one ν e.1
  have e2 : (ν.prod I01.seedLaw).map (fun p => Function.update p.1 e.2 p.2) = ν := resample_one I01.seedLaw e.2
  have m1 : Measurable fun p : Marks × (ℕ → ℝ) => Function.update p.1 e.1 p.2 := measurable_update e.1
  have m2 : Measurable fun p : (ℕ → ℝ) × ℝ => Function.update p.1 e.2 p.2 := measurable_update e.2
  have key : ∀ H : Marks → ℝ≥0∞, Measurable H → ∫⁻ m, H m ∂marksLaw = ∫⁻ m, ∫⁻ f, H (Function.update m e.1 f) ∂ν ∂marksLaw := by
    intro H hH
    conv_lhs => rw [← e1]
    rw [lintegral_map hH m1]
    exact lintegral_prod _ (hH.comp m1).aemeasurable
  have hG' : Measurable fun m : Marks => ∫⁻ t, G (put m e t) ∂I01.seedLaw := (hG.comp (measurable_put e)).lintegral_prod_right'
  rw [key G hG, key _ hG']
  refine lintegral_congr fun m => ?_
  have hu : Measurable fun f : ℕ → ℝ => G (Function.update m e.1 f) := hG.comp (m1.comp measurable_prodMk_left)
  conv_lhs => rw [← e2]
  rw [lintegral_map hu m2]
  refine (lintegral_prod _ (hu.comp m2).aemeasurable).trans ?_
  refine lintegral_congr fun f => lintegral_congr fun t => ?_
  simp [put]

/-- A draw of a kernel, for integrals. -/
theorem draw_lint {X L : Type} [MeasurableSpace X] [MeasurableSpace L]
    {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel L Ω} [IsMarkovKernel κ] {x : Z → X} {node : Z → Ω} {q : Z → L}
    (hx : Measurable x) (hn : Measurable node) (hq : Measurable q)
    (law : ∀ A B, MeasurableSet A → MeasurableSet B → P (x ⁻¹' A ∩ node ⁻¹' B) = ∫⁻ z in x ⁻¹' A, κ (q z) B ∂P)
    {G : X × Ω → ℝ≥0∞} (hG : Measurable G) : ∫⁻ z, G (x z, node z) ∂P = ∫⁻ z, ∫⁻ ω, G (x z, ω) ∂κ (q z) ∂P := by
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
  rw [← lintegral_map hG (hx.prodMk hn), e, lintegral_map hG m1]
  exact Measure.lintegral_compProd (hG.comp m1)

/-- The coordinates of the start rim. -/
abbrev start (Φ : FanSpace T Z) : Coord := toCoord (startRim Φ.start)

theorem plain_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, (∀ a, Plain (Φ.path z a)) ∧ Aims Φ z ∧ Gives Φ z := by
  filter_upwards [P908.paths_ae h, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1] with z a b c using ⟨a, c, b⟩

theorem past_node (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) (z : Z) {c : List ℕ} (hc : c <+: a.take d) (hn : c ≠ a.take d) :
    (past Φ a ω0 d z).1 c.length = Φ.node z c := by
  have h1 : a.take c.length = c := (List.prefix_iff_eq_take.1 (hc.trans (List.take_prefix d a))).symm
  simp [past, short hc hn, h1]

theorem ask_past {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) (d : ℕ) :
    ∀ᵐ z ∂Φ.law, ask T (Φ.node z (a.take d)) = askX T (start Φ) a d (past Φ a ω0 d z) := by
  filter_upwards [plain_ae h] with z ⟨h1, h2, h3⟩
  exact (askAt_fan h1 h2 h3 (fun c hc hn => past_node Φ a ω0 d z hc hn) rfl).symm

/-- **An unread entry may be drawn again.** -/
theorem unread_lint {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) (l : ℕ → List ℕ × ℕ) {e : List ℕ × ℕ} (h0 : e.2 ≠ 0) :
    ∀ d ≤ a.length, (∀ j < d, Later (l j) e) → ∀ H : Past Ω → ℝ≥0∞, Measurable H →
      ∫⁻ z, (if Run T (start Φ) a l d (past Φ a ω0 d z) then H (past Φ a ω0 d z) else 0) ∂Φ.law =
      ∫⁻ z, (if Run T (start Φ) a l d (past Φ a ω0 d z) then ∫⁻ t, H (again e (past Φ a ω0 d z) t) ∂I01.seedLaw else 0) ∂Φ.law := by
  have hf := h
  obtain ⟨hT, -, -, hp, h2, h3, h4, -, -, κ, hκ, hlaw⟩ := h
  have hmk : IsMarkovKernel κ := hκ.1
  have hask := measurable_ask hT
  intro d
  induction d with
  | zero =>
    intro _ _ H hH
    have hr : ∀ x : Past Ω, Run T (start Φ) a l 0 x := fun x j hj => absurd hj (Nat.not_lt_zero j)
    simp only [hr, ite_true]
    have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (hT.2.1.comp (h2 [])).prodMk h3
    have hpast : ∀ z, past Φ a ω0 0 z = ((fun _ => ω0 : ℕ → Ω), T.disk (Φ.node z []), Φ.marks z) := fun z => by simp [past]
    have key : ∀ G : Past Ω → ℝ≥0∞, Measurable G →
        ∫⁻ z, G (past Φ a ω0 0 z) ∂Φ.law = ∫⁻ y, ∫⁻ m, G ((fun _ => ω0 : ℕ → Ω), y, m) ∂marksLaw ∂unitLaw := by
      intro G hG
      have hG' : Measurable fun q : LoopDisk × Marks => G ((fun _ => ω0 : ℕ → Ω), q) := hG.comp (measurable_const.prodMk measurable_id)
      simp_rw [hpast]
      rw [← lintegral_map hG' hm, h4]
      exact lintegral_prod _ hG'.aemeasurable
    have hH' : Measurable fun x : Past Ω => ∫⁻ t, H (again e x t) ∂I01.seedLaw := (hH.comp (measurable_again e)).lintegral_prod_right'
    rw [key H hH, key _ hH']
    refine lintegral_congr fun y => ?_
    exact marks_lint e (hH.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  | succ d ih =>
    intro hd hl H hH
    have ih := ih (by omega) fun j hj => hl j (by omega)
    have hx := measurable_past hf a ω0 d
    have hQ := measurable_askX hT (start Φ) a d
    let up : Past Ω × Ω → Past Ω := fun p => (Function.update p.1.1 d p.2, p.1.2)
    have hup : Measurable up :=
      ((P660.measurable_update (X := Ω) d).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
    have hupe : ∀ z, past Φ a ω0 (d + 1) z = up (past Φ a ω0 d z, Φ.node z (a.take d)) := fun z => by
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hi : i = d
      · subst hi; simp [up, past]
      · have : i ≤ d ↔ i < d := by omega
        simp [up, past, Function.update_of_ne hi, this]
    have hhit : ∀ (x : Past Ω) (ω : Ω) (j : ℕ) (q : List ℕ × ℕ), j ≤ d →
        (Hit T (start Φ) a j q (up (x, ω)) ↔ Hit T (start Φ) a j q x) := fun x ω j q hj => by
      have : rimX T (start Φ) a j (up (x, ω)) = rimX T (start Φ) a j x :=
        rimX_congr T _ a fun i hi => Function.update_of_ne (by omega) _ _
      unfold Hit; rw [this]
    have hrun : ∀ (x : Past Ω) (ω : Ω), Run T (start Φ) a l (d + 1) (up (x, ω)) ↔
        Run T (start Φ) a l d x ∧ Hit T (start Φ) a d (l d) x := fun x ω => by
      constructor
      · intro hr
        exact ⟨fun j hj => (hhit x ω j _ hj.le).1 (hr j (by omega)), (hhit x ω d _ le_rfl).1 (hr d (by omega))⟩
      · rintro ⟨h5, h6⟩ j hj
        rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
        · exact (hhit x ω j _ hj.le).2 (h5 j hj)
        · exact (hhit x ω j _ le_rfl).2 h6
    -- the integral over the node of depth `d`
    let K : (Past Ω → ℝ≥0∞) → Past Ω → ℝ≥0∞ := fun G x =>
      if Hit T (start Φ) a d (l d) x then ∫⁻ ω, G (up (x, ω)) ∂κ (askX T (start Φ) a d x) else 0
    have hK : ∀ G, Measurable G → Measurable (K G) := fun G hG => by
      refine Measurable.ite (measurableSet_hit hT _ a d _) ?_ measurable_const
      exact Measurable.lintegral_kernel_prod_right' (κ := κ.comap _ hQ) (hG.comp hup)
    have step : ∀ G, Measurable G →
        ∫⁻ z, (if Run T (start Φ) a l (d + 1) (past Φ a ω0 (d + 1) z) then G (past Φ a ω0 (d + 1) z) else 0) ∂Φ.law =
        ∫⁻ z, (if Run T (start Φ) a l d (past Φ a ω0 d z) then K G (past Φ a ω0 d z) else 0) ∂Φ.law := by
      intro G hG
      have hG1 : Measurable fun p : Past Ω × Ω => if Run T (start Φ) a l (d + 1) (up p) then G (up p) else 0 :=
        Measurable.ite (hup (measurableSet_run hT _ a l (d + 1))) (hG.comp hup) measurable_const
      simp_rw [hupe]
      rw [draw_lint hx (h2 (a.take d)) (hask.comp (h2 (a.take d)))
        (fun A B hA hB => ray_law hf a ω0 hlaw (by omega) hA hB) hG1]
      refine lintegral_congr_ae ?_
      filter_upwards [ask_past hf a ω0 d] with z hz
      simp only [Function.comp_def, hz, hrun]
      by_cases h5 : Run T (start Φ) a l d (past Φ a ω0 d z)
      · by_cases h6 : Hit T (start Φ) a d (l d) (past Φ a ω0 d z)
        · simp [K, h5, h6]
        · simp [K, h5, h6]
      · simp [h5]
    have hH' : Measurable fun x : Past Ω => ∫⁻ t, H (again e x t) ∂I01.seedLaw := (hH.comp (measurable_again e)).lintegral_prod_right'
    rw [step H hH, step _ hH', ih _ (hK H hH)]
    refine lintegral_congr fun z => ?_
    congr 1
    set x := past Φ a ω0 d z
    have hld := hl d (Nat.lt_succ_self d)
    by_cases h6 : Hit T (start Φ) a d (l d) x
    · have h7 : ∀ t, K H (again e x t) = ∫⁻ ω, H (again e (up (x, ω)) t) ∂κ (askX T (start Φ) a d x) := fun t => by
        simp only [K]
        rw [ite_eq_left ((hit_again hld x t).2 h6), ask_again h0 hld h6]
        rfl
      simp_rw [h7]
      simp only [K]
      rw [ite_eq_left h6]
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact hH.comp ((measurable_again e).comp ((hup.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst))
    · have h7 : ∀ t, K H (again e x t) = 0 := fun t => ite_eq_right fun h => h6 ((hit_again hld x t).1 h)
      simp only [h7, lintegral_zero]
      simp [K, h6]

end CriticalFK.P1272
#print axioms CriticalFK.P1272.unread_lint
