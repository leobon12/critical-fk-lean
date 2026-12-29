import CriticalFK.P1733Free

/-! P1733: the past of a level of a finite set of addresses closed under prefixes; an entry which was not read there avoids null sets. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1733
open S48 S07 P660 P1678

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Nodes at all addresses, root disk, all numbers. -/
abbrev All (Ω : Type) := (List ℕ → Ω) × LoopDisk × Marks

/-- Closed under prefixes. -/
def Closed (F : Finset (List ℕ)) : Prop := ∀ b ∈ F, ∀ i, b.take i ∈ F

/-- The addresses of depth `d`. -/
def lev (F : Finset (List ℕ)) (d : ℕ) : Finset (List ℕ) := F.filter fun b => b.length = d

theorem mem_lev {F : Finset (List ℕ)} {d : ℕ} {b : List ℕ} : b ∈ lev F d ↔ b ∈ F ∧ b.length = d := Finset.mem_filter

/-- The past of depth `d`. -/
def allP (Φ : FanSpace T Z) (F : Finset (List ℕ)) (ω0 : Ω) (d : ℕ) (z : Z) : All Ω :=
  (fun b => if b ∈ F ∧ b.length < d then Φ.node z b else ω0, T.disk (Φ.node z []), Φ.marks z)

/-- What the ray to `b` sees. -/
def ray (b : List ℕ) (x : All Ω) : Past Ω := (fun i => x.1 (b.take i), x.2)

/-- Disk and target at `b`, by the scripts. -/
def que (T : TreeSpace Ω) (s : List ℕ → ℕ → Line) (b : List ℕ) (x : All Ω) : LoopDisk × ℝ := askOf T b (s b) b.length (ray b x)

/-- The scripts are right at the depths `< d`. -/
def Fol (Φ : FanSpace T Z) (F : Finset (List ℕ)) (ω0 : Ω) (s : List ℕ → ℕ → Line) (d : ℕ) (z : Z) : Prop :=
  ∀ b ∈ F, b.length < d → ask T (Φ.node z b) = que T s b (allP Φ F ω0 d z)

theorem que_congr (s : List ℕ → ℕ → Line) (b : List ℕ) {x x' : All Ω} (h : ∀ i < b.length, x.1 (b.take i) = x'.1 (b.take i)) (h2 : x.2 = x'.2) :
    que T s b x = que T s b x' := by
  unfold que ray
  rw [h2]
  exact askOf_congr T b (s b) b.length h _ _

theorem allP_eq (Φ : FanSpace T Z) {F : Finset (List ℕ)} (ω0 : Ω) {d : ℕ} (z : Z) {b : List ℕ} (hb : b ∈ F) (h : b.length < d) :
    (allP Φ F ω0 d z).1 b = Φ.node z b := ite_eq_left ⟨hb, h⟩

theorem len_take {b : List ℕ} {i : ℕ} (h : i < b.length) : (b.take i).length = i := by rw [List.length_take]; omega

theorem que_past (Φ : FanSpace T Z) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) (s : List ℕ → ℕ → Line) {b : List ℕ} (hb : b ∈ F) {d d' : ℕ}
    (h : b.length ≤ d) (h' : b.length ≤ d') (z : Z) : que T s b (allP Φ F ω0 d z) = que T s b (allP Φ F ω0 d' z) :=
  que_congr s b (fun i hi => by
    rw [allP_eq Φ ω0 z (hF b hb i) (by rw [len_take hi]; omega), allP_eq Φ ω0 z (hF b hb i) (by rw [len_take hi]; omega)]) rfl

theorem Fol.mono {Φ : FanSpace T Z} {F : Finset (List ℕ)} (hF : Closed F) {ω0 : Ω} {s : List ℕ → ℕ → Line} {d d' : ℕ} {z : Z}
    (h : Fol Φ F ω0 s d z) (hd : d' ≤ d) : Fol Φ F ω0 s d' z := fun b hb hl => by
  rw [h b hb (hl.trans_le hd), que_past Φ hF ω0 s hb (hl.le.trans hd) hl.le]

theorem measurable_ray (b : List ℕ) : Measurable (ray (Ω := Ω) b) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd

theorem measurable_que (hT : IsDiskTree T) (s : List ℕ → ℕ → Line) (b : List ℕ) : Measurable (que T s b) :=
  (measurable_askOf hT b (s b) b.length).comp (measurable_ray b)

theorem measurable_allP {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (ω0 : Ω) (d : ℕ) : Measurable (allP Φ F ω0 d) := by
  obtain ⟨h1, -, -, -, h2, h3, -⟩ := h
  refine (Measurable.of_eval fun b => ?_).prodMk ((h1.2.1.comp (h2 [])).prodMk h3)
  by_cases hb : b ∈ F ∧ b.length < d
  · simp only [hb]; exact h2 _
  · simp only [hb]; exact measurable_const

/-- Null for the entry `e`. -/
def NullF (e : List ℕ × ℕ) (S : Set (All Ω)) : Prop :=
  ∀ (V : List ℕ → Ω) (y : LoopDisk) (m : Marks), I01.seedLaw {t | (V, y, put m e t) ∈ S} = 0

theorem zeroF {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (ω0 : Ω) {e : List ℕ × ℕ} {S : Set (All Ω)}
    (hS : MeasurableSet S) (h0 : NullF e S) : ∀ᵐ z ∂Φ.law, allP Φ F ω0 0 z ∉ S := by
  obtain ⟨h1, -, -, hp, h2, h3, h4, -⟩ := h
  have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h1.2.1.comp (h2 [])).prodMk h3
  let S1 : Set (LoopDisk × Marks) := {q | ((fun _ => ω0 : List ℕ → Ω), q) ∈ S}
  have hS1 : MeasurableSet S1 := (measurable_const.prodMk measurable_id) hS
  have h5 : (unitLaw.prod marksLaw) S1 = 0 := by
    rw [Measure.measure_prod_null hS1]
    refine Filter.Eventually.of_forall fun y => ?_
    exact marks_null e (measurable_prodMk_left hS1) fun m => h0 _ y m
  have h6 : (Φ.law.map fun z => (T.disk (Φ.node z []), Φ.marks z)) S1 = 0 := by rw [h4]; exact h5
  rw [Measure.map_apply hm hS1] at h6
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h6] with z hz hs
  refine hz ?_
  have : allP Φ F ω0 0 z = ((fun _ => ω0 : List ℕ → Ω), T.disk (Φ.node z []), Φ.marks z) := by simp [allP]
  rw [this] at hs; exact hs

/-- The nodes of one depth. -/
def nodes (Φ : FanSpace T Z) (F : Finset (List ℕ)) (d : ℕ) (z : Z) : lev F d → Ω := fun b => Φ.node z b

theorem measurable_nodes {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (d : ℕ) : Measurable (nodes Φ F d) :=
  Measurable.of_eval fun _ => h.2.2.2.2.1 _

/-- Asked for one depth. -/
def asks (T : TreeSpace Ω) {ι : Type} (w : ι → Ω) : ι → LoopDisk × ℝ := fun i => ask T (w i)

theorem measurable_asks (hT : IsDiskTree T) {ι : Type} : Measurable (asks T (ι := ι)) :=
  Measurable.of_eval fun i => (measurable_ask hT).comp (measurable_pi_apply i)

/-- The law clause of a fan at one depth. -/
theorem level_law {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (ω0 : Ω) :
    ∃ (κ : Kernel (LoopDisk × ℝ) Ω) (_ : IsMarkovKernel κ), IsRedraw T κ ∧ ∀ d (A : Set (All Ω)) (B : Set (lev F d → Ω)), MeasurableSet A → MeasurableSet B →
      Φ.law (allP Φ F ω0 d ⁻¹' A ∩ nodes Φ F d ⁻¹' B) = ∫⁻ z in allP Φ F ω0 d ⁻¹' A, many κ (lev F d) (asks T (nodes Φ F d z)) B ∂Φ.law := by
  have hf := h
  obtain ⟨hT, -, -, hp, hn, -, -, -, -, κ, hκ, hlaw⟩ := h
  have hmk : IsMarkovKernel κ := hκ.1
  refine ⟨κ, hmk, hκ, fun d A B hA hB => ?_⟩
  refine box_law (measurable_nodes hf F d) (K := (many κ (lev F d)).comap _ ((measurable_asks hT).comp (measurable_nodes hf F d))) (fun B hB => ?_) hB
  let g : (({b : List ℕ // b.length < d} → Ω) × LoopDisk × (List ℕ → ℕ → ℝ)) → All Ω :=
    fun q => (fun b => if hb : b ∈ F ∧ b.length < d then q.1 ⟨b, hb.2⟩ else ω0, q.2.1, q.2.2)
  have hg : Measurable g := by
    refine (Measurable.of_eval fun b => ?_).prodMk (measurable_snd.fst.prodMk measurable_snd.snd)
    by_cases hb : b ∈ F ∧ b.length < d
    · simp only [hb]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hb]; exact measurable_const
  have e := hlaw d (lev F d) (g ⁻¹' A) (fun b => if hb : b ∈ lev F d then B ⟨b, hb⟩ else univ) (fun b hb => (mem_lev.1 hb).2) (hg hA) fun b => by
    by_cases hb : b ∈ lev F d
    · simp only [hb, dite_true]; exact hB _
    · simp only [hb, dite_false]; exact .univ
  have e1 : {z | ∀ b ∈ lev F d, Φ.node z b ∈ if hb : b ∈ lev F d then B ⟨b, hb⟩ else univ} = nodes Φ F d ⁻¹' Set.pi univ B := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies]
    exact ⟨fun h b => by have := h b b.2; rwa [dite_eq_left b.2] at this, fun h b hb => by rw [dite_eq_left hb]; exact h ⟨b, hb⟩⟩
  dsimp only at e
  rw [e1] at e
  refine e.trans (lintegral_congr fun z => ?_)
  change _ = Measure.pi _ _
  rw [Measure.pi_pi, ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun b _ => by rw [dite_eq_left b.2]; rfl

/-- **An entry which no address of depth `< d` has read avoids every set which is null for it.** -/
theorem unreadF {Φ : FanSpace T Z} (h : IsFan Φ) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) (s : List ℕ → ℕ → Line) {e : List ℕ × ℕ} :
    ∀ d, (∀ b ∈ F, b.length < d → ¬ Reads b (s b) b.length e) →
      ∀ S : Set (All Ω), MeasurableSet S → NullF e S → ∀ᵐ z ∂Φ.law, Fol Φ F ω0 s d z → allP Φ F ω0 d z ∉ S := by
  have hstd := standard_loopDisk
  let := upgradeStandardBorel LoopDisk
  have hf := h
  obtain ⟨κ, hmk, hκ, hlaw⟩ := level_law h F ω0
  obtain ⟨hT, -, -, hp, h2, h3, -⟩ := h
  have hask := measurable_ask hT
  intro d
  induction d with
  | zero =>
    intro _ S hS h0
    filter_upwards [zeroF hf F ω0 hS h0] with z hz _ using hz
  | succ d ih =>
    intro hr S hS h0
    have ih := ih fun j hj hl => hr j hj (by omega)
    have hx := measurable_allP hf F ω0 d
    let Q : All Ω → lev F d → LoopDisk × ℝ := fun x b => que T s b x
    have hQ : Measurable Q := Measurable.of_eval fun b => measurable_que hT s b
    let up : All Ω × (lev F d → Ω) → All Ω := fun p => (fun b => if hb : b ∈ lev F d then p.2 ⟨b, hb⟩ else p.1.1 b, p.1.2)
    have hup : Measurable up := by
      refine (Measurable.of_eval fun b => ?_).prodMk measurable_fst.snd
      by_cases hb : b ∈ lev F d
      · simp only [hb, dite_true]; exact (measurable_pi_apply _).comp measurable_snd
      · simp only [hb, dite_false]; exact (measurable_pi_apply _).comp measurable_fst.fst
    have hS2 : MeasurableSet (up ⁻¹' S) := hup hS
    let G : Set (All Ω) := {x | ∀ b ∈ F, b.length < d → ask T (x.1 b) = que T s b x}
    have hG : MeasurableSet G := by
      have : G = ⋂ b : List ℕ, ⋂ _ : b ∈ F, ⋂ _ : b.length < d, {x : All Ω | ask T (x.1 b) = que T s b x} := by ext x; simp [G]
      rw [this]
      exact .iInter fun b => .iInter fun _ => .iInter fun _ =>
        measurableSet_eq_fun (hask.comp ((measurable_pi_apply b).comp measurable_fst)) (measurable_que hT s b)
    let S' : Set (All Ω) := {x | many κ (lev F d) (Q x) {w | up (x, w) ∈ S} ≠ 0}
    have hS' : MeasurableSet S' := by
      have : Measurable fun x : All Ω => ((many κ (lev F d)).comap _ hQ) x (Prod.mk x ⁻¹' (up ⁻¹' S)) :=
        Kernel.measurable_kernel_prodMk_left hS2
      exact (this (measurableSet_singleton 0)).compl
    have hn : NullF e S' := by
      intro V y m
      let q := Q (V, y, m)
      have hq : ∀ t, Q (V, y, put m e t) = q := fun t => funext fun b => by
        have hb := mem_lev.1 b.2
        exact askOf_put T b (s b) (b : List ℕ).length (hr b hb.1 (by omega)) _ y m t
      let R : Set ((lev F d → Ω) × ℝ) := {p | up ((V, y, put m e p.2), p.1) ∈ S}
      have hR : MeasurableSet R := by
        have : Measurable fun p : (lev F d → Ω) × ℝ => ((V, y, put m e p.2), p.1) :=
          (measurable_const.prodMk (measurable_const.prodMk ((measurable_put e).comp
            (measurable_const.prodMk measurable_snd)))).prodMk measurable_fst
        exact (hup.comp this) hS
      have h1 : ((many κ (lev F d) q).prod I01.seedLaw) R = 0 := by
        rw [Measure.measure_prod_null hR]
        exact Filter.Eventually.of_forall fun w => h0 (fun b => if hb : b ∈ lev F d then w ⟨b, hb⟩ else V b) y m
      have h2 : (I01.seedLaw.prod (many κ (lev F d) q)) (Prod.swap ⁻¹' R) = 0 := by
        rw [← Measure.prod_swap, Measure.map_apply measurable_swap hR] at h1; exact h1
      rw [Measure.measure_prod_null (measurable_swap hR)] at h2
      refine measure_mono_null ?_ (ae_iff.1 h2)
      intro t ht
      change many κ (lev F d) (Q (V, y, put m e t)) _ ≠ 0 at ht
      rw [hq] at ht
      exact ht
    have hfib : ∀ᵐ z ∂Φ.law, ∀ᵐ w ∂many κ (lev F d) (asks T (nodes Φ F d z)), asks T w = asks T (nodes Φ F d z) := by
      have h1 : ∀ᵐ z ∂Φ.law, ∀ b : lev F d, ∀ᵐ ω ∂κ (ask T (Φ.node z b)), ask T ω = ask T (Φ.node z b) := ae_all_iff.2 fun b =>
        ae_of_ae_map (h2 _).aemeasurable ((node_law hf b).ae_le (ae_of_ae_map hask.aemeasurable (redraw_fibre hT hκ)))
      filter_upwards [h1] with z hz
      have h4 : ∀ᵐ w ∂many κ (lev F d) (asks T (nodes Φ F d z)), ∀ b : lev F d, ask T (w b) = ask T (Φ.node z b) := ae_all_iff.2 fun b =>
        (Measure.quasiMeasurePreserving_eval (fun b : lev F d => κ (asks T (nodes Φ F d z) b)) b).ae (hz b)
      filter_upwards [h4] with w hw using funext hw
    have key := one_draw hx (measurable_nodes hf F d) (measurable_asks hT) hQ (fun A B hA hB => hlaw d A B hA hB) hfib hG hS2 ?_
    · filter_upwards [key] with z hz hfo hs
      have hfd := hfo.mono hF (Nat.le_succ d)
      refine hz ?_ ?_ ?_
      · intro b hb hl
        rw [allP_eq Φ ω0 z hb hl]; exact hfd b hb hl
      · refine funext fun b => ?_
        have hb := mem_lev.1 b.2
        change ask T (Φ.node z b) = que T s b _
        rw [hfo b hb.1 (by omega), que_past Φ hF ω0 s hb.1 (by omega) hb.2.le]
      · change up (allP Φ F ω0 d z, nodes Φ F d z) ∈ S
        have : up (allP Φ F ω0 d z, nodes Φ F d z) = allP Φ F ω0 (d + 1) z := by
          refine Prod.ext (funext fun b => ?_) rfl
          by_cases hb : b ∈ lev F d
          · have hb' := mem_lev.1 hb
            rw [allP_eq Φ ω0 z hb'.1 (by omega)]
            simp only [up, hb, dite_true]; rfl
          · have : (b ∈ F ∧ b.length < d + 1) ↔ (b ∈ F ∧ b.length < d) := by
              refine and_congr_right fun hb1 => ?_
              have : b.length ≠ d := fun hl => hb (mem_lev.2 ⟨hb1, hl⟩)
              omega
            simp only [up, hb, dite_false, allP, this]
        rw [this]; exact hs
    · filter_upwards [ih S' hS' hn] with z hz hg
      have : Fol Φ F ω0 s d z := fun b hb hl => by
        have := hg b hb hl
        rwa [allP_eq Φ ω0 z hb hl] at this
      exact not_not.1 (hz this)

end CriticalFK.P1733
