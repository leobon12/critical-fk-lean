import CriticalFK.P660Nodes

/-! P660: an entry which was not read on the ray before depth `d` avoids every set which is null for it. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open S48 S07

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The past of depth `d` along the ray `a`. -/
def past (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) (z : Z) : Past Ω :=
  (fun i => if i < d then Φ.node z (a.take i) else ω0, T.disk (Φ.node z []), Φ.marks z)

/-- The script `s` is right at the depths `< d`. -/
def Follows (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (s : ℕ → Line) (d : ℕ) (z : Z) : Prop :=
  ∀ j < d, ask T (Φ.node z (a.take j)) = askOf T a s j (past Φ a ω0 d z)

theorem askOf_past (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (s : ℕ → Line) {j d d' : ℕ} (h : j ≤ d) (h' : j ≤ d') (z : Z) :
    askOf T a s j (past Φ a ω0 d z) = askOf T a s j (past Φ a ω0 d' z) :=
  askOf_congr T a s j (fun i hi => by simp [hi.trans_le h, hi.trans_le h']) _ _

theorem Follows.mono {Φ : FanSpace T Z} {a : List ℕ} {ω0 : Ω} {s : ℕ → Line} {d d' : ℕ} {z : Z} (h : Follows Φ a ω0 s d z)
    (hd : d' ≤ d) : Follows Φ a ω0 s d' z := fun j hj => by
  rw [h j (hj.trans_le hd), askOf_past Φ a ω0 s (hj.le.trans hd) hj.le]

/-- Null for the entry `e`. -/
def NullFor (e : List ℕ × ℕ) (S : Set (Past Ω)) : Prop :=
  ∀ (V : ℕ → Ω) (y : LoopDisk) (m : Marks), I01.seedLaw {t | (V, y, put m e t) ∈ S} = 0

theorem measurable_past {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) (d : ℕ) : Measurable (past Φ a ω0 d) := by
  obtain ⟨h1, -, -, -, h2, h3, -⟩ := h
  refine (Measurable.of_eval fun i => ?_).prodMk ((h1.2.1.comp (h2 [])).prodMk h3)
  by_cases hi : i < d
  · simp only [hi, ite_true]; exact h2 _
  · simp only [hi, ite_false]; exact measurable_const

theorem start_null {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {e : List ℕ × ℕ} {S : Set (Past Ω)}
    (hS : MeasurableSet S) (h0 : NullFor e S) : ∀ᵐ z ∂Φ.law, past Φ a ω0 0 z ∉ S := by
  have hf := h
  obtain ⟨h1, -, -, hp, h2, h3, h4, -⟩ := h
  have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h1.2.1.comp (h2 [])).prodMk h3
  let S1 : Set (LoopDisk × Marks) := {q | ((fun _ => ω0 : ℕ → Ω), q) ∈ S}
  have hS1 : MeasurableSet S1 := (measurable_const.prodMk measurable_id) hS
  have h5 : (unitLaw.prod marksLaw) S1 = 0 := by
    rw [Measure.measure_prod_null hS1]
    refine Filter.Eventually.of_forall fun y => ?_
    exact marks_null e (measurable_prodMk_left hS1) fun m => h0 _ y m
  have h6 : (Φ.law.map fun z => (T.disk (Φ.node z []), Φ.marks z)) S1 = 0 := by rw [h4]; exact h5
  rw [Measure.map_apply hm hS1] at h6
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h6] with z hz hs
  refine hz ?_
  have : past Φ a ω0 0 z = ((fun _ => ω0 : ℕ → Ω), T.disk (Φ.node z []), Φ.marks z) := by simp [past]
  rw [this] at hs; exact hs

/-- The law clause of a fan at one node of a ray. -/
theorem ray_law {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {κ : Kernel (LoopDisk × ℝ) Ω}
    (hκ : ∀ (d : ℕ) (S : Finset (List ℕ))
      (A : Set (({a : List ℕ // a.length < d} → Ω) × LoopDisk × (List ℕ → ℕ → ℝ))) (B : List ℕ → Set Ω),
      (∀ a ∈ S, a.length = d) → MeasurableSet A → (∀ a, MeasurableSet (B a)) →
      let past := fun z => ((fun a => Φ.node z a.1 : {a : List ℕ // a.length < d} → Ω), T.disk (Φ.node z []), Φ.marks z)
      Φ.law (past ⁻¹' A ∩ {z | ∀ a ∈ S, Φ.node z a ∈ B a}) =
        ∫⁻ z in past ⁻¹' A, ∏ a ∈ S, κ (ask T (Φ.node z a)) (B a) ∂Φ.law)
    {d : ℕ} (hd : d ≤ a.length) {A : Set (Past Ω)} {B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Φ.law (past Φ a ω0 d ⁻¹' A ∩ (fun z => Φ.node z (a.take d)) ⁻¹' B) =
      ∫⁻ z in past Φ a ω0 d ⁻¹' A, κ (ask T (Φ.node z (a.take d))) B ∂Φ.law := by
  have hl : (a.take d).length = d := by rw [List.length_take]; omega
  let g : (({b : List ℕ // b.length < d} → Ω) × LoopDisk × (List ℕ → ℕ → ℝ)) → Past Ω :=
    fun q => (fun i => if hi : i < d then q.1 ⟨a.take i, (List.length_take_le _ _).trans_lt hi⟩ else ω0, q.2.1, q.2.2)
  have hg : Measurable g := by
    refine (Measurable.of_eval fun i => ?_).prodMk (measurable_snd.fst.prodMk measurable_snd.snd)
    by_cases hi : i < d
    · simp only [hi, dite_true]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hi, dite_false]; exact measurable_const
  have e := hκ d {a.take d} (g ⁻¹' A) (fun _ => B) (by simpa using hl) (hg hA) fun _ => hB
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at e
  exact e

theorem unread_null {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) (s : ℕ → Line) {e : List ℕ × ℕ} :
    ∀ d ≤ a.length, (∀ j < d, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law) → (∀ j < d, ¬ Reads a s j e) →
      ∀ S : Set (Past Ω), MeasurableSet S → NullFor e S →
        ∀ᵐ z ∂Φ.law, Follows Φ a ω0 s d z → past Φ a ω0 d z ∉ S := by
  have hstd := standard_loopDisk
  let := upgradeStandardBorel LoopDisk
  have hf := h
  obtain ⟨hT, -, -, hp, h2, h3, -, -, -, κ, hκ, hlaw⟩ := h
  have hmk : IsMarkovKernel κ := hκ.1
  have hask := measurable_ask hT
  intro d
  induction d with
  | zero =>
    intro _ _ _ S hS h0
    filter_upwards [start_null hf a ω0 hS h0] with z hz _ using hz
  | succ d ih =>
    intro hd hac hr S hS h0
    have ih := ih (by omega) (fun j hj => hac j (by omega)) fun j hj => hr j (by omega)
    have hx := measurable_past hf a ω0 d
    have hQ := measurable_askOf hT a s d
    let up : Past Ω × Ω → Past Ω := fun p => (Function.update p.1.1 d p.2, p.1.2)
    have hup : Measurable up :=
      ((measurable_update (X := Ω) d).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
    have hS2 : MeasurableSet (up ⁻¹' S) := hup hS
    let G : Set (Past Ω) := {x | ∀ j < d, ask T (x.1 j) = askOf T a s j x}
    have hG : MeasurableSet G := by
      have : G = ⋂ j : ℕ, ⋂ _ : j < d, {x : Past Ω | ask T (x.1 j) = askOf T a s j x} := by ext x; simp [G]
      rw [this]
      exact .iInter fun j => .iInter fun _ =>
        measurableSet_eq_fun (hask.comp ((measurable_pi_apply j).comp measurable_fst)) (measurable_askOf hT a s j)
    let S' : Set (Past Ω) := {x | κ (askOf T a s d x) {ω | up (x, ω) ∈ S} ≠ 0}
    have hS' : MeasurableSet S' := by
      have : Measurable fun x : Past Ω => (κ.comap _ hQ) x (Prod.mk x ⁻¹' (up ⁻¹' S)) :=
        Kernel.measurable_kernel_prodMk_left hS2
      exact (this (measurableSet_singleton 0)).compl
    have hn : NullFor e S' := by
      intro V y m
      let q := askOf T a s d (V, y, m)
      have hq : ∀ t, askOf T a s d (V, y, put m e t) = q := askOf_put T a s d (hr d (Nat.lt_succ_self d)) V y m
      let R : Set (Ω × ℝ) := {p | up ((V, y, put m e p.2), p.1) ∈ S}
      have hR : MeasurableSet R := by
        have : Measurable fun p : Ω × ℝ => ((V, y, put m e p.2), p.1) :=
          (measurable_const.prodMk (measurable_const.prodMk ((measurable_put e).comp
            (measurable_const.prodMk measurable_snd)))).prodMk measurable_fst
        exact (hup.comp this) hS
      have h1 : ((κ q).prod I01.seedLaw) R = 0 := by
        rw [Measure.measure_prod_null hR]
        exact Filter.Eventually.of_forall fun ω => h0 (Function.update V d ω) y m
      have h2 : (I01.seedLaw.prod (κ q)) (Prod.swap ⁻¹' R) = 0 := by
        rw [← Measure.prod_swap, Measure.map_apply measurable_swap hR] at h1; exact h1
      rw [Measure.measure_prod_null (measurable_swap hR)] at h2
      refine measure_mono_null ?_ (ae_iff.1 h2)
      intro t ht
      change κ (askOf T a s d (V, y, put m e t)) _ ≠ 0 at ht
      rw [hq] at ht
      exact ht
    have hfib : ∀ᵐ z ∂Φ.law, ∀ᵐ ω ∂κ (ask T (Φ.node z (a.take d))), ask T ω = ask T (Φ.node z (a.take d)) := by
      have h1 := redraw_fibre hT hκ
      have h3 := (hac d (Nat.lt_succ_self d)).ae_le (ae_of_ae_map hask.aemeasurable h1)
      exact ae_of_ae_map (h2 _).aemeasurable h3
    have key := one_draw hx (h2 (a.take d)) hask hQ (fun A B hA hB => ray_law hf a ω0 hlaw (by omega) hA hB) hfib hG hS2 ?_
    · filter_upwards [key] with z hz hfo hs
      have hfd := hfo.mono (Nat.le_succ d)
      refine hz ?_ ?_ ?_
      · intro j hj
        have := hfd j hj
        simpa [past, hj] using this
      · rw [hfo d (Nat.lt_succ_self d)]; exact askOf_past Φ a ω0 s (Nat.le_succ d) le_rfl z
      · change up (past Φ a ω0 d z, Φ.node z (a.take d)) ∈ S
        have : up (past Φ a ω0 d z, Φ.node z (a.take d)) = past Φ a ω0 (d + 1) z := by
          refine Prod.ext (funext fun i => ?_) rfl
          by_cases hi : i = d
          · subst hi; simp [up, past]
          · have : i ≤ d ↔ i < d := by omega
            simp [up, past, Function.update_of_ne hi, this]
        rw [this]; exact hs
    · filter_upwards [ih S' hS' hn] with z hz hg
      have : Follows Φ a ω0 s d z := fun j hj => by
        have := hg j hj
        simpa [past, hj] using this
      exact not_not.1 (hz this)

end CriticalFK.P660
#print axioms CriticalFK.P660.unread_null
