import CriticalFK.P1733Past
import CriticalFK.P1733Windows

/-! P1733: at one depth all targets together are free given the paths before, all source numbers and the disks of this depth. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1733
open S48 S07 P660 P1678

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Paths, and all source numbers. -/
abbrev Info' := (List ℕ → CornerPath) × (List ℕ → ℝ)

def infoF (T : TreeSpace Ω) (x : All Ω) : Info' := (fun b => T.path (x.1 b), fun b => x.2.2 b 0)

theorem measurable_infoF (hT : IsDiskTree T) : Measurable (infoF T) :=
  (Measurable.of_eval fun b => hT.2.2.1.comp ((measurable_pi_apply b).comp measurable_fst)).prodMk
    (Measurable.of_eval fun b => (measurable_pi_apply 0).comp ((measurable_pi_apply b).comp measurable_snd.snd))

theorem infoF_put (V : List ℕ → Ω) (y : LoopDisk) (m : Marks) (b : List ℕ) (k : ℕ) (t : ℝ) :
    infoF T (V, y, put m (b, k + 1) t) = infoF T (V, y, m) :=
  Prod.ext rfl (funext fun c => put_ne m t (by simp))

/-- What is known before the depth `d`. -/
abbrev kno (Φ : FanSpace T Z) (F : Finset (List ℕ)) (ω0 : Ω) (d : ℕ) (z : Z) : Info' := infoF T (allP Φ F ω0 d z)

theorem measurable_kno {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (ω0 : Ω) (d : ℕ) : Measurable (kno Φ F ω0 d) :=
  (measurable_infoF h.1).comp (measurable_allP h F ω0 d)

theorem fine_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Fine Φ z := by
  filter_upwards [fan_good h, P910.ranks_ae h, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1] with z h1 h2 h3 h4
  exact ⟨h1, h4, h3, fun a => (P910.bySize_spec (h1 a).1.2.2.1.1.2.1 (h2 a)).1⟩

theorem que_true {Φ : FanSpace T Z} (h : IsFan Φ) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) {z : Z} (hz : Fine Φ z) {s : List ℕ → ℕ → Line} {d : ℕ}
    {b : List ℕ} (hb : b ∈ F) (hs : ∀ i ≤ b.length, s b i = scriptOf Φ b z i) (hl : b.length ≤ d) : ask T (Φ.node z b) = que T s b (allP Φ F ω0 d z) := by
  have h1 := script_ask h.2.2.1 (a := b) (z := z) (d := b.length) le_rfl (fun j _ => hz.good _) hz.aims hz.gives ω0 (d' := b.length) le_rfl le_rfl
  rw [List.take_length] at h1
  rw [h1, ← askOf_script T b b.length hs]
  refine askOf_congr T b (s b) b.length (fun i hi => ?_) _ _
  rw [allP_eq Φ ω0 z (hF b hb i) (by rw [len_take hi]; omega), ite_eq_left hi]

abbrev U01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
instance : IsProbabilityMeasure U01 := ⟨by simp [U01]⟩

/-- The targets in `A` are read, the others are drawn. -/
def fillIn {ι : Type} (A : Finset ι) (p : (ι → LoopDisk × ℝ) × (ι → ℝ)) : ι → LoopDisk × ℝ := fun b => ((p.1 b).1, if b ∈ A then (p.1 b).2 else p.2 b)

theorem measurable_fillIn {ι : Type} (A : Finset ι) : Measurable (fillIn A) := by
  refine Measurable.of_eval fun b => ((measurable_pi_apply b).comp measurable_fst).fst.prodMk ?_
  by_cases hb : b ∈ A
  · simp only [hb, ite_true]; exact ((measurable_pi_apply b).comp measurable_fst).snd
  · simp only [hb, ite_false]; exact (measurable_pi_apply b).comp measurable_snd

/-- The scripts of a finite set of addresses. -/
def scr (F : Finset (List ℕ)) (L : F → List Line) (b : List ℕ) : ℕ → Line := if h : b ∈ F then ofList (L ⟨b, h⟩) else ofList []

/-- One more target. -/
theorem ask_one {Φ : FanSpace T Z} (h : IsFan Φ) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) (d : ℕ) {N : Set (Info' × (lev F d → LoopDisk × ℝ))}
    (hN : MeasurableSet N) (A : Finset (lev F d)) (k : lev F d) (hk : k ∉ A)
    (h1 : ∀ᵐ z ∂Φ.law, (Measure.pi fun _ : lev F d => U01) {t | (kno Φ F ω0 d z, fillIn A (asks T (nodes Φ F d z), t)) ∈ N} = 0) :
    ∀ᵐ z ∂Φ.law, (Measure.pi fun _ : lev F d => U01) {t | (kno Φ F ω0 d z, fillIn (insert k A) (asks T (nodes Φ F d z), t)) ∈ N} = 0 := by
  have hT := h.1
  have hu := unit_prob hT
  have hkF := mem_lev.1 k.2
  let P : Measure (lev F d → ℝ) := Measure.pi fun _ => U01
  -- the bad sets for given questions
  let Bd : Finset (lev F d) → Set (Info' × (lev F d → LoopDisk × ℝ)) := fun A => {p | P {t | (p.1, fillIn A (p.2, t)) ∈ N} ≠ 0}
  have mBd : ∀ A, MeasurableSet (Bd A) := fun A => by
    have : MeasurableSet {q : (Info' × (lev F d → LoopDisk × ℝ)) × (lev F d → ℝ) | (q.1.1, fillIn A (q.1.2, q.2)) ∈ N} :=
      (measurable_fst.fst.prodMk ((measurable_fillIn A).comp (measurable_fst.snd.prodMk measurable_snd))) hN
    exact (measurable_measure_prodMk_left this (measurableSet_singleton 0)).compl
  have hdraw : ∀ (i : Info') (q : lev F d → LoopDisk × ℝ), (i, q) ∉ Bd A →
      U01 {u | (i, Function.update q k ((q k).1, u)) ∈ Bd (insert k A)} = 0 := fun i q hq => by
    have h2 : P {t | (i, fillIn A (q, t)) ∈ N} = 0 := not_not.1 hq
    have hupd := measurable_update (X := ℝ) k
    have mN : MeasurableSet {t | (i, fillIn A (q, t)) ∈ N} := (measurable_const.prodMk ((measurable_fillIn A).comp measurable_prodMk_left)) hN
    have h3 : (P.prod U01) ((fun p => Function.update p.1 k p.2) ⁻¹' {t | (i, fillIn A (q, t)) ∈ N}) = 0 := by
      rw [← Measure.map_apply hupd mN, resample]; exact h2
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap (hupd mN), Measure.measure_prod_null (measurable_swap (hupd mN))] at h3
    refine measure_mono_null (fun u hu => ?_) (ae_iff.1 h3)
    refine fun hc => hu ?_
    refine measure_mono_null (fun t ht => ?_) hc
    change (i, fillIn A (q, Function.update t k u)) ∈ N
    have : fillIn A (q, Function.update t k u) = fillIn (insert k A) (Function.update q k ((q k).1, u), t) := by
      funext b
      unfold fillIn
      by_cases hb : b = k
      · subst hb; simp [hk]
      · simp [hb]
    rw [this]; exact ht
  let Q : (List ℕ → ℕ → Line) → All Ω → lev F d → LoopDisk × ℝ := fun s x b => que T s b x
  have hQ : ∀ s, Measurable (Q s) := fun s => Measurable.of_eval fun b => measurable_que hT s b
  let S : (List ℕ → ℕ → Line) → Set (All Ω) := fun s => {x | (infoF T x, Q s x) ∉ Bd A ∧ (frame T (s k) (ray k x).1 (k : List ℕ).length).2 ≠ 0 ∧
    (Q s x k).2 ∈ Ioo (0 : ℝ) 1 ∧ (infoF T x, Q s x) ∈ Bd (insert k A)}
  have hI := measurable_infoF hT
  have hSm : ∀ s, MeasurableSet (S s) := fun s =>
    ((hI.prodMk (hQ s)) (mBd A)).compl.inter
      (((((measurable_frame hT (s k) _).comp (measurable_fst.comp (measurable_ray _))).snd) (measurableSet_singleton 0)).compl.inter
        ((((measurable_pi_apply k).comp (hQ s)).snd measurableSet_Ioo).inter ((hI.prodMk (hQ s)) (mBd _))))
  have hS0 : ∀ s : List ℕ → ℕ → Line, (∀ b ∈ F, b.length ≤ d → b ≠ k → ¬ Reads b (s b) b.length ((s k (k : List ℕ).length).2.2.1, (s k (k : List ℕ).length).2.2.2 + 1)) →
      NullF ((s k (k : List ℕ).length).2.2.1, (s k (k : List ℕ).length).2.2.2 + 1) (S s) := fun s hr V y m => by
    set e : List ℕ × ℕ := ((s k (k : List ℕ).length).2.2.1, (s k (k : List ℕ).length).2.2.2 + 1) with he
    have hi : ∀ t, infoF T (V, y, put m e t) = infoF T (V, y, m) := fun t => infoF_put V y m _ _ t
    let fr := frame T (s k) (ray k (V, y, m)).1 (k : List ℕ).length
    have hq : ∀ t, Q s (V, y, put m e t) = Function.update (Q s (V, y, m)) k ((Q s (V, y, m) k).1, (t - fr.1) * fr.2) := fun t => by
      funext b
      by_cases hb : b = k
      · subst hb
        rw [Function.update_self]
        refine Prod.ext ?_ ?_
        · exact diskOf_put T b (s b) (b : List ℕ).length (fun _ h => absurd (congrArg Prod.snd h) (by simp [he])) _ y m t
        · change (put m e t _ _ - _) * _ = _
          have := put_same m e t
          dsimp only [he] at this ⊢
          rw [this]; rfl
      · rw [Function.update_of_ne hb]
        have hb' := mem_lev.1 b.2
        exact askOf_put T b (s b) (b : List ℕ).length (hr b hb'.1 hb'.2.le fun h => hb (Subtype.ext h)) _ y m t
    by_cases hb : (infoF T (V, y, m), Q s (V, y, m)) ∈ Bd A ∨ fr.2 = 0
    · have : {t | (V, y, put m e t) ∈ S s} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨g1, g2, -⟩
        rcases hb with hb | hb
        · refine g1 ?_
          rw [hi, hq]
          have : ∀ t', fillIn A (Function.update (Q s (V, y, m)) k ((Q s (V, y, m) k).1, (t - fr.1) * fr.2), t') = fillIn A (Q s (V, y, m), t') := fun t' => by
            funext c
            unfold fillIn
            by_cases hc : c = k
            · subst hc; simp [hk]
            · simp [hc]
          change P _ ≠ 0
          simp only [this]
          exact hb
        · exact g2 hb
      rw [this, measure_empty]
    · rw [not_or] at hb
      have h2 := hdraw _ _ hb.1
      have mE : MeasurableSet {u | (infoF T (V, y, m), Function.update (Q s (V, y, m)) k ((Q s (V, y, m) k).1, u)) ∈ Bd (insert k A)} :=
        (measurable_const.prodMk ((measurable_update (X := LoopDisk × ℝ) k).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))) (mBd _)
      have h3 : (volume : Measure ℝ) ({u | (infoF T (V, y, m), Function.update (Q s (V, y, m)) k ((Q s (V, y, m) k).1, u)) ∈ Bd (insert k A)} ∩ Ioo 0 1) = 0 := by
        rwa [Measure.restrict_apply mE] at h2
      refine measure_mono_null (fun t ht => ?_) (affine_null h3 fr.1 hb.2)
      obtain ⟨-, -, g3, g4⟩ := ht
      rw [hq] at g3 g4
      rw [hi] at g4
      rw [Function.update_self] at g3
      exact ⟨g4, g3⟩
  have h3 : ∀ᵐ z ∂Φ.law, ∀ L : F → List Line, (∀ b ∈ F, b.length ≤ d → b ≠ k → ¬ Reads b (scr F L b) b.length
      ((scr F L k (k : List ℕ).length).2.2.1, (scr F L k (k : List ℕ).length).2.2.2 + 1)) → Fol Φ F ω0 (scr F L) d z → allP Φ F ω0 d z ∉ S (scr F L) := by
    rw [ae_all_iff]; intro L
    by_cases hr : ∀ b ∈ F, b.length ≤ d → b ≠ k → ¬ Reads b (scr F L b) b.length ((scr F L k (k : List ℕ).length).2.2.1, (scr F L k (k : List ℕ).length).2.2.2 + 1)
    · filter_upwards [unreadF h hF ω0 (scr F L) d (fun b hb hl => hr b hb hl.le fun e => by rw [e] at hl; omega) _ (hSm _) (hS0 _ hr)] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hr
  filter_upwards [h1, h3, fine_ae h] with z h4 h5 hz
  choose L hL using fun b : F => exists_list (scriptOf Φ b z) (b : List ℕ).length
  have hs : ∀ b ∈ F, ∀ i ≤ b.length, scr F L b i = scriptOf Φ b z i := fun b hb i hi => by
    unfold scr; rw [dite_eq_left hb]; exact hL ⟨b, hb⟩ i hi
  have hq : ∀ b ∈ F, b.length ≤ d → ask T (Φ.node z b) = que T (scr F L) b (allP Φ F ω0 d z) := fun b hb hl => que_true h hF ω0 hz hb (hs b hb) hl
  have he : ∀ b ∈ F, (scr F L b b.length).2.2 = entry Φ z b := fun b hb => by rw [hs b hb _ le_rfl, script_entry]
  have hQe : Q (scr F L) (allP Φ F ω0 d z) = asks T (nodes Φ F d z) := funext fun b => (hq b (mem_lev.1 b.2).1 (mem_lev.1 b.2).2.le).symm
  have h6 := h5 L (fun b hb hl hne hr => ?_) (fun b hb hl => hq b hb hl.le)
  · by_contra hc
    refine h6 ⟨?_, ?_, ?_, ?_⟩
    · rw [hQe]; exact fun hn => hn h4
    · have hst := state h.2.2.1 (a := k) (z := z) (d := (k : List ℕ).length) le_rfl (fun j _ => hz.good _) hz.aims _ le_rfl
      have e1 : frame T (scr F L k) (ray k (allP Φ F ω0 d z)).1 (k : List ℕ).length =
          frame T (scriptOf Φ k z) (fun i => Φ.node z ((k : List ℕ).take i)) (k : List ℕ).length := by
        rw [frame_script T _ _ (hs k hkF.1)]
        refine frame_congr T _ _ fun i hi => ?_
        exact allP_eq Φ ω0 z (hF k hkF.1 i) (by rw [len_take hi]; omega)
      rw [e1, hst.frame]
      exact hst.rate.ne'
    · rw [hQe]
      have hst := state h.2.2.1 (a := k) (z := z) (d := (k : List ℕ).length) le_rfl (fun j _ => hz.good _) hz.aims _ le_rfl
      have ham := aim hz.aims k (k : List ℕ).length
      have := hst.inside _ ham.1
      rw [← ham.2, List.take_length] at this
      exact this
    · rw [hQe]; exact hc
  · rcases hr with hr | ⟨-, hr⟩
    · have e1 := congrArg Prod.fst hr
      have e2 := congrArg Prod.snd hr
      dsimp only at e1 e2
      refine entry_ne h.2.2.1 hz hne ?_
      rw [← he b hb, ← he k hkF.1]
      exact Prod.ext e1.symm (by omega)
    · exact absurd (congrArg Prod.snd hr) (by simp)

/-- **All targets of one depth.** -/
theorem ask_all {Φ : FanSpace T Z} (h : IsFan Φ) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) (d : ℕ)
    (h1 : Free Φ.law (kno Φ F ω0 d) (fun z (b : lev F d) => T.disk (Φ.node z b)) (Measure.pi fun _ => unitLaw)) :
    Free Φ.law (kno Φ F ω0 d) (fun z => asks T (nodes Φ F d z)) (Measure.pi fun _ => unitLaw.prod U01) := by
  have hT := h.1
  have hu := unit_prob hT
  have mk := measurable_kno h F ω0 d
  have ma := (measurable_asks hT).comp (measurable_nodes h F d)
  have md : Measurable fun z (b : lev F d) => T.disk (Φ.node z b) := Measurable.of_eval fun b => hT.2.1.comp (h.2.2.2.2.1 _)
  refine (free_iff mk ma).2 fun N hN h0 => ?_
  let P : Measure (lev F d → ℝ) := Measure.pi fun _ => U01
  let E := MeasurableEquiv.arrowProdEquivProdArrow LoopDisk ℝ (lev F d)
  have hE := measurePreserving_arrowProdEquivProdArrow LoopDisk ℝ (lev F d) (fun _ => unitLaw) fun _ => U01
  have base : ∀ᵐ z ∂Φ.law, P {t | (kno Φ F ω0 d z, fillIn ∅ (asks T (nodes Φ F d z), t)) ∈ N} = 0 := by
    let B : Set (Info' × (lev F d → LoopDisk)) := {p | P {t | (p.1, E.symm (p.2, t)) ∈ N} ≠ 0}
    have mB : MeasurableSet B := by
      have : MeasurableSet {q : (Info' × (lev F d → LoopDisk)) × (lev F d → ℝ) | (q.1.1, E.symm (q.1.2, q.2)) ∈ N} :=
        (measurable_fst.fst.prodMk (E.symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd))) hN
      exact (measurable_measure_prodMk_left this (measurableSet_singleton 0)).compl
    have h2 := (free_iff mk md).1 h1 B mB ?_
    · filter_upwards [h2] with z hz
      have := not_not.1 hz
      refine Eq.trans (congrArg P ?_) this
      ext t
      have : fillIn ∅ (asks T (nodes Φ F d z), t) = E.symm (fun b => T.disk (Φ.node z b), t) := by
        funext b; simp only [fillIn, Finset.notMem_empty, ite_false]; rfl
      rw [mem_ofPred_eq, mem_ofPred_eq, this]
    · filter_upwards [h0] with z hz
      have ms : MeasurableSet {y | (kno Φ F ω0 d z, y) ∈ N} := measurable_prodMk_left hN
      have h3 := hE.symm.measure_preimage ms.nullMeasurableSet
      rw [hz] at h3
      exact ae_iff.1 ((Measure.measure_prod_null (E.symm.measurable ms)).1 h3)
  have all : ∀ A : Finset (lev F d), ∀ᵐ z ∂Φ.law, P {t | (kno Φ F ω0 d z, fillIn A (asks T (nodes Φ F d z), t)) ∈ N} = 0 := fun A => by
    induction A using Finset.induction_on with
    | empty => exact base
    | insert k A hk ih => exact ask_one h hF ω0 d hN A k hk ih
  filter_upwards [all Finset.univ] with z hz hc
  have : {t : lev F d → ℝ | (kno Φ F ω0 d z, fillIn Finset.univ (asks T (nodes Φ F d z), t)) ∈ N} = univ := by
    ext t
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    have : fillIn Finset.univ (asks T (nodes Φ F d z), t) = asks T (nodes Φ F d z) := by funext b; simp [fillIn]
    rw [this]; exact hc
  rw [this, measure_univ] at hz
  exact one_ne_zero hz

end CriticalFK.P1733
