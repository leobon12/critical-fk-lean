import CriticalFK.P660Law
import CriticalFK.P1645Defs

/-! P1678: `P1645.FanChain`. Along the ray to an address one carries the paths at the strict ancestors together with all source numbers;
given these, the disk of the next node is free, then its target, then the whole sample. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1678
open S48 S07 P660

section general
variable {Z X Y : Type} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

/-- Given `f`, the element `g` is absolutely continuous to a free element with law `ν`. -/
def Free (μ : Measure Z) (f : Z → X) (g : Z → Y) (ν : Measure Y) : Prop := μ.map (fun z => (f z, g z)) ≪ (μ.map f).prod ν

theorem free_iff {μ : Measure Z} {f : Z → X} {g : Z → Y} {ν : Measure Y} [SFinite ν] (hf : Measurable f) (hg : Measurable g) :
    Free μ f g ν ↔ ∀ N : Set (X × Y), MeasurableSet N → (∀ᵐ z ∂μ, ν {y | (f z, y) ∈ N} = 0) → ∀ᵐ z ∂μ, (f z, g z) ∉ N := by
  have key : ∀ N : Set (X × Y), MeasurableSet N → ((μ.map f).prod ν N = 0 ↔ ∀ᵐ z ∂μ, ν {y | (f z, y) ∈ N} = 0) := fun N hN => by
    rw [Measure.measure_prod_null hN]
    exact ae_map_iff hf.aemeasurable (measurable_measure_prodMk_left hN (measurableSet_singleton 0))
  constructor
  · intro h N hN h0
    have h1 := h ((key N hN).2 h0)
    rw [Measure.map_apply (hf.prodMk hg) hN] at h1
    exact measure_eq_zero_iff_ae_notMem.1 h1
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply (hf.prodMk hg) hN]
    exact measure_eq_zero_iff_ae_notMem.2 (h N hN ((key N hN).1 h0))

/-- Less may be given. -/
theorem Free.less {X' : Type} [MeasurableSpace X'] {μ : Measure Z} {f : Z → X} {g : Z → Y} {ν : Measure Y} [SFinite ν] (h : Free μ f g ν)
    (hf : Measurable f) (hg : Measurable g) {k : X → X'} (hk : Measurable k) : Free μ (fun z => k (f z)) g ν := by
  refine (free_iff (hk.comp hf) hg).2 fun N hN h0 => ?_
  exact (free_iff hf hg).1 h ((fun p : X × Y => (k p.1, p.2)) ⁻¹' N) (((hk.comp measurable_fst).prodMk measurable_snd) hN) h0

/-- A function of the free element. -/
theorem Free.image {Y' : Type} [MeasurableSpace Y'] {μ : Measure Z} {f : Z → X} {g : Z → Y} {ν : Measure Y} [SFinite ν] (h : Free μ f g ν)
    (hf : Measurable f) (hg : Measurable g) {k : Y → Y'} (hk : Measurable k) : Free μ f (fun z => k (g z)) (ν.map k) := by
  refine (free_iff hf (hk.comp hg)).2 fun N hN h0 => ?_
  refine (free_iff hf hg).1 h ((fun p : X × Y => (p.1, k p.2)) ⁻¹' N) ((measurable_fst.prodMk (hk.comp measurable_snd)) hN) ?_
  filter_upwards [h0] with z hz
  have e : ν.map k (Prod.mk (f z) ⁻¹' N) = 0 := hz
  rw [Measure.map_apply hk (measurable_prodMk_left hN)] at e
  exact e
end general

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Paths along the ray, and all source numbers. -/
abbrev Info := (ℕ → CornerPath) × (List ℕ → ℝ)

def info (T : TreeSpace Ω) (x : Past Ω) : Info := (fun i => T.path (x.1 i), fun b => x.2.2 b 0)

theorem measurable_info (hT : IsDiskTree T) : Measurable (info T) :=
  (Measurable.of_eval fun i => hT.2.2.1.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    (Measurable.of_eval fun b => measurable_mark b 0)

theorem info_put (V : ℕ → Ω) (y : LoopDisk) (m : Marks) (b : List ℕ) (k : ℕ) (t : ℝ) :
    info T (V, y, put m (b, k + 1) t) = info T (V, y, m) :=
  Prod.ext rfl (funext fun c => put_ne m t (by simp))

/-- What is known before the node at depth `d`. -/
abbrev known (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) (z : Z) : Info := info T (past Φ a ω0 d z)

theorem measurable_known {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) (d : ℕ) : Measurable (known Φ a ω0 d) :=
  (measurable_info h.1).comp (measurable_past h a ω0 d)

theorem known_succ (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) (z : Z) :
    known Φ a ω0 (d + 1) z = (Function.update (known Φ a ω0 d z).1 d (T.path (Φ.node z (a.take d))), (known Φ a ω0 d z).2) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i = d
  · subst hi; simp [known, info, past]
  · have : i ≤ d ↔ i < d := by omega
    simp [known, info, past, Function.update_of_ne hi, this]

/-- The root. -/
theorem disk_zero {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) :
    Free Φ.law (known Φ a ω0 0) (fun z => T.disk (Φ.node z (a.take 0))) unitLaw := by
  have hu := unit_prob h.1
  have hd : Measurable fun z => T.disk (Φ.node z []) := h.1.2.1.comp (h.2.2.2.2.1 _)
  have hm := h.2.2.2.2.2.1
  have hl := h.2.2.2.2.2.2.1
  change _ = unitLaw.prod marksLaw at hl
  have h1 : Φ.law.map Φ.marks = marksLaw := by
    have := congrArg Measure.snd hl
    rwa [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd (hd.prodMk hm)] at this
  have h2 : Free Φ.law Φ.marks (fun z => T.disk (Φ.node z [])) unitLaw := by
    unfold Free
    rw [h1, ← Measure.prod_swap, ← hl, Measure.map_map measurable_swap (hd.prodMk hm)]
    exact Measure.AbsolutelyContinuous.rfl
  have hk : Measurable fun m : Marks => ((fun _ => T.path ω0, fun b => m b 0) : Info) :=
    measurable_const.prodMk (Measurable.of_eval fun b => (measurable_pi_apply 0).comp (measurable_pi_apply b))
  have h3 := h2.less hm hd hk
  have e : known Φ a ω0 0 = fun z => ((fun _ => T.path ω0, fun b => Φ.marks z b 0) : Info) := by
    funext z; simp [known, info, past]
  rw [e]; exact h3

/-- From the disk to the disk and the target: the target reads a number which no ancestor has read. -/
theorem ask_step {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {d : ℕ} (hd : d ≤ a.length)
    (h1 : Free Φ.law (known Φ a ω0 d) (fun z => T.disk (Φ.node z (a.take d))) unitLaw) :
    Free Φ.law (known Φ a ω0 d) (fun z => ask T (Φ.node z (a.take d))) (unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hT := h.1
  have hu := unit_prob hT
  have hn := h.2.2.2.2.1
  have hk := measurable_ask hT
  have hac : ∀ j < d, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law := fun j _ => node_law h _
  have hI := measurable_info hT
  refine (free_iff (measurable_known h a ω0 d) (hk.comp (hn _))).2 fun N hN h0 => ?_
  have hN' : MeasurableSet {q : (Info × LoopDisk) × ℝ | (q.1.1, (q.1.2, q.2)) ∈ N} :=
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) hN
  let Bad : Set (Info × LoopDisk) := {q | (volume.restrict (Ioo (0 : ℝ) 1)) {u | (q.1, (q.2, u)) ∈ N} ≠ 0}
  have hBad : MeasurableSet Bad := (measurable_measure_prodMk_left hN' (measurableSet_singleton 0)).compl
  have h2 : ∀ᵐ z ∂Φ.law, (known Φ a ω0 d z, T.disk (Φ.node z (a.take d))) ∉ Bad := by
    refine (free_iff (measurable_known h a ω0 d) (hT.2.1.comp (hn _))).1 h1 Bad hBad ?_
    filter_upwards [h0] with z hz
    exact ae_iff.1 ((Measure.measure_prod_null (measurable_prodMk_left hN)).1 hz)
  let S : List Line → Set (Past Ω) := fun l => {x | (info T x, diskOf T a (ofList l) d x) ∉ Bad ∧ (frame T (ofList l) x.1 d).2 ≠ 0 ∧
    (askOf T a (ofList l) d x).2 ∈ Ioo (0 : ℝ) 1 ∧ (info T x, askOf T a (ofList l) d x) ∈ N}
  have hSm : ∀ l, MeasurableSet (S l) := fun l => by
    have m1 := measurable_askOf hT a (ofList l) d
    exact ((hI.prodMk (measurable_diskOf hT a (ofList l) d)) hBad).compl.inter
      (((((measurable_frame hT (ofList l) d).comp measurable_fst).snd) (measurableSet_singleton 0)).compl.inter
        ((m1.snd measurableSet_Ioo).inter ((hI.prodMk m1) hN)))
  have hS0 : ∀ l, NullFor ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1) (S l) := fun l V y m => by
    set e : List ℕ × ℕ := ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1) with he
    have hy : ∀ t, diskOf T a (ofList l) d (V, y, put m e t) = diskOf T a (ofList l) d (V, y, m) :=
      diskOf_put T a (ofList l) d (fun _ h => absurd (congrArg Prod.snd h) (by simp [he])) V y m
    have hi : ∀ t, info T (V, y, put m e t) = info T (V, y, m) := fun t => info_put V y m _ _ t
    by_cases hb : (info T (V, y, m), diskOf T a (ofList l) d (V, y, m)) ∈ Bad ∨ (frame T (ofList l) V d).2 = 0
    · have : {t | (V, y, put m e t) ∈ S l} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨g1, g2, -⟩
        rw [hy, hi] at g1
        exact hb.elim g1 g2
      rw [this, measure_empty]
    · rw [not_or] at hb
      have h2 : (volume : Measure ℝ) ({u | (info T (V, y, m), (diskOf T a (ofList l) d (V, y, m), u)) ∈ N} ∩ Ioo 0 1) = 0 := by
        have := not_not.1 hb.1
        have hs : MeasurableSet {u : ℝ | (info T (V, y, m), (diskOf T a (ofList l) d (V, y, m), u)) ∈ N} :=
          measurable_prodMk_left (measurable_prodMk_left hN)
        change (volume.restrict (Ioo (0 : ℝ) 1)) {u : ℝ | (info T (V, y, m), (diskOf T a (ofList l) d (V, y, m), u)) ∈ N} = 0 at this
        rwa [Measure.restrict_apply hs] at this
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
      rw [hi] at g4
      exact ⟨g4, g3⟩
  have h3 : ∀ᵐ z ∂Φ.law, ∀ l : List Line, (∀ j < d, ¬ Reads a (ofList l) j ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1)) →
      Follows Φ a ω0 (ofList l) d z → past Φ a ω0 d z ∉ S l := by
    rw [ae_all_iff]; intro l
    by_cases hr : ∀ j < d, ¬ Reads a (ofList l) j ((ofList l d).2.2.1, (ofList l d).2.2.2 + 1)
    · filter_upwards [unread_null h a ω0 (ofList l) d hd hac hr _ (hSm l) (hS0 l)] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hr
  filter_upwards [h2, h3, ray_ae h a d hac] with z h4 h5 ⟨h6, h7, h8⟩ hzN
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

/-- The law clause of a fan for sets which are not products. -/
theorem draw_null {X : Type} [MeasurableSpace X] {μ : Measure Z} [IsFiniteMeasure μ] {f : Z → X} {g : Z → Ω} (hf : Measurable f) (hg : Measurable g)
    (K : Kernel Z Ω) [IsMarkovKernel K]
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → μ (f ⁻¹' A ∩ g ⁻¹' B) = ∫⁻ z in f ⁻¹' A, K z B ∂μ) {Q : Set (X × Ω)}
    (hQ : MeasurableSet Q) (h0 : ∀ᵐ z ∂μ, K z {ω | (f z, ω) ∈ Q} = 0) : ∀ᵐ z ∂μ, (f z, g z) ∉ Q := by
  have hF : Measurable fun p : Z × Ω => (f p.1, p.2) := (hf.comp measurable_fst).prodMk measurable_snd
  have e : μ.map (fun z => (f z, g z)) = (μ.compProd K).map fun p => (f p.1, p.2) := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hf.prodMk hg) (hA.prod hB), Measure.map_apply hF (hA.prod hB)]
    have : (fun p : Z × Ω => (f p.1, p.2)) ⁻¹' A ×ˢ B = (f ⁻¹' A) ×ˢ B := rfl
    rw [this, Measure.compProd_apply_prod (hf hA) hB]
    exact h A B hA hB
  suffices key : μ ((fun z => (f z, g z)) ⁻¹' Q) = 0 from measure_eq_zero_iff_ae_notMem.1 key
  rw [← Measure.map_apply (hf.prodMk hg) hQ, e, Measure.map_apply hF hQ, Measure.compProd_apply (hF hQ)]
  rw [lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hF hQ))]
  exact h0

/-- From disk and target to the whole sample. -/
theorem node_step {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {d : ℕ} (hd : d ≤ a.length)
    (h1 : Free Φ.law (known Φ a ω0 d) (fun z => ask T (Φ.node z (a.take d))) (unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1)))) :
    Free Φ.law (known Φ a ω0 d) (fun z => Φ.node z (a.take d)) T.law := by
  have hf := h
  have hu := unit_prob h.1
  obtain ⟨hT, hfree, -, hp, hn, -, -, -, -, κ, hκ, hlaw⟩ := h
  have hpT := hT.1
  have hmk : IsMarkovKernel κ := hκ.1
  have hk := measurable_ask hT
  have hJ := measurable_known hf a ω0 d
  refine (free_iff hJ (hn _)).2 fun Q hQ h0 => ?_
  have hQ' : MeasurableSet {p : (Info × (LoopDisk × ℝ)) × Ω | (p.1.1, p.2) ∈ Q} := (measurable_fst.fst.prodMk measurable_snd) hQ
  let R : Set (Info × (LoopDisk × ℝ)) := {p | κ p.2 {ω | (p.1, ω) ∈ Q} ≠ 0}
  have hR : MeasurableSet R := by
    have : Measurable fun p : Info × (LoopDisk × ℝ) => (κ.comap _ measurable_snd) p (Prod.mk p ⁻¹' {p | (p.1.1, p.2) ∈ Q}) :=
      Kernel.measurable_kernel_prodMk_left hQ'
    exact (this (measurableSet_singleton 0)).compl
  have h2 : ∀ᵐ z ∂Φ.law, (known Φ a ω0 d z, ask T (Φ.node z (a.take d))) ∉ R := by
    refine (free_iff hJ (hk.comp (hn _))).1 h1 R hR ?_
    filter_upwards [h0] with z hz
    have h3 := redraw_ae hT hκ (P := fun ω => (known Φ a ω0 d z, ω) ∉ Q) (measure_eq_zero_iff_ae_notMem.1 hz)
    rw [hfree] at h3
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h3] with q hq
    exact fun hc => hc (measure_eq_zero_iff_ae_notMem.2 hq)
  refine draw_null hJ (hn _) (κ.comap _ (hk.comp (hn (a.take d)))) (fun A B hA hB => ?_) hQ ?_
  · exact ray_law hf a ω0 hlaw hd (measurable_info hT hA) hB
  · filter_upwards [h2] with z hz using not_not.1 hz

theorem piece_law (hT : IsDiskTree T) (n : ℕ) :
    T.law.map (fun ω => (T.path ω, T.disk (T.shift n ω))) = (uniformSplitLaw 1).prod unitLaw := by
  have hpT := hT.1
  have hs : Measurable fun ω => fun n => T.shift n ω := Measurable.of_eval hT.2.2.2.1
  have hu : IsProbabilityMeasure (uniformSplitLaw 1) := by
    rw [← (P488.path_law hT).map_eq]; exact (Measure.isProbabilityMeasure_map_iff hT.2.2.1.aemeasurable).2 hpT
  have hk : Measurable fun f : ℕ → Ω => T.disk (f n) := hT.2.1.comp (measurable_pi_apply n)
  have e := congrArg (fun μ => μ.map (Prod.map id fun f : ℕ → Ω => T.disk (f n))) hT.2.2.2.2.2.2.1
  rw [Measure.map_map (measurable_id.prodMap hk) (hT.2.2.1.prodMk hs), ← Measure.map_prod_map _ _ measurable_id hk, Measure.map_id] at e
  have h2 : (Measure.infinitePi fun _ : ℕ => T.law).map (fun f => T.disk (f n)) = unitLaw := by
    have h3 := (measurePreserving_eval_infinitePi (fun _ : ℕ => T.law) n).map_eq
    have h4 := hT.2.2.2.2.2.1
    rw [← h3, Measure.map_map hT.2.1 (measurable_pi_apply n)] at h4
    exact h4
  rw [h2] at e
  exact e

/-- From the sample at one node to the disk of the next: the pieces are independent of the path. -/
theorem disk_step {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {d : ℕ} (hd : d < a.length)
    (h1 : Free Φ.law (known Φ a ω0 d) (fun z => Φ.node z (a.take d)) T.law) :
    Free Φ.law (known Φ a ω0 (d + 1)) (fun z => T.disk (Φ.node z (a.take (d + 1)))) unitLaw := by
  have hT := h.1
  have hpT := hT.1
  have hu := unit_prob hT
  have hn := h.2.2.2.2.1
  refine (free_iff (measurable_known h a ω0 (d + 1)) (hT.2.1.comp (hn _))).2 fun N hN h0 => ?_
  let up : Info × CornerPath → Info := fun p => (Function.update p.1.1 d p.2, p.1.2)
  have hup : Measurable up :=
    ((measurable_update (X := CornerPath) d).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  let tw : Bool → ℝ → LoopDisk → LoopDisk := fun f t y => if f then turn t y else y
  have htw : ∀ f, Measurable fun p : ℝ × LoopDisk => tw f p.1 p.2 := fun f => by
    cases f
    · exact measurable_snd
    · exact measurable_turn2
  have htl : ∀ f t, unitLaw.map (tw f t) = unitLaw := fun f t => by
    cases f
    · exact Measure.map_id
    · exact P651.turn_law t
  let b := a.take (d + 1)
  let W : Bool → Set (Info × (CornerPath × LoopDisk)) := fun f => {p | unitLaw {y | (up (p.1, p.2.1), y) ∈ N} = 0 ∧
    (up (p.1, p.2.1), tw f (p.1.2 b) p.2.2) ∈ N}
  have hW : ∀ f, MeasurableSet (W f) := fun f => by
    have m1 : Measurable fun p : Info × (CornerPath × LoopDisk) => up (p.1, p.2.1) := hup.comp (measurable_fst.prodMk measurable_snd.fst)
    have m2 : Measurable fun p : Info × (CornerPath × LoopDisk) => tw f (p.1.2 b) p.2.2 :=
      (htw f).comp (g := fun p : ℝ × LoopDisk => tw f p.1 p.2) (f := fun p : Info × (CornerPath × LoopDisk) => (p.1.2 b, p.2.2))
        (((measurable_pi_apply b).comp measurable_fst.snd).prodMk measurable_snd.snd)
    exact (((measurable_measure_prodMk_left hN).comp m1) (measurableSet_singleton 0)).inter ((m1.prodMk m2) hN)
  have hr : ∀ n, Measurable fun ω => (T.path ω, T.disk (T.shift n ω)) := fun n => hT.2.2.1.prodMk (hT.2.1.comp (hT.2.2.2.1 n))
  have hQ0 : ∀ f n (i : Info), T.law {ω | (i, (T.path ω, T.disk (T.shift n ω))) ∈ W f} = 0 := fun f n i => by
    have hs : MeasurableSet (Prod.mk i ⁻¹' W f) := measurable_prodMk_left (hW f)
    have e : (T.law.map fun ω => (T.path ω, T.disk (T.shift n ω))) (Prod.mk i ⁻¹' W f) = 0 := by
      rw [piece_law hT n, Measure.measure_prod_null hs]
      refine Filter.Eventually.of_forall fun v => ?_
      by_cases hv : unitLaw {y | (up (i, v), y) ∈ N} = 0
      · have m3 : Measurable (tw f (i.2 b)) := (htw f).comp (measurable_prodMk_left (x := i.2 b))
        change unitLaw (Prod.mk (up (i, v)) ⁻¹' N) = 0 at hv
        rw [← htl f (i.2 b), Measure.map_apply m3 (measurable_prodMk_left hN)] at hv
        exact measure_mono_null (fun y hy => hy.2) hv
      · have : Prod.mk v ⁻¹' (Prod.mk i ⁻¹' W f) = ∅ := by
          ext y; simp only [mem_empty_iff_false, iff_false]; exact fun hy => hv hy.1
        change unitLaw _ = 0
        rw [this, measure_empty]
    rwa [Measure.map_apply (hr n) hs] at e
  have h2 : ∀ᵐ z ∂Φ.law, ∀ q : Bool × ℕ,
      (known Φ a ω0 d z, (T.path (Φ.node z (a.take d)), T.disk (T.shift q.2 (Φ.node z (a.take d))))) ∉ W q.1 := by
    rw [ae_all_iff]; rintro ⟨f, n⟩
    exact (free_iff (measurable_known h a ω0 d) (hn _)).1 h1 ((fun p : Info × Ω => (p.1, (T.path p.2, T.disk (T.shift n p.2)))) ⁻¹' W f)
      ((measurable_fst.prodMk ((hr n).comp measurable_snd)) (hW f)) (Filter.Eventually.of_forall fun z => hQ0 f n _)
  filter_upwards [h0, h2, h.2.2.2.2.2.2.2.1] with z h3 h4 h5 hzN
  have h6 := h5 (a.take d) (a.getD d 0)
  rw [← take_step hd] at h6
  change (_, T.disk (Φ.node z (a.take (d + 1)))) ∈ N at hzN
  rw [h6] at hzN
  rw [known_succ] at h3 hzN
  unfold FanSpace.given at hzN
  rw [← take_step hd] at hzN
  dsimp only at hzN
  split_ifs at hzN with hfr
  · exact h4 (true, _) ⟨h3, hzN⟩
  · exact h4 (false, _) ⟨h3, hzN⟩

/-- **The sample at every depth of a ray is free given the paths before and all source numbers.** -/
theorem node_free {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) :
    ∀ d ≤ a.length, Free Φ.law (known Φ a ω0 d) (fun z => Φ.node z (a.take d)) T.law
  | 0, hd => node_step h a ω0 hd (ask_step h a ω0 hd (disk_zero h a ω0))
  | d + 1, hd => node_step h a ω0 hd (ask_step h a ω0 hd (disk_step h a ω0 hd (node_free h a ω0 d (by omega))))

/-- Paths and source numbers at the strict ancestors. -/
def overOf (a : List ℕ) (i : Info) : (Fin a.length → CornerPath) × (Fin a.length → ℝ) := (fun k => i.1 k, fun k => i.2 (a.take k))

theorem measurable_over (a : List ℕ) : Measurable (overOf a) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

theorem over_known (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (z : Z) :
    overOf a (known Φ a ω0 a.length z) = (fun i : Fin a.length => Φ.path z (a.take i), fun i : Fin a.length => Φ.marks z (a.take i) 0) := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp [overOf, known, info, past, FanSpace.path]

/-- The source number at the address itself is read by no ancestor. -/
theorem source_free {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) :
    Free Φ.law (fun z => overOf a (known Φ a ω0 a.length z)) (fun z => Φ.marks z a 0) I01.seedLaw := by
  have hT := h.1
  have hac : ∀ j < a.length, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law := fun j _ => node_law h _
  have hI : Measurable fun x : Past Ω => overOf a (info T x) := (measurable_over a).comp (measurable_info hT)
  have hm : Measurable fun z => Φ.marks z a 0 := (measurable_mark (Ω := Ω) a 0).comp (measurable_past h a ω0 a.length)
  refine (free_iff ((measurable_over a).comp (measurable_known h a ω0 _)) hm).2 fun N hN h0 => ?_
  let S : Set (Past Ω) := {x | I01.seedLaw {t | (overOf a (info T x), t) ∈ N} = 0 ∧ (overOf a (info T x), x.2.2 a 0) ∈ N}
  have hS : MeasurableSet S :=
    (((measurable_measure_prodMk_left hN).comp hI) (measurableSet_singleton 0)).inter ((hI.prodMk (measurable_mark a 0)) hN)
  have hlen : ∀ j < a.length, a.take j ≠ a := fun j hj he => by
    have := congrArg List.length he
    rw [List.length_take] at this; omega
  have hS0 : NullFor (a, 0) S := fun V y m => by
    have hi : ∀ t, overOf a (info T (V, y, put m (a, 0) t)) = overOf a (info T (V, y, m)) := fun t =>
      Prod.ext rfl (funext fun k => put_ne m t fun he => hlen k k.2 (congrArg Prod.fst he))
    by_cases hb : I01.seedLaw {t | (overOf a (info T (V, y, m)), t) ∈ N} = 0
    · refine measure_mono_null (fun t ht => ?_) hb
      have := ht.2
      rw [hi] at this
      change (_, put m (a, 0) t a 0) ∈ N at this
      rwa [put_same m (a, 0) t] at this
    · have : {t | (V, y, put m (a, 0) t) ∈ S} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ht
        have := ht.1
        rw [hi] at this
        exact hb this
      rw [this, measure_empty]
  have h3 : ∀ᵐ z ∂Φ.law, ∀ l : List Line, Follows Φ a ω0 (ofList l) a.length z → past Φ a ω0 a.length z ∉ S := by
    rw [ae_all_iff]; intro l
    refine unread_null h a ω0 (ofList l) a.length le_rfl hac (fun j hj hr => ?_) _ hS hS0
    rcases hr with hr | ⟨-, hr⟩
    · exact absurd (congrArg Prod.snd hr) (by simp)
    · exact hlen j hj (congrArg Prod.fst hr).symm
  filter_upwards [h0, h3, ray_ae h a a.length hac] with z h4 h5 ⟨h6, h7, h8⟩ hzN
  obtain ⟨l, hl⟩ := exists_list (scriptOf Φ a z) a.length
  refine h5 l (fun j hj => ?_) ⟨h4, hzN⟩
  rw [script_ask h.2.2.1 le_rfl h6 h7 h8 ω0 hj.le hj.le]
  exact (askOf_script T a j (fun i hi => hl i (by omega)) _).symm

/-- `P1645.FanChain` holds; that the fan starts with a birth is not used. -/
theorem fanChain : P1645.FanChain := by
  intro Ω Z _ _ T Φ h _ a
  have hT := h.1
  have hp := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have hJ := measurable_known h a ω0 a.length
  have hn := h.2.2.2.2.1 (a.take a.length)
  have h1 := source_free h a ω0
  have h2 := ((node_free h a ω0 a.length le_rfl).image hJ hn hT.2.2.1).less (k := fun i : Info => (overOf a i, i.2 a)) hJ (hT.2.2.1.comp hn)
    ((measurable_over a).prodMk ((measurable_pi_apply a).comp measurable_snd))
  rw [(P488.path_law hT).map_eq] at h2
  unfold Free at h1 h2
  simp only [over_known, List.take_length] at h1 h2
  exact ⟨h1, h2⟩

end CriticalFK.P1678
