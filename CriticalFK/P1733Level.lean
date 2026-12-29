import CriticalFK.P1733Ask
import CriticalFK.P1733Pieces

/-! P1733: induction over the depth: the samples of one depth together are free given the paths before and all source numbers. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1733
open S48 S07 P660 P1678

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem measurable_disks {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (d : ℕ) : Measurable fun z (b : lev F d) => T.disk (Φ.node z b) :=
  Measurable.of_eval fun _ => h.1.2.1.comp (h.2.2.2.2.1 _)

/-- From disks and targets of one depth to the whole samples. -/
theorem node_all {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (ω0 : Ω) (d : ℕ)
    (h1 : Free Φ.law (kno Φ F ω0 d) (fun z => asks T (nodes Φ F d z)) (Measure.pi fun _ => unitLaw.prod U01)) :
    Free Φ.law (kno Φ F ω0 d) (nodes Φ F d) (Measure.pi fun _ => T.law) := by
  have hT := h.1
  have hpT := hT.1
  have hp := h.2.2.2.1
  have hu := unit_prob hT
  obtain ⟨κ, hmk, hκ, hlaw⟩ := level_law h F ω0
  have mk := measurable_kno h F ω0 d
  have mn := measurable_nodes h F d
  have ma := (measurable_asks hT (ι := lev F d)).comp mn
  have e0 : (unitLaw.prod U01).bind κ = T.law := by
    have h2 := congrArg Measure.snd hκ.2
    rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (show Measurable fun ω => (ask T ω, ω) from (measurable_ask hT).prodMk measurable_id)] at h2
    rw [← show T.law.map (ask T) = unitLaw.prod U01 from h.2.1]
    exact h2.symm.trans Measure.map_id
  have e1 := many_bind (ι := lev F d) κ (unitLaw.prod U01)
  rw [e0] at e1
  refine (free_iff mk mn).2 fun Q hQ h0 => ?_
  let R : Set (Info' × (lev F d → LoopDisk × ℝ)) := {p | many κ (lev F d) p.2 {w | (p.1, w) ∈ Q} ≠ 0}
  have hR : MeasurableSet R := by
    have hQ' : MeasurableSet {p : (Info' × (lev F d → LoopDisk × ℝ)) × (lev F d → Ω) | (p.1.1, p.2) ∈ Q} := (measurable_fst.fst.prodMk measurable_snd) hQ
    have : Measurable fun p : Info' × (lev F d → LoopDisk × ℝ) => ((many κ (lev F d)).comap _ measurable_snd) p (Prod.mk p ⁻¹' {p | (p.1.1, p.2) ∈ Q}) :=
      Kernel.measurable_kernel_prodMk_left hQ'
    exact (this (measurableSet_singleton 0)).compl
  have h2 : ∀ᵐ z ∂Φ.law, (kno Φ F ω0 d z, asks T (nodes Φ F d z)) ∉ R := by
    refine (free_iff mk ma).1 h1 R hR ?_
    filter_upwards [h0] with z hz
    have ms : MeasurableSet {w | (kno Φ F ω0 d z, w) ∈ Q} := measurable_prodMk_left hQ
    rw [← e1, Measure.bind_apply ms (Kernel.aemeasurable _), lintegral_eq_zero_iff (Kernel.measurable_coe _ ms)] at hz
    exact ae_iff.1 hz
  refine draw_null mk mn ((many κ (lev F d)).comap _ ma) (fun A B hA hB => hlaw d (infoF T ⁻¹' A) B (measurable_infoF hT hA) hB) hQ ?_
  filter_upwards [h2] with z hz using not_not.1 hz

/-- Put the paths of the depth `d`. -/
def upP (F : Finset (List ℕ)) (d : ℕ) (p : Info' × (lev F d → CornerPath)) : Info' :=
  (fun b => if hb : b ∈ lev F d then p.2 ⟨b, hb⟩ else p.1.1 b, p.1.2)

theorem measurable_upP (F : Finset (List ℕ)) (d : ℕ) : Measurable (upP F d) := by
  refine (Measurable.of_eval fun b => ?_).prodMk measurable_fst.snd
  by_cases hb : b ∈ lev F d
  · simp only [hb, dite_true]; exact (measurable_pi_apply _).comp measurable_snd
  · simp only [hb, dite_false]; exact (measurable_pi_apply _).comp measurable_fst.fst

/-- The paths of one depth. -/
def paths (Φ : FanSpace T Z) (F : Finset (List ℕ)) (d : ℕ) (z : Z) : lev F d → CornerPath := fun b => Φ.path z b

theorem kno_succ (Φ : FanSpace T Z) (F : Finset (List ℕ)) (ω0 : Ω) (d : ℕ) (z : Z) : kno Φ F ω0 (d + 1) z = upP F d (kno Φ F ω0 d z, paths Φ F d z) := by
  refine Prod.ext (funext fun b => ?_) rfl
  change T.path _ = _
  by_cases hb : b ∈ lev F d
  · have hb' := mem_lev.1 hb
    rw [allP_eq Φ ω0 z hb'.1 (by omega)]
    simp only [upP, hb, dite_true]; rfl
  · have : (b ∈ F ∧ b.length < d + 1) ↔ (b ∈ F ∧ b.length < d) := by
      refine and_congr_right fun hb1 => ?_
      have : b.length ≠ d := fun hl => hb (mem_lev.2 ⟨hb1, hl⟩)
      omega
    simp only [upP, hb, dite_false, allP, this]; rfl

/-- The root. -/
theorem disks_zero {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (ω0 : Ω) :
    Free Φ.law (kno Φ F ω0 0) (fun z (b : lev F 0) => T.disk (Φ.node z b)) (Measure.pi fun _ => unitLaw) := by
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
  have hk : Measurable fun m : Marks => ((fun _ => T.path ω0, fun b => m b 0) : Info') :=
    measurable_const.prodMk (Measurable.of_eval fun b => (measurable_pi_apply 0).comp (measurable_pi_apply b))
  have h3 := (h2.less hm hd hk).image (hk.comp hm) hd (k := fun y (_ : lev F 0) => y) (Measurable.of_eval fun _ => measurable_id)
  have nil : ∀ b : lev F 0, (b : List ℕ) = [] := fun b => List.length_eq_zero_iff.1 (mem_lev.1 b.2).2
  have e : kno Φ F ω0 0 = fun z => ((fun _ => T.path ω0, fun b => Φ.marks z b 0) : Info') := by
    funext z; simp [kno, infoF, allP]
  have e2 : (fun z (b : lev F 0) => T.disk (Φ.node z b)) = fun z (_ : lev F 0) => T.disk (Φ.node z []) := by funext z b; rw [nil b]
  have e3 : unitLaw.map (fun y (_ : lev F 0) => y) = Measure.pi fun _ => unitLaw := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (show Measurable fun (y : LoopDisk) (_ : lev F 0) => y from Measurable.of_eval fun _ => measurable_id) (.univ_pi hs)]
    have sub : Subsingleton (lev F 0) := ⟨fun b c => Subtype.ext ((nil b).trans (nil c).symm)⟩
    rcases isEmpty_or_nonempty (lev F 0) with he | ⟨⟨b⟩⟩
    · have e4 : (fun (y : LoopDisk) (_ : lev F 0) => y) ⁻¹' Set.pi univ s = univ := eq_univ_of_forall fun y b _ => (he.false b).elim
      rw [e4, measure_univ, Fintype.prod_empty]
    · rw [Fintype.prod_subsingleton _ b]
      congr 1
      ext y
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
      exact ⟨fun h => h b, fun h c => by rwa [Subsingleton.elim c b]⟩
  rw [e, e2, ← e3]; exact h3

/-- From the samples of one depth to the disks of the next. -/
theorem disks_next {Φ : FanSpace T Z} (h : IsFan Φ) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) (d : ℕ)
    (h1 : Free Φ.law (kno Φ F ω0 d) (nodes Φ F d) (Measure.pi fun _ => T.law)) :
    Free Φ.law (kno Φ F ω0 (d + 1)) (fun z (b : lev F (d + 1)) => T.disk (Φ.node z b)) (Measure.pi fun _ => unitLaw) := by
  have hT := h.1
  have hpT := hT.1
  have hu := unit_prob hT
  have hs := split_prob hT
  have mk := measurable_kno h F ω0 d
  have mn := measurable_nodes h F d
  refine (free_iff (measurable_kno h F ω0 (d + 1)) (measurable_disks h F (d + 1))).2 fun N hN h0 => ?_
  have hlen : ∀ b : lev F (d + 1), d < (b : List ℕ).length := fun b => by have := (mem_lev.1 b.2).2; omega
  let p : lev F (d + 1) → lev F d := fun b => ⟨(b : List ℕ).take d, mem_lev.2 ⟨hF b (mem_lev.1 b.2).1 d, len_take (hlen b)⟩⟩
  have hstep : ∀ b : lev F (d + 1), (b : List ℕ) = (p b : List ℕ) ++ [(b : List ℕ).getD d 0] := fun b => by
    change (b : List ℕ) = (b : List ℕ).take d ++ _
    rw [← take_step (hlen b)]
    exact (List.take_of_length_le (mem_lev.1 b.2).2.le).symm
  let tw : Bool → ℝ → LoopDisk → LoopDisk := fun f t y => if f then turn t y else y
  have htw : ∀ f, Measurable fun p : ℝ × LoopDisk => tw f p.1 p.2 := fun f => by
    cases f
    · exact measurable_snd
    · exact measurable_turn2
  have htl : ∀ f t, unitLaw.map (tw f t) = unitLaw := fun f t => by
    cases f
    · exact Measure.map_id
    · exact P651.turn_law t
  let tws : (lev F (d + 1) → Bool) → (List ℕ → ℝ) × (lev F (d + 1) → LoopDisk) → lev F (d + 1) → LoopDisk := fun f q b => tw (f b) (q.1 b) (q.2 b)
  have mtws : ∀ f, Measurable (tws f) := fun f => Measurable.of_eval fun b =>
    (htw (f b)).comp (g := fun p : ℝ × LoopDisk => tw (f b) p.1 p.2) (f := fun q : (List ℕ → ℝ) × (lev F (d + 1) → LoopDisk) => (q.1 b, q.2 b)) (((measurable_pi_apply (b : List ℕ)).comp measurable_fst).prodMk ((measurable_pi_apply b).comp measurable_snd))
  have ltws : ∀ f t, (Measure.pi fun _ : lev F (d + 1) => unitLaw).map (fun y => tws f (t, y)) = Measure.pi fun _ => unitLaw := fun f t => by
    have hsf : ∀ b : lev F (d + 1), SigmaFinite (unitLaw.map (tw (f b) (t b))) := fun b => by rw [htl]; infer_instance
    have := Measure.pi_map_pi (μ := fun _ : lev F (d + 1) => unitLaw) (f := fun b => tw (f b) (t b))
      fun b => ((htw (f b)).comp (measurable_prodMk_left (x := t b))).aemeasurable
    simp only [htl] at this
    exact this
  let W : (lev F (d + 1) → Bool) → Set (Info' × ((lev F d → CornerPath) × (lev F (d + 1) → LoopDisk))) := fun f =>
    {q | (Measure.pi fun _ : lev F (d + 1) => unitLaw) {y | (upP F d (q.1, q.2.1), y) ∈ N} = 0 ∧ (upP F d (q.1, q.2.1), tws f (q.1.2, q.2.2)) ∈ N}
  have hW : ∀ f, MeasurableSet (W f) := fun f => by
    have m1 : Measurable fun q : Info' × ((lev F d → CornerPath) × (lev F (d + 1) → LoopDisk)) => upP F d (q.1, q.2.1) :=
      (measurable_upP F d).comp (measurable_fst.prodMk measurable_snd.fst)
    exact (((measurable_measure_prodMk_left hN).comp m1) (measurableSet_singleton 0)).inter
      ((m1.prodMk ((mtws f).comp (measurable_fst.snd.prodMk measurable_snd.snd))) hN)
  let rd : (lev F (d + 1) → ℕ) → (lev F d → Ω) → (lev F d → CornerPath) × (lev F (d + 1) → LoopDisk) := fun n w =>
    (fun i => T.path (w i), fun b => T.disk (T.shift (n b) (w (p b))))
  have mrd : ∀ n, Measurable (rd n) := fun n => (Measurable.of_eval fun i => hT.2.2.1.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun b => hT.2.1.comp ((hT.2.2.2.1 _).comp (measurable_pi_apply _)))
  have hW0 : ∀ f n, (∀ b c, p b = p c → n b = n c → b = c) → ∀ i : Info', (Measure.pi fun _ : lev F d => T.law) {w | (i, rd n w) ∈ W f} = 0 := fun f n hn i => by
    have ms : MeasurableSet (Prod.mk i ⁻¹' W f) := measurable_prodMk_left (hW f)
    have e : ((Measure.pi fun _ : lev F d => T.law).map (rd n)) (Prod.mk i ⁻¹' W f) = 0 := by
      rw [pieces_law hT p n hn, Measure.measure_prod_null ms]
      refine Filter.Eventually.of_forall fun v => ?_
      by_cases hv : (Measure.pi fun _ : lev F (d + 1) => unitLaw) {y | (upP F d (i, v), y) ∈ N} = 0
      · have m3 : Measurable fun y => tws f (i.2, y) := (mtws f).comp measurable_prodMk_left
        change (Measure.pi fun _ : lev F (d + 1) => unitLaw) (Prod.mk (upP F d (i, v)) ⁻¹' N) = 0 at hv
        rw [← ltws f i.2, Measure.map_apply m3 (measurable_prodMk_left hN)] at hv
        exact measure_mono_null (fun y hy => hy.2) hv
      · have : Prod.mk v ⁻¹' (Prod.mk i ⁻¹' W f) = ∅ := by
          ext y; simp only [mem_empty_iff_false, iff_false]; exact fun hy => hv hy.1
        change (Measure.pi fun _ : lev F (d + 1) => unitLaw) _ = 0
        rw [this, measure_empty]
    rwa [Measure.map_apply (mrd n) ms] at e
  have h2 : ∀ᵐ z ∂Φ.law, ∀ q : (lev F (d + 1) → Bool) × (lev F (d + 1) → ℕ), (∀ b c, p b = p c → q.2 b = q.2 c → b = c) →
      (kno Φ F ω0 d z, rd q.2 (nodes Φ F d z)) ∉ W q.1 := by
    rw [ae_all_iff]; rintro ⟨f, n⟩
    by_cases hn : ∀ b c, p b = p c → n b = n c → b = c
    · filter_upwards [(free_iff mk mn).1 h1 ((fun q : Info' × (lev F d → Ω) => (q.1, rd n q.2)) ⁻¹' W f)
        ((measurable_fst.prodMk ((mrd n).comp measurable_snd)) (hW f)) (Filter.Eventually.of_forall fun z => hW0 f n hn _)] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hn
  filter_upwards [h0, h2, fine_ae h] with z h3 h4 hz hzN
  let n : lev F (d + 1) → ℕ := fun b => bySize (Φ.path z (p b)) ((b : List ℕ).getD d 0)
  let f : lev F (d + 1) → Bool := fun b => decide (Φ.Fresh z b)
  have hn : ∀ b c, p b = p c → n b = n c → b = c := fun b c hp hbc => by
    simp only [n, hp] at hbc
    have e := hz.inj _ hbc
    exact Subtype.ext (by rw [hstep b, hstep c, hp, e])
  refine h4 (f, n) hn ?_
  rw [kno_succ] at h3 hzN
  refine ⟨h3, ?_⟩
  have e : (fun b : lev F (d + 1) => T.disk (Φ.node z b)) = tws f ((kno Φ F ω0 d z).2, (rd n (nodes Φ F d z)).2) := by
    funext b
    have h6 := hz.gives (p b) ((b : List ℕ).getD d 0)
    rw [← hstep b] at h6
    rw [h6]
    unfold FanSpace.given
    rw [← hstep b]
    dsimp only
    by_cases hf : Φ.Fresh z b
    · rw [ite_eq_left hf]; simp only [tws, tw, f, hf, decide_true, ite_true]; rfl
    · rw [ite_eq_right hf]; simp only [tws, tw, f, hf, decide_false, Bool.false_eq_true, ite_false]; rfl
  rw [e] at hzN
  exact hzN

/-- **All samples of one depth.** -/
theorem nodes_free {Φ : FanSpace T Z} (h : IsFan Φ) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) :
    ∀ d, Free Φ.law (kno Φ F ω0 d) (nodes Φ F d) (Measure.pi fun _ => T.law)
  | 0 => node_all h F ω0 0 (ask_all h hF ω0 0 (disks_zero h F ω0))
  | d + 1 => node_all h F ω0 (d + 1) (ask_all h hF ω0 (d + 1) (disks_next h hF ω0 d (nodes_free h hF ω0 d)))

theorem measurable_paths {Φ : FanSpace T Z} (h : IsFan Φ) (F : Finset (List ℕ)) (d : ℕ) : Measurable (paths Φ F d) :=
  Measurable.of_eval fun _ => h.1.2.2.1.comp (h.2.2.2.2.1 _)

/-- All paths of one depth. -/
theorem paths_free {Φ : FanSpace T Z} (h : IsFan Φ) {F : Finset (List ℕ)} (hF : Closed F) (ω0 : Ω) (d : ℕ) :
    Free Φ.law (kno Φ F ω0 d) (paths Φ F d) (Measure.pi fun _ => uniformSplitLaw 1) := by
  have hT := h.1
  have hpT := hT.1
  have hs := split_prob hT
  have h1 := (nodes_free h hF ω0 d).image (measurable_kno h F ω0 d) (measurable_nodes h F d) (k := fun w b => T.path (w b))
    (Measurable.of_eval fun b => hT.2.2.1.comp (measurable_pi_apply b))
  have hsf : ∀ _ : lev F d, SigmaFinite (T.law.map T.path) := fun b => by rw [(P488.path_law hT).map_eq]; infer_instance
  have e := Measure.pi_map_pi (μ := fun _ : lev F d => T.law) (f := fun _ => T.path) fun b => hT.2.2.1.aemeasurable
  simp only [(P488.path_law hT).map_eq] at e
  rw [e] at h1
  exact h1

end CriticalFK.P1733
