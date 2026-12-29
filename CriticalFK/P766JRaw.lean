import CriticalFK.P766JTotal
import CriticalFK.P766JP852Gap1
import CriticalFK.P766JP853
import CriticalFK.P766JP854Main
import CriticalFK.P766JP855Mobius
import CriticalFK.P766JP856
import CriticalFK.P766JP857Gap6
import CriticalFK.P766JP859
import CriticalFK.P474SampleLengths

/-! P766: **at every stable time of the path the raw split of the remaining disk is the value of the path** (`Gap9`). At a letter this is known from
the separation (`Contin`); the Markov property carries it to all words; from the words it passes to every stable time, because just after a time the raw
arcs do not drop (`raw_lower`) and the totals agree (`total_at`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.Raw
open CriticalFK.P470
open S05 S07 S11 S44
open P100 (state)
open F04 (positiveQuadrant)

variable {z : ℝ × ℝ}

/-- A raw split which is not zero is the split of the state, and the boundary measure of the state is good. -/
theorem rem_ne {d : MarkedD} {g : Geometry} {t : ℝ≥0} (ht : Survives (pinchRun 2 d g) t) (h : remSplit (pinchRun 2 d g) t ≠ 0) :
    FineD (state 2 d g (completeAt 2 d g t)).1.1 ∧ remSplit (pinchRun 2 d g) t = splitAt 2 d g (completeAt 2 d g t) := by
  rw [rem_run ht] at h ⊢
  unfold gs at h ⊢
  by_cases hf : FineD (state 2 d g (completeAt 2 d g t)).1.1
  · exact ⟨hf, ite_eq_left hf⟩
  · exact absurd (ite_eq_right hf) h

theorem total_ne {x : Split} (h : 0 < total x) : x ≠ 0 := fun e => by rw [e] at h; simp [total] at h

/-- **The limit from the right.** -/
theorem raw_limit {w : MarkedD × Fld dWin} (S : Smp z w) {t : ℝ≥0} (ht : Survives (ex w) t) (hT : total (remSplit (ex w) t) = total ((Ln w).val t))
    {tn : ℕ → ℝ≥0} (l1 : ∀ n, t ≤ tn n) (l2 : Tendsto tn atTop (𝓝 t)) (l3 : ∀ n, Survives (ex w) (tn n))
    (l4 : ∀ n, remSplit (ex w) (tn n) = (Ln w).val (tn n)) : remSplit (ex w) t = (Ln w).val t := by
  have hpos : ∀ s, Survives (ex w) s → (Ln w).val s ∈ positiveSplits := fun s hs => S.good.reg.2.2.2.1 s hs
  have tot : ∀ x : Split, x ∈ positiveSplits → 0 < total x := fun x hx => add_pos hx.1 hx.2
  obtain ⟨f0, e0⟩ := rem_ne (d := w.1) (g := gE w) ht (total_ne (hT ▸ tot _ (hpos t ht)))
  have fn : ∀ n, FineD (state 2 w.1 (gE w) (completeAt 2 w.1 (gE w) (tn n))).1.1 ∧ remSplit (ex w) (tn n) = splitAt 2 w.1 (gE w) (completeAt 2 w.1 (gE w) (tn n)) :=
    fun n => rem_ne (d := w.1) (g := gE w) (l3 n) (l4 n ▸ total_ne (tot _ (hpos _ (l3 n))))
  have hc := P104.completeAt_tendsto l2 l1 ht l3
  have hm : ∀ n, completeAt 2 w.1 (gE w) t ≤ completeAt 2 w.1 (gE w) (tn n) := fun n => P103.completeAt_mono 2 w.1 (gE w) (l1 n) (l3 n)
  have hr : Tendsto (fun n => (Ln w).val (tn n)) atTop (𝓝 ((Ln w).val t)) :=
    (continuousWithinAt_Ioi_iff_Ici.1 ((Ln w).2.isRightContinuous t)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨l2, Eventually.of_forall l1⟩)
  have key : ∀ i, sideValue (remSplit (ex w) t) i ≤ sideValue ((Ln w).val t) i := by
    intro i
    by_contra hlt
    obtain ⟨h, h1, h2⟩ := exists_between (not_le.1 hlt)
    have hv : 0 < sideValue ((Ln w).val t) i := by cases i; exacts [(hpos t ht).1, (hpos t ht).2]
    have e1 : remSplit (ex w) t = splitAt 2 w.1 (gE w) (completeAt 2 w.1 (gE w) t) := e0
    rw [e1] at h2
    obtain ⟨δ, hδ, k⟩ := raw_lower S.raw.marks S.raw.fin.gen f0 i (hv.trans h1) h2
    have hev : ∀ᶠ n in atTop, h ≤ sideValue ((Ln w).val (tn n)) i := by
      filter_upwards [hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))] with n hn
      rw [← l4 n, (fn n).2]
      exact (k _ (hm n) hn (fn n).1).le
    have hl := ge_of_tendsto (((P114.continuous_sideValue i).tendsto _).comp hr) hev
    exact absurd hl (not_le.2 h1)
  have a := key false
  have b := key true
  have c : (remSplit (ex w) t).1 + (remSplit (ex w) t).2 = ((Ln w).val t).1 + ((Ln w).val t).2 := hT
  change (remSplit (ex w) t).1 ≤ ((Ln w).val t).1 at a
  change (remSplit (ex w) t).2 ≤ ((Ln w).val t).2 at b
  exact Prod.ext (by linarith) (by linarith)

/-- **The raw split at a stable time is measurable.** -/
theorem aem_raw (H : Hyp) (T₀ : Typ z) {T : LengthPath → ℝ≥0∞} (mT : Measurable T) (hO : StableO T) (hU : UptoLaw z T)
    (hf : ∀ᵐ w ∂sL z, T (Ln w) < ⊤) : AEMeasurable (fun w => remSplit (ex w) (T (Ln w)).toNNReal) (sL z) := by
  have := J_prob T₀.pos
  have hfin : IsProbabilityMeasure (sL z) := by show IsProbabilityMeasure ((J 2 z).prod (levelLaw 0)); infer_instance
  obtain ⟨m, -⟩ := H.trans.2.2 z T₀.pos 0
  have hS := H.ae_smp T₀
  have hmg : ∀ᵐ w ∂sL z, P112.Marks (m.mk _ w).1 ∧ P106.Gen (m.mk _ w).2 := by
    filter_upwards [hS, m.ae_eq_mk] with w S e
    rw [← e]; exact ⟨S.raw.marks, S.raw.fin.gen⟩
  obtain ⟨P, hP⟩ := P474.rawSamples_version (sL z) (fun w => (m.mk _ w).1) (fun w => (m.mk _ w).2) m.measurable_mk.fst m.measurable_mk.snd hmg
  obtain ⟨F, hF, hFe⟩ := P.rawSplit_version 2 (sL z)
  have hL := H.aem_ln T₀
  refine (hF.comp_aemeasurable (aemeasurable_id.prodMk (mT.ennreal_toNNReal.comp_aemeasurable hL))).congr ?_
  filter_upwards [hS, m.ae_eq_mk, hP, hFe, P858.total_at H T₀ mT hO hU, hf] with w S e1 e2 e3 k hfw
  have ht : T (Ln w) = (T (Ln w)).toNNReal := (ENNReal.coe_toNNReal hfw.ne).symm
  show F w (T (Ln w)).toNNReal = _
  rw [e3, e2.1, e2.2, ← e1]
  show P475.rawSplit 2 w.1 (gE w) _ = _
  unfold P475.rawSplit
  by_cases hs : Survives (ex w) (T (Ln w)).toNNReal
  · obtain ⟨x, x1, -, x3⟩ := k _ ht hs
    have hp : 0 < total ((Ln w).val (T (Ln w)).toNNReal) := add_pos (S.good.reg.2.2.2.1 _ hs).1 (S.good.reg.2.2.2.1 _ hs).2
    rw [ite_eq_left (show ((T (Ln w)).toNNReal : ℝ≥0∞) < duration 2 w.1 (gE w) from hs)]
    exact (rem_ne (d := w.1) (g := gE w) hs (total_ne (by rw [show remSplit (pinchRun 2 w.1 (gE w)) _ = _ from x1, x3]; exact hp))).2.symm
  · rw [ite_eq_right (show ¬ ((T (Ln w)).toNNReal : ℝ≥0∞) < duration 2 w.1 (gE w) from hs)]
    exact (rem_dead (d := w.1) (g := gE w) hs).symm

/-! ### The words -/

section Words
variable (H : Hyp) {B : Set ℝ} (C : Cls B) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hn : u ∉ B) {s : ℝ} (hs : 0 < s)
include H C hu hn hs

theorem words (w : P470.Word) (hw : w ≠ []) : StrictLaw (s * u, s * (1 - u)) (wt w) ∧ ∀ᵐ x ∂sL (s * u, s * (1 - u)), wt w (Ln x) < ⊤ :=
  all_words H P852.Gap1_of P853.Gap2_of P854.Gap3_of P855.Gap4_of P856.Gap5_of P857.Gap6_of P859.Gap8_of C w hw u hu hn s hs

theorem times (T : LengthPath → ℝ≥0∞) (mT : Measurable T) (hO : StableO T) : UptoLaw (s * u, s * (1 - u)) T :=
  all_times H P852.Gap1_of P853.Gap2_of P854.Gap3_of P855.Gap4_of P856.Gap5_of P857.Gap6_of P859.Gap8_of C hu hn hs T mT hO

theorem word_aem (w : P470.Word) (hw : w ≠ []) : AEMeasurable (fun x => remSplit (ex x) (wt w (Ln x)).toNNReal) (sL (s * u, s * (1 - u))) :=
  aem_raw H (C.typ u hu hn s hs) (measurable_wt w) (wt_stable w).open (times H C hu hn hs _ (measurable_wt w) (wt_stable w).open)
    (words H C hu hn hs w hw).2

/-- One letter. -/
theorem raw_letter (a : Bool) (r : Frac) : RawAt (s * u, s * (1 - u)) (hit a (r.1 : ℝ)) := by
  have hT := C.typ u hu hn s hs
  filter_upwards [contin_of H _ a _ (frac_pos r).1 (frac_pos r).2 hT (C.cut hu hn hs a r)] with w ⟨k1, k2, _, _⟩ t ht hsv
  have e : eT a (r.1 : ℝ) w = t := by unfold eT; rw [ht, ENNReal.toNNReal_coe]
  have e2 : remSplit (ex w) t = ownSplit (cS a (r.1 : ℝ) w) := by
    have h1 : remSplit (ex w) t = gs (state 2 w.1 (gE w) (completeAt 2 w.1 (gE w) t)) := rem_run (d := w.1) (g := gE w) hsv
    rw [h1, ← e]; exact ite_eq_left k1.fineD
  rw [e2]
  have e3 : vE a (r.1 : ℝ) w = (Ln w).val t := by unfold vE; rw [e]
  rw [← e3]
  refine Prod.ext k2.1 ?_
  show ((cS a (r.1 : ℝ) w).1.1.2.2 : Measure ℂ).real univ - _ = _
  have h2 := k2.1
  have h3 := k2.2
  unfold total at h3
  change ((((cS a (r.1 : ℝ) w).1.1.2.2 : Measure ℂ) univ).toReal - (S04.arcMeasure ((cS a (r.1 : ℝ) w).1.1.2.2 : Measure ℂ) (cS a (r.1 : ℝ) w).1.2 (cS a (r.1 : ℝ) w).2 univ).toReal) = _
  rw [h2, h3]; ring
end Words

theorem aem_ind {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → Split} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun x => if f x = g x then (0 : ℝ≥0∞) else 1) μ :=
  (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const measurable_const : Measurable fun p : Split × Split =>
    if p.1 = p.2 then (0 : ℝ≥0∞) else 1).comp_aemeasurable (hf.prodMk hg)

/-- Behind the end both are zero. -/
theorem raw_all {w : MarkedD × Fld dWin} (S : Smp z w) {T : LengthPath → ℝ≥0∞} (hf : T (Ln w) < ⊤)
    (h : ∀ t : ℝ≥0, T (Ln w) = t → Survives (ex w) t → remSplit (ex w) t = (Ln w).val t) :
    remSplit (ex w) (T (Ln w)).toNNReal = (Ln w).val (T (Ln w)).toNNReal := by
  by_cases hs : Survives (ex w) (T (Ln w)).toNNReal
  · exact h _ (ENNReal.coe_toNNReal hf.ne).symm hs
  · have h2 := S.good.reg.2.2.2.2.2.1 (T (Ln w)).toNNReal (not_lt.1 hs)
    change (Ln w).val _ = 0 at h2
    rw [h2]; exact rem_dead (d := w.1) (g := gE w) hs

/-- The words, by the Markov property at the first letter. -/
theorem raw_words (H : Hyp) {B : Set ℝ} (C : Cls B) : ∀ w : P470.Word, w ≠ [] → ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ B → ∀ s : ℝ, 0 < s →
    RawAt (s * u, s * (1 - u)) (wt w)
  | [], h, _, _, _, _, _ => absurd rfl h
  | [(a, r)], _, u, hu, hn, s, hs => by rw [wt_one]; exact raw_letter H C hu hn hs a r
  | (a, r) :: (b :: w), _, u, hu, hn, s, hs => by
    have T := C.typ u hu hn s hs
    have T' := C.cut hu hn hs a r
    have hf := finite_of H _ a _ (frac_pos r).1 (frac_pos r).2 T T'
    have hnx := next_typ C hu hn hs H a r hf
    have hM := P856.Gap5_of H _ a _ T hf (hnx.mono fun x ⟨u', h1, h2, s', h3, h4⟩ => by rw [h4]; exact C.typ u' h1 h2 s' h3)
      (contin_of H _ a _ (frac_pos r).1 (frac_pos r).2 T T') (P854.Gap3_of H _ a _ (frac_pos r).1 (frac_pos r).2 T T') (P855.Gap4_of H)
      (times H C hu hn hs _ (measurable_hit a _) (by rw [← wt_one]; exact (wt_stable _).open))
    have hfin := (words H C hu hn hs ((a, r) :: b :: w) (List.cons_ne_nil _ _)).2
    let W : P470.Word := b :: w
    have hW : W ≠ [] := List.cons_ne_nil _ _
    let τ : Tst 0 := ⟨fun _ => 0, fun _ => Fin.elim0, fun i => i.elim0, measurable_const, Measurable.of_eval fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun _ => zero_le, fun i => i.elim0⟩
    let ε : Tst 0 := P857.early a (r.1 : ℝ) τ Fin.elim0 Fin.elim0
    let Υ : LengthPath → Rd → ℝ≥0∞ := fun _ x => if x.2.2.2 (wt W x.1).toNNReal = x.1.val (wt W x.1).toNNReal then 0 else 1
    have h0 : ∀ y : MarkedD × Fld dWin, Υ (fr a (r.1 : ℝ) (Ln y)) (rd (ex y) 0) =
        if remSplit (ex y) (wt W (Ln y)).toNNReal = (Ln y).val (wt W (Ln y)).toNNReal then 0 else 1 := fun y => by
      have e1 : (rd (ex y) 0).1 = Ln y := P857.shift_zero _
      have e2 : ∀ t, (rd (ex y) 0).2.2.2 t = remSplit (ex y) t := fun t => by show remSplit (ex y) (0 + t) = _; rw [zero_add]
      show (if (rd (ex y) 0).2.2.2 (wt W (rd (ex y) 0).1).toNNReal = (rd (ex y) 0).1.val (wt W (rd (ex y) 0).1).toNNReal then (0 : ℝ≥0∞) else 1) = _
      rw [e1, e2]
    have h1 : ∀ᵐ x ∂sL (s * u, s * (1 - u)), eT a (r.1 : ℝ) x + (wt W (shiftL (Ln x) (eT a (r.1 : ℝ) x))).toNNReal = (wt ((a, r) :: W) (Ln x)).toNNReal ∧
        Υ (fr a (r.1 : ℝ) (Ln x)) (rd (ex x) (eT a (r.1 : ℝ) x)) =
          if remSplit (ex x) (wt ((a, r) :: W) (Ln x)).toNNReal = (Ln x).val (wt ((a, r) :: W) (Ln x)).toNNReal then 0 else 1 := by
      filter_upwards [hfin] with x hx
      have hx' : wt ((a, r) :: W) (Ln x) < ⊤ := hx
      rw [wt_succ] at hx'
      obtain ⟨a1, a2⟩ := ENNReal.add_lt_top.1 hx'
      have e1 : eT a (r.1 : ℝ) x + (wt W (shiftL (Ln x) (eT a (r.1 : ℝ) x))).toNNReal = (wt ((a, r) :: W) (Ln x)).toNNReal := by
        rw [wt_succ a r W (Ln x), ENNReal.toNNReal_add a1.ne a2.ne]; rfl
      refine ⟨e1, ?_⟩
      rw [← e1]; rfl
    have m1 : AEMeasurable (fun x => Υ (fr a (r.1 : ℝ) (Ln x)) (rd (ex x) (eT a (r.1 : ℝ) x))) (sL (s * u, s * (1 - u))) := by
      refine (aem_ind (word_aem H C hu hn hs ((a, r) :: W) (List.cons_ne_nil _ _))
        ((P104.measurable_eval measurable_id (measurable_wt ((a, r) :: W)).ennreal_toNNReal).comp_aemeasurable (H.aem_ln T))).congr ?_
      filter_upwards [h1] with x hx using hx.2.symm
    have m2 : ∀ᵐ x ∂sL (s * u, s * (1 - u)), AEMeasurable (fun y => Υ (fr a (r.1 : ℝ) (Ln x)) (rd (ex y) 0)) (sL (vE a (r.1 : ℝ) x)) := by
      filter_upwards [hnx] with x ⟨u', k1, k2, s', k3, k4⟩
      rw [k4]
      exact (aem_ind (word_aem H C k1 k2 k3 W hW) ((P104.measurable_eval measurable_id (measurable_wt W).ennreal_toNNReal).comp_aemeasurable
        (H.aem_ln (C.typ u' k1 k2 s' k3)))).congr (ae_of_all _ fun y => (h0 y).symm)
    have h2 := hM 0 ε (P857.early_closed _ _ _) (P857.early_ok _ _ _) Υ m1 m2
    have h3 : ∫⁻ x, ε.W (ex x) * ∫⁻ y, Υ (fr a (r.1 : ℝ) (Ln x)) (rd (ex y) 0) ∂sL (vE a (r.1 : ℝ) x) ∂sL (s * u, s * (1 - u)) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hnx] with x ⟨u', k1, k2, s', k3, k4⟩
      have : ∫⁻ y, Υ (fr a (r.1 : ℝ) (Ln x)) (rd (ex y) 0) ∂sL (vE a (r.1 : ℝ) x) = 0 := by
        rw [k4]
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [raw_words H C W hW u' k1 k2 s' k3, (words H C k1 k2 k3 W hW).2, H.ae_smp (C.typ u' k1 k2 s' k3)] with y hy hy' S
        exact (h0 y).trans (ite_eq_left (raw_all S hy' hy))
      rw [this, mul_zero]
    rw [h3] at h2
    have h4 := (lintegral_eq_zero_iff' ((ε.aemW T.meas).mul m1)).1 h2
    filter_upwards [h4, P857.ae_hit hf, h1] with x hx' hh hx1 t ht _
    have hθ : ε.θ (Ln x) = 1 := by
      refine ite_eq_left ⟨?_, ?_, fun i => i.elim0, fun i => i.elim0⟩
      · rw [hh.1]; exact ENNReal.coe_lt_top
      · exact hh.2
    have hW' : ε.W (ex x) = 1 := by
      unfold Tst.W
      rw [show ε.θ (ex x).lengths = 1 from hθ, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have h5 : ε.W (ex x) * Υ (fr a (r.1 : ℝ) (Ln x)) (rd (ex x) (eT a (r.1 : ℝ) x)) = 0 := hx'
    rw [hW', one_mul, hx1.2] at h5
    have h6 : (wt ((a, r) :: W) (Ln x)).toNNReal = t := by
      have ht' : wt ((a, r) :: W) (Ln x) = t := ht
      rw [ht', ENNReal.toNNReal_coe]
    rw [h6] at h5
    by_contra hc
    rw [ite_eq_right hc] at h5
    exact one_ne_zero h5

/-- **`Gap9`: the raw split at every stable time.** -/
theorem Gap9_of : CriticalFK.P766.J.Gap9 := by
  intro H B C u hu hn s hs T mT hO hU
  have hT := C.typ u hu hn s hs
  have h1 : ∀ᵐ x ∂sL (s * u, s * (1 - u)), ∀ w : P470.Word, w ≠ [] → wt w (Ln x) < ⊤ ∧ ∀ t : ℝ≥0, wt w (Ln x) = t → Survives (ex x) t → remSplit (ex x) t = (Ln x).val t := by
    refine ae_all_iff.2 fun w => ?_
    by_cases hw : w = []
    · exact ae_of_all _ fun x h => absurd hw h
    · filter_upwards [(words H C hu hn hs w hw).2, raw_words H C w hw u hu hn s hs] with x a b _ using ⟨a, b⟩
  filter_upwards [H.ae_smp hT, h1, P858.total_at H hT mT hO hU] with x S k k2 t ht hsv
  obtain ⟨m, m1, -, m3⟩ := k2 t ht hsv
  obtain ⟨p, hp, hp'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (show (t : ℝ≥0∞) < (ex x).lifetime from hsv)
  have hlt : t < p := ENNReal.coe_lt_coe.1 hp
  have h2 : ∀ n : ℕ, ∃ w : P470.Word, w ≠ [] ∧ (t : ℝ≥0∞) < wt w (Ln x) ∧ wt w (Ln x) < t + min (p - t) (1 / ((n : ℝ≥0) + 1)) := fun n => by
    have hall : ∀ w : P470.Word, wt w (Ln x) < ⊤ := fun w => by
      by_cases hw : w = []
      · subst hw; exact ENNReal.zero_lt_top
      · exact (k w hw).1
    obtain ⟨w, a, b⟩ := (P859.Gap8_of _ _ hT.pos S.pok).2 hall t hsv (min (p - t) (1 / ((n : ℝ≥0) + 1))) (lt_min (tsub_pos_of_lt hlt) (by positivity))
    exact ⟨w, fun h => by rw [h] at a; exact absurd a (not_lt.2 zero_le), a, by exact_mod_cast b⟩
  choose w w1 w2 w3 using h2
  let tn : ℕ → ℝ≥0 := fun n => (wt (w n) (Ln x)).toNNReal
  have hc : ∀ n, wt (w n) (Ln x) = tn n := fun n => (ENNReal.coe_toNNReal (k _ (w1 n)).1.ne).symm
  have b1 : ∀ n, t < tn n := fun n => by have := w2 n; rw [hc n] at this; exact_mod_cast this
  have b2 : ∀ n, tn n < t + min (p - t) (1 / ((n : ℝ≥0) + 1)) := fun n => by have := w3 n; rw [hc n] at this; exact_mod_cast this
  have b3 : ∀ n, Survives (ex x) (tn n) := fun n => by
    refine (ENNReal.coe_lt_coe.2 ((b2 n).trans_le ((add_le_add_right (min_le_left _ _) t).trans_eq (add_tsub_cancel_of_le hlt.le)))).trans hp'
  refine raw_limit S hsv (by rw [m1]; exact m3) (tn := tn) (fun n => (b1 n).le) ?_ b3 fun n => (k _ (w1 n)).2 _ (hc n) (b3 n)
  have t0 : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (t + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at t0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t0 (fun n => (b1 n).le) fun n =>
    (b2 n).le.trans (add_le_add_right (min_le_right _ _) t)

end CriticalFK.P766.J.Raw
