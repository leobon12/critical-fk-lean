import CriticalFK.S42Defs
import CriticalFK.P143Transfer
import CriticalFK.P165Path

/-! # P455, part 1. Stopped and translated paths, a measurable version of "stays positive up to time t" -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

abbrev SP := S42.SidePath

lemma measurable_ev (t : ℝ≥0) : Measurable fun w : SP => w.val t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma cadlag_stop (t : ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f) : IsCadlag fun s => f (min s t) := by
  have h1 : IsCadlag fun s => ((f s, 0) : ℝ × ℝ) :=
    hf.continuous_comp (show Continuous fun x : ℝ => ((x, 0) : ℝ × ℝ) by fun_prop)
  exact (P143.cadlag_stop t h1).continuous_comp continuous_fst

/-- The path stopped at `t`. -/
def stop (t : ℝ≥0) (x : SP) : SP := ⟨fun s => x.val (min s t), cadlag_stop t x.property⟩

/-- The path started at `a`. -/
def tr (a : ℝ) (w : SP) : SP :=
  ⟨fun s => a + w.val s, w.property.continuous_comp (continuous_const.add continuous_id)⟩

@[simp] lemma stop_val (t : ℝ≥0) (x : SP) (s : ℝ≥0) : (stop t x).val s = x.val (min s t) := rfl
@[simp] lemma tr_val (a : ℝ) (x : SP) (s : ℝ≥0) : (tr a x).val s = a + x.val s := rfl

lemma measurable_stop (t : ℝ≥0) : Measurable (stop t) :=
  Measurable.subtype_mk (Measurable.of_eval fun s => measurable_ev (min s t))

lemma measurable_tr : Measurable fun p : ℝ × SP => tr p.1 p.2 :=
  Measurable.subtype_mk (Measurable.of_eval fun s => measurable_fst.add ((measurable_ev s).comp measurable_snd))

lemma measurable_stop_tr (t : ℝ≥0) : Measurable fun p : ℝ × SP => stop t (tr p.1 p.2) :=
  (measurable_stop t).comp measurable_tr

/-- Stays positive up to `t`. -/
def Pos (t : ℝ≥0) (p : ℝ × SP) : Prop := ∀ s ≤ t, 0 < p.1 + p.2.val s

/-- Stays away from 0 up to `t`, read at rational times and at `t`. -/
def Srv (t : ℝ≥0) (p : ℝ × SP) : Prop := ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ p.1 + p.2.val t ∧
  ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t → 1 / ((m : ℝ) + 1) ≤ p.1 + p.2.val q

lemma measurable_sum (s : ℝ≥0) : Measurable fun p : ℝ × SP => p.1 + p.2.val s :=
  measurable_fst.add ((measurable_ev s).comp measurable_snd)

lemma measurableSet_Srv (t : ℝ≥0) : MeasurableSet {p | Srv t p} := by
  have : {p | Srv t p} = ⋃ m : ℕ, ({p : ℝ × SP | 1 / ((m : ℝ) + 1) ≤ p.1 + p.2.val t} ∩
      ⋂ q : ℚ≥0, ⋂ _ : (q : ℝ≥0) ≤ t, {p : ℝ × SP | 1 / ((m : ℝ) + 1) ≤ p.1 + p.2.val q}) := by
    ext p; simp [Srv]
  rw [this]
  exact .iUnion fun m => (measurableSet_le measurable_const (measurable_sum t)).inter
    (.iInter fun q => .iInter fun _ => measurableSet_le measurable_const (measurable_sum _))

lemma Srv.pos {t : ℝ≥0} {p : ℝ × SP} (h : Srv t p) : Pos t p := by
  obtain ⟨m, h0, h1⟩ := h
  have hd : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  intro s hs
  rcases hs.eq_or_lt with rfl | hs
  · exact hd.trans_le h0
  · by_contra hc
    obtain ⟨q, -, h4, h5⟩ := P165.exists_rat (tr p.1 p.2).property hs ((not_lt.1 hc).trans_lt hd)
    exact absurd (h1 q h4.le) (not_le.2 h5)

def PosQ (t : ℝ≥0) (p : ℝ × SP) : Prop := 0 < p.1 + p.2.val t ∧
  ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t → 0 < p.1 + p.2.val q

/-- A set in `ℝ × Ω` whose sections over `Ω` are null is null for almost every point of the line. -/
lemma ae_swap {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {ν : Measure Ω} [SFinite ν]
    {l : Measure A} [SFinite l] {P : A → Ω → Prop} (hP : MeasurableSet {p : A × Ω | P p.1 p.2})
    (h : ∀ᵐ w ∂ν, ∀ᵐ a ∂l, P a w) : ∀ᵐ a ∂l, ∀ᵐ w ∂ν, P a w := by
  have h1 : ∀ᵐ q ∂ν.prod l, P q.2 q.1 :=
    (Measure.ae_prod_iff_ae_ae (measurable_swap hP)).2 h
  have h2 : ∀ᵐ q ∂l.prod ν, P q.1 q.2 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

/-- "Positive" and `Srv` agree, also along moved starting points. -/
lemma ae_pos_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] (t : ℝ≥0) {c : Ω → ℝ} {g : Ω → SP}
    (hc : Measurable c) (hg : Measurable g) :
    ∀ᵐ a : ℝ, ∀ᵐ w ∂ν, Pos t (a + c w, g w) ↔ Srv t (a + c w, g w) := by
  have hm : ∀ s : ℝ≥0, Measurable fun p : ℝ × Ω => (p.1 + c p.2) + (g p.2).val s := fun s =>
    (measurable_fst.add (hc.comp measurable_snd)).add ((measurable_ev s).comp (hg.comp measurable_snd))
  have hms : MeasurableSet {p : ℝ × Ω | Srv t (p.1 + c p.2, g p.2)} :=
    ((measurable_fst.add (hc.comp measurable_snd)).prodMk (hg.comp measurable_snd)) (measurableSet_Srv t)
  have hmq : MeasurableSet {p : ℝ × Ω | PosQ t (p.1 + c p.2, g p.2)} := by
    have : {p : ℝ × Ω | PosQ t (p.1 + c p.2, g p.2)} = {p : ℝ × Ω | 0 < (p.1 + c p.2) + (g p.2).val t} ∩
        ⋂ q : ℚ≥0, ⋂ _ : (q : ℝ≥0) ≤ t, {p : ℝ × Ω | 0 < (p.1 + c p.2) + (g p.2).val q} := by
      ext p; simp [PosQ]
    rw [this]
    exact (measurableSet_lt measurable_const (hm t)).inter
      (.iInter fun q => .iInter fun _ => measurableSet_lt measurable_const (hm _))
  have key : ∀ᵐ a : ℝ, ∀ᵐ w ∂ν, PosQ t (a + c w, g w) → Srv t (a + c w, g w) := by
    refine ae_swap (P := fun a w => PosQ t (a + c w, g w) → Srv t (a + c w, g w)) ?_ (.of_forall fun w => ?_)
    · have : {p : ℝ × Ω | PosQ t (p.1 + c p.2, g p.2) → Srv t (p.1 + c p.2, g p.2)} =
          {p : ℝ × Ω | PosQ t (p.1 + c p.2, g p.2)}ᶜ ∪ {p : ℝ × Ω | Srv t (p.1 + c p.2, g p.2)} := by
        ext p; simp [imp_iff_not_or]
      rw [this]; exact hmq.compl.union hms
    · have hs : {a : ℝ | ¬ (PosQ t (a + c w, g w) → Srv t (a + c w, g w))}.Subsingleton := by
        have key : ∀ a b : ℝ, PosQ t (a + c w, g w) → a < b → Srv t (b + c w, g w) := by
          intro a b ha hab
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hab)
          refine ⟨m, ?_, fun q hq => ?_⟩
          · have := ha.1; dsimp only at this ⊢; linarith
          · have := ha.2 q hq; dsimp only at this ⊢; linarith
        intro a ha b hb
        rw [mem_ofPred_eq, Classical.not_imp] at ha hb
        rcases lt_trichotomy a b with h | h | h
        · exact absurd (key a b ha.1 h) hb.2
        · exact h
        · exact absurd (key b a hb.1 h) ha.2
      exact ae_iff.2 (hs.measure_zero _)
  filter_upwards [key] with a ha
  filter_upwards [ha] with w hw
  exact ⟨fun h => hw ⟨h t le_rfl, fun q hq => h q hq⟩, fun h => h.pos⟩

lemma ae_srv {ν : Measure SP} [SFinite ν] (t : ℝ≥0) :
    ∀ᵐ a : ℝ, ∀ᵐ w ∂ν, Pos t (a, w) ↔ Srv t (a, w) := by
  have := ae_pos_iff (ν := ν) t (c := fun _ => 0) (g := id) measurable_const measurable_id
  simpa using this

/-- Almost every point, moved by a random amount. -/
lemma ae_move {Ω A : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] [MeasurableSpace A] [AddGroup A]
    [MeasurableAdd₂ A] {l : Measure A} [SFinite l] [l.IsAddRightInvariant] {c : Ω → A} (hc : Measurable c)
    {P : A → Prop} (h : ∀ᵐ a ∂l, P a) : ∀ᵐ a ∂l, ∀ᵐ w ∂ν, P (a + c w) := by
  obtain ⟨N, hN, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ a ∂l, ∀ᵐ w ∂ν, a + c w ∉ N := by
    refine ae_swap (P := fun a w => a + c w ∉ N) ?_ (.of_forall fun w => ?_)
    · exact (measurable_fst.add (hc.comp measurable_snd)) hm.compl
    · exact (measurePreserving_add_right l (c w)).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 h0)
  filter_upwards [h1] with a ha
  filter_upwards [ha] with w hw
  by_contra hc
  exact hw (hN hc)

/-- From the line to the quadrant. -/
lemma ae_fst {P : ℝ → Prop} (h : ∀ᵐ a : ℝ, P a) : ∀ᵐ p ∂volume.restrict S41.quadrant, P p.1 :=
  ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)

lemma ae_snd {P : ℝ → Prop} (h : ∀ᵐ a : ℝ, P a) : ∀ᵐ p ∂volume.restrict S41.quadrant, P p.2 :=
  ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae h)

lemma measurableSet_quadrant : MeasurableSet S41.quadrant := measurableSet_Ioi.prod measurableSet_Ioi

end CriticalFK.P455
