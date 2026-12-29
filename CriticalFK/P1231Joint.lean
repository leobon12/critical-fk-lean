import CriticalFK.P1229Alike
import CriticalFK.P1231Set

/-! P1231: two fans of a `Master` read the same for almost every pair (root, noise), when the start windows are functions of the root.
The clause of `Master.Good` holds for each FIXED sequence of windows; the event is measurable in windows and noise together, so Fubini applies. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1231
open S48 P658 P908 P909

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

def startC (s : P909.Start) : Coord := if s.1 = true then ([], s.2.1, s.2.2, 0, 1) else ([], 0, 1, 0, 1)

theorem startC_eq (s : P909.Start) : startC s = toCoord (startRim (toStart s)) := by
  obtain ⟨b, l, h⟩ := s
  cases b <;> simp [startC, toStart, startRim, Rim.whole, toCoord]

theorem measurable_startC : Measurable startC :=
  Measurable.ite (measurable_fst (measurableSet_singleton true)) (by fun_prop) measurable_const

/-- The rim at `a` in coordinates, as a function of start window and noise. -/
def rimC (M : Master T) (a : List ℕ) (p : P909.Start × M.N) : Coord := rimM (fun b => T.path (M.node p.1 p.2 b)) [] (startC p.1) a

theorem measurable_rimC {M : Master T} (hT : IsDiskTree T) (hM : M.Good) (a : List ℕ) : Measurable (rimC M a) :=
  (measurable_rimM a []).comp ((measurable_startC.comp measurable_fst).prodMk (Measurable.of_eval fun b => hT.2.2.1.comp (hM.2.1 b)))

theorem rimC_eq {M : Master T} {s : P909.Start} {ν : M.N} (h : ∀ a, Plain (T.path (M.node s ν a))) (a : List ℕ) :
    rimC M a (s, ν) = toCoord ((M.fan s).rim ν a) := by
  unfold rimC
  rw [startC_eq]
  exact rimM_eq h a [] _

/-- A measurable null set outside of which the paths are plain. -/
theorem exists_plain (hT : IsDiskTree T) : ∃ S : Set Ω, MeasurableSet S ∧ T.law S = 0 ∧ ∀ ω ∉ S, Plain (T.path ω) := by
  have h1 := P660.rankSet_ae
  rw [← (P488.path_law hT).map_eq] at h1
  have h2 : ∀ᵐ ω ∂T.law, Plain (T.path ω) := by
    filter_upwards [P660.goodStep_ae hT, ae_of_ae_map hT.2.2.1.aemeasurable h1] with ω g1 g2 using ⟨g1.2.1.1, g2⟩
  obtain ⟨S, h3, h4, h5⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  exact ⟨S, h4, h5, fun ω hω => by_contra fun h => hω (h3 h)⟩

/-- `P1229.Alike` in coordinates, with all nodes outside of `S`. -/
def Same (S : Set Ω) (M : Master T) (d N : ℕ) : Set ((P909.Start × P909.Start) × M.N) :=
  {q | q.1.1.1 = q.1.2.1 ∧ (∀ a, M.node q.1.1 q.2 a ∉ S) ∧ (∀ a, M.node q.1.2 q.2 a ∉ S) ∧
    ∀ a : List ℕ, a.length ≤ d → (∀ i ∈ a, i < N) → M.node q.1.1 q.2 a = M.node q.1.2 q.2 a ∧
      (rimC M a (q.1.1, q.2)).1 = (rimC M a (q.1.2, q.2)).1 ∧ (rimC M a (q.1.1, q.2)).2.2.2 = (rimC M a (q.1.2, q.2)).2.2.2 ∧
      ∀ j < N, Elig (rimC M a (q.1.1, q.2)) (M.marks q.2) j ↔ Elig (rimC M a (q.1.2, q.2)) (M.marks q.2) j}

theorem measurableSet_same [StandardBorelSpace Ω] {S : Set Ω} (hS : MeasurableSet S) {M : Master T} (hT : IsDiskTree T) (hM : M.Good)
    (d N : ℕ) : MeasurableSet (Same S M d N) := by
  have p1 : Measurable fun q : (P909.Start × P909.Start) × M.N => (q.1.1, q.2) := by fun_prop
  have p2 : Measurable fun q : (P909.Start × P909.Start) × M.N => (q.1.2, q.2) := by fun_prop
  have hr := measurable_rimC hT hM
  have hE : ∀ {f : (P909.Start × P909.Start) × M.N → P909.Start × M.N}, Measurable f → ∀ a j,
      MeasurableSet {q | Elig (rimC M a (f q)) (M.marks q.2) j} := fun {f} hf a j => by
    have r := (hr a).comp hf
    have e : Measurable fun q => M.marks q.2 (rimC M a (f q)).1 (j + 1) :=
      measurable_entry.comp (((hM.2.2.1.comp measurable_snd).prodMk r.fst).prodMk measurable_const)
    exact (measurableSet_lt r.snd.fst e).inter (measurableSet_lt e r.snd.snd.fst)
  refine (measurableSet_eq_fun p1.fst.fst p2.fst.fst).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact forall_event fun a => (((hM.2.1 a).comp p1) hS).compl
  · exact forall_event fun a => (((hM.2.1 a).comp p2) hS).compl
  · refine forall_event fun a => forall_event fun _ => forall_event fun _ => ?_
    refine (measurableSet_eq_fun ((hM.2.1 a).comp p1) ((hM.2.1 a).comp p2)).inter ((measurableSet_eq_fun ((hr a).comp p1).fst
      ((hr a).comp p2).fst).inter ((measurableSet_eq_fun ((hr a).comp p1).snd.snd.snd ((hr a).comp p2).snd.snd.snd).inter ?_))
    exact forall_event fun j => forall_event fun _ => (hE p1 a j).iff (hE p2 a j)

theorem isNone_iff (s t : P909.Start) : (toStart s).isNone = (toStart t).isNone ↔ s.1 = t.1 := by
  obtain ⟨b, l⟩ := s
  obtain ⟨b', l'⟩ := t
  cases b <;> cases b' <;> simp [toStart]

theorem same_iff {S : Set Ω} {M : Master T} (hP : ∀ ω ∉ S, Plain (T.path ω)) {s t : P909.Start} {ν : M.N} (hs : ∀ a, M.node s ν a ∉ S)
    (ht : ∀ a, M.node t ν a ∉ S) (d N : ℕ) : ((s, t), ν) ∈ Same S M d N ↔ P1229.Alike (M.fan s) (M.fan t) d N ν := by
  have e1 := rimC_eq (M := M) fun a => hP _ (hs a)
  have e2 := rimC_eq (M := M) fun a => hP _ (ht a)
  have h0 := isNone_iff s t
  constructor
  · rintro ⟨h1, -, -, h2⟩
    refine ⟨h0.2 h1, fun a ha hl => ?_⟩
    have := h2 a ha hl
    simp only [e1, e2] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨h0.1 h1, hs, ht, fun a ha hl => ?_⟩
    have := h2 a ha hl
    simp only [e1, e2]
    exact this

/-- **Convergent starts which depend on the root read the same for almost every root and noise.** -/
theorem alike_joint [StandardBorelSpace Ω] {B : Type} [MeasurableSpace B] {μ : Measure B} (hT : IsDiskTree T)
    {M : Master T} (hM : M.Good) {s : B → P909.Start} {t : ℕ → B → P909.Start} (hs : Measurable s) (ht : ∀ n, Measurable (t n))
    (h : ∀ᵐ b ∂μ, Valid (s b) ∧ (∀ᶠ n in atTop, Valid (t n b)) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, StartClose δ (toStart (s b)) (toStart (t n b))) :
    ∀ᵐ q ∂μ.prod M.law, ∀ d N, ∀ᶠ n in atTop, P1229.Alike (M.fan (s q.1)) (M.fan (t n q.1)) d N q.2 := by
  have := hM.1
  obtain ⟨S, hS, h0, hP⟩ := exists_plain hT
  let E : Set (B × M.N) := {q | ∀ d N, ∀ᶠ n in atTop, ((s q.1, t n q.1), q.2) ∈ Same S M d N}
  have hE : MeasurableSet E := by
    have : E = {q | ∀ d N, ∃ n0, ∀ n, n0 ≤ n → ((s q.1, t n q.1), q.2) ∈ Same S M d N} := by
      ext q; simp only [E, mem_ofPred_eq, eventually_atTop]
    rw [this]
    refine forall_event fun d => forall_event fun N => exists_event fun n0 =>
      forall_event fun n => forall_event fun _ => ?_
    exact (((hs.comp measurable_fst).prodMk ((ht n).comp measurable_fst)).prodMk measurable_snd) (measurableSet_same hS hT hM d N)
  have hout : ∀ u, Valid u → ∀ᵐ ν ∂M.law, ∀ a, M.node u ν a ∉ S := fun u hu => ae_all_iff.2 fun a => by
    have hf := hM.2.2.2.1 u hu
    exact ae_of_ae_map (hf.2.2.2.2.1 a).aemeasurable ((P660.node_law hf a).ae_le (measure_eq_zero_iff_ae_notMem.1 h0))
  have key : ∀ᵐ q ∂μ.prod M.law, q ∈ E := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hE).2 ?_
    filter_upwards [h] with b ⟨h1, h2, h3⟩
    obtain ⟨n0, h2⟩ := eventually_atTop.1 h2
    have hv : ∀ n, Valid (t (n + n0) b) := fun n => h2 _ (Nat.le_add_left _ _)
    have hc : ∀ δ > 0, ∀ᶠ n in atTop, StartClose δ (toStart (s b)) (toStart (t (n + n0) b)) := fun δ hδ =>
      (tendsto_add_atTop_nat n0).eventually (h3 δ hδ)
    filter_upwards [P1229.alike_eventually hM h1 hv hc, hout _ h1, ae_all_iff.2 fun n => hout _ (hv n)] with ν g1 g2 g3 d N
    filter_upwards [(tendsto_sub_atTop_nat n0).eventually (g1 d N), eventually_ge_atTop n0] with n g4 g5
    have g6 := g3 (n - n0)
    rw [Nat.sub_add_cancel g5] at g4 g6
    exact (same_iff hP g2 g6 d N).2 g4
  filter_upwards [key] with q hq d N
  filter_upwards [hq d N] with n hn using (same_iff hP hn.2.1 hn.2.2.1 d N).1 hn

/-! Measurable dependence of the children on the record of the limit root. -/

theorem measurable_kid (s : Option (ℝ × ℝ)) (i : ℕ) : Measurable fun v => kid s v i :=
  P564.measurable_varying (f := fun v n => childM [i] n (toCoord (startRim s)) v)
    (fun n => (measurable_childM [i] n).comp (measurable_const.prodMk measurable_id)) (measurable_rankM i)

theorem measurable_kidStart (s : Option (ℝ × ℝ)) (i : ℕ) : Measurable fun v => kidStart s v i := by
  have h := measurable_kid s i
  have h1 : Measurable fun v => decide (Inherits s v i) :=
    (measurable_of_countable fun b : List ℕ => @decide (b = []) (Classical.propDecidable _)).comp h.fst
  refine h1.prodMk (Measurable.prodMk ?_ ?_)
  · exact (h.snd.fst.sub h.snd.snd.snd.fst).mul h.snd.snd.snd.snd
  · exact (h.snd.snd.fst.sub h.snd.snd.snd.fst).mul h.snd.snd.snd.snd

theorem measurable_readKids {M : Master T} (hM : M.Good) (s : Option (ℝ × ℝ)) : Measurable (readKids M s) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
  have h2 : Measurable fun p : LimitRich × (ℕ → M.N) => p.2 i := (measurable_pi_apply i).comp measurable_snd
  exact (Measurable.of_eval fun a => (hM.2.1 a).comp (((measurable_kidStart s i).comp measurable_fst.fst).prodMk h2)).prodMk
    (hM.2.2.1.comp h2)

end CriticalFK.P1231
#print axioms CriticalFK.P1231.alike_joint
#print axioms CriticalFK.P1231.measurable_readKids
