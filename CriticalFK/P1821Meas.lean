import CriticalFK.P1821Seeds
import CriticalFK.P505Readout
import CriticalFK.P539Extraction
import CriticalFK.P563Topology
import CriticalFK.P1115
import CriticalFK.P965Assembly
import CriticalFK.P1159Nice

/-! P1821: the conditions `Weak` are Borel, so the set of trees and marks for which some maps with this tree have a fixed
stable chart is measurable up to null sets. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1821
open I01

/-- A property which reads the tape measurably and does not read the area marks. -/
theorem prop_measurable {G : PalmSample → Prop}
    (hm : ∀ (k : ℕ) (M : ST1.F (ST4.size k)) (m l : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds) (t : ST1.Flag (ST4.size k)),
      G ⟨k, ((⟨M, m⟩, u), t)⟩ ↔ G ⟨k, ((⟨M, l⟩, u), t)⟩)
    (hs : ∀ (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)), Measurable fun u : Seeds => G ⟨k, ((⟨M, ST1.cornerMarks _⟩, u), t)⟩) :
    MeasurableSet {x | G x} := by
  refine measurableSet_setOfPred.2 ?_
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds => G ⟨k, ((⟨q.1, ST1.cornerMarks _⟩, q.2), t)⟩ :=
    measurable_from_prod_countable_right fun M => hs k M t
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact propext (hm k x.1.1 x.1.2 (ST1.cornerMarks _) x.2 t)

section
open scoped CriticalFK.P505
theorem trace_marks {k : ℕ} (M : ST1.F (ST4.size k)) (m l : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds)
    (t : ST1.Flag (ST4.size k)) (a : S12.Address) :
    requestTrace ⟨k, ((⟨M, m⟩, u), t)⟩ a = requestTrace ⟨k, ((⟨M, l⟩, u), t)⟩ a := by
  have h : callerTrace (k := k) (⟨M, m⟩, u) = callerTrace (k := k) (⟨M, l⟩, u) := funext (P505.callerTrace_marks m l u)
  unfold requestTrace
  rw [P505.finiteCaller_marks m l u t a]
  exact congrArg (fun f : FanCaller (ST1.representative M) → List (PeelEvent (ST1.representative M)) =>
    ((finiteCaller ⟨k, ((⟨M, l⟩, u), t)⟩ a).map f).getD []) h

theorem trace_prop {k : ℕ} (y : ST1.Sample (ST4.size k)) (t : ST1.Flag (ST4.size k)) (a : S12.Address)
    (F : List (PeelEvent (ST1.representative y.1)) → Prop) : Measurable fun u : Seeds => F (requestTrace ⟨k, ((y, u), t)⟩ a) := by
  have h1 : Measurable (β := List (PeelEvent (ST1.representative y.1))) fun u : Seeds => requestTrace ⟨k, ((y, u), t)⟩ a :=
    P505.measurable_varying (B := List (PeelEvent (ST1.representative y.1)))
      (f := fun u (o : Option (FanCaller (ST1.representative y.1))) => (o.map (callerTrace (k := k) (y, u))).getD []) (fun o => by
        cases o with
        | none => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (PeelEvent (ST1.representative y.1))))
        | some c => exact P505.callerTrace_measurable y c) (P505.finiteCaller_measurable y t a)
  exact (measurable_of_countable F).comp h1
end

theorem balanced_measurable (P : ℝ) (a : S12.Address) (ε : ℝ) : MeasurableSet {x | P1159.Balanced x P a ε} :=
  prop_measurable (fun k M m l u t => by unfold P1159.Balanced; rw [trace_marks M m l u t a]) fun k M t =>
    trace_prop ⟨M, ST1.cornerMarks _⟩ t a fun L => ∀ e ∈ L, ∀ side runs, e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < ε * P

theorem sli_measurable (P : ℝ) (a : S12.Address) (ε : ℝ) : MeasurableSet {x | SliOk x P a ε} :=
  prop_measurable (fun k M m l u t => by unfold SliOk; rw [trace_marks M m l u t a]) fun k M t =>
    trace_prop ⟨M, ST1.cornerMarks _⟩ t a fun L => ∀ e ∈ L, ∀ side runs, e.step = .face side runs → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
      |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < ε * P

theorem cen_measurable (P ε : ℝ) : MeasurableSet {x | CenOk x P ε} :=
  prop_measurable (fun _ _ _ _ _ _ => Iff.rfl) fun k M t =>
    (measurable_const : Measurable fun _ : Seeds => CenOk ⟨k, ((⟨M, ST1.cornerMarks _⟩, fun _ => 0), t)⟩ P ε)

theorem place_measurable : MeasurableSet {x | Nonempty (P1159.Placement x)} :=
  prop_measurable (fun _ _ _ _ _ _ => Iff.rfl) fun k M t =>
    (measurable_const : Measurable fun _ : Seeds => Nonempty (P1159.Placement ⟨k, ((⟨M, ST1.cornerMarks _⟩, fun _ => 0), t)⟩))

/-- A bound for all numbers above 0 needs a sequence only. -/
theorem all_eps {G : ℕ → ℝ → Prop} (hG : ∀ j ε δ, ε ≤ δ → G j ε → G j δ) :
    (∀ ε, 0 < ε → ∀ᶠ j in atTop, G j ε) ↔ ∀ n : ℕ, ∀ᶠ j in atTop, G j (1 / ((n : ℝ) + 1)) := by
  refine ⟨fun h n => h _ (by positivity), fun h ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (h n).mono fun j hj => hG j _ _ hn.le hj

variable {Q : ℕ → ℝ}

theorem weak_measurable (hQ : ∀ j, 0 < Q j) : MeasurableSet {z : S12.PrimaryInput × (ℕ → PalmSample) | Weak Q z.2 z.1} := by
  have at' : ∀ j, Measurable fun z : S12.PrimaryInput × (ℕ → PalmSample) => z.2 j := fun j => (measurable_pi_apply j).comp measurable_snd
  have prim : ∀ j a, Measurable fun z : S12.PrimaryInput × (ℕ → PalmSample) => finitePrimary (z.2 j) (Q j) (pairAreaUnit (Q j)) a :=
    fun j a => (P505.finitePrimary_measurable _ _ a).comp (at' j)
  have lim : ∀ a, Measurable fun z : S12.PrimaryInput × (ℕ → PalmSample) => z.1 a := fun a => (measurable_pi_apply a).comp measurable_fst
  have sm : Measurable srcC := srcC_continuous.measurable
  have mono : ∀ {j : ℕ} {ε δ : ℝ}, ε ≤ δ → ε * Q j ≤ δ * Q j := fun {j} _ _ h => mul_le_mul_of_nonneg_right h (hQ j).le
  have e : {z : S12.PrimaryInput × (ℕ → PalmSample) | Weak Q z.2 z.1} =
      (⋂ a, {z | Tendsto (fun j => finitePrimary (z.2 j) (Q j) (pairAreaUnit (Q j)) a) atTop (𝓝 (z.1 a))}) ∩
      (⋂ j, {z | palmWeight (Q j) (z.2 j) ≠ 0}) ∩ (⋂ j, ⋂ q : SeedKey, {z | (z.2 j).2.1.2 q ∈ Ioo (0:ℝ) 1}) ∩
      (⋂ a, ⋂ n : ℕ, {z | ∀ᶠ j in atTop, P1159.Balanced (z.2 j) (Q j) a (1 / ((n : ℝ) + 1))}) ∩
      (⋂ n : ℕ, {z | ∀ᶠ j in atTop, CenOk (z.2 j) (Q j) (1 / ((n : ℝ) + 1))}) ∩
      (⋂ a, ⋂ n : ℕ, {z | ∀ᶠ j in atTop, SliOk (z.2 j) (Q j) a (1 / ((n : ℝ) + 1))}) ∩
      (⋂ a, ({z | srcC (z.1 a) = 0}ᶜ ∪ {z | ∀ᶠ j in atTop, srcC (finitePrimary (z.2 j) (Q j) (pairAreaUnit (Q j)) a) = 0})) ∩
      ⋂ j, {z | Nonempty (P1159.Placement (z.2 j))} := by
    ext z
    have b := fun a => all_eps (G := fun j ε => P1159.Balanced (z.2 j) (Q j) a ε) fun j ε δ h H e he s r hs => (H e he s r hs).trans_le (mono h)
    have c := all_eps (G := fun j ε => CenOk (z.2 j) (Q j) ε) fun j ε δ h H lo hi h1 h2 => (H lo hi h1 h2).trans_le (mono h)
    have d := fun a => all_eps (G := fun j ε => SliOk (z.2 j) (Q j) a ε) fun j ε δ h H e he s r hs lo hi h1 h2 => (H e he s r hs lo hi h1 h2).trans_le (mono h)
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_union, mem_compl_iff, ← imp_iff_not_or, ← b, ← c, ← d]
    exact ⟨fun W => ⟨⟨⟨⟨⟨⟨⟨W.node, W.weight⟩, W.seeds⟩, W.ring⟩, W.cen⟩, W.sli⟩, W.stale⟩, W.place⟩,
      fun ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  rw [e]
  refine ((((((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
  · exact .iInter fun a => measurableSet_tendsto_fun (fun j => prim j a) (lim a)
  · exact .iInter fun j => (((P505.palmWeight_measurable (Q j)).comp (at' j)) (measurableSet_singleton 0)).compl
  · refine .iInter fun j => .iInter fun q => ?_
    have h : Measurable fun x : PalmSample => x.2.1.2 q := P191.measurable_sigma_out _ fun k => (measurable_pi_apply q).comp measurable_fst.snd
    exact (h.comp (at' j)) measurableSet_Ioo
  · exact .iInter fun a => .iInter fun n => P965.measurable_eventually fun j => at' j (balanced_measurable _ a _)
  · exact .iInter fun n => P965.measurable_eventually fun j => at' j (cen_measurable _ _)
  · exact .iInter fun a => .iInter fun n => P965.measurable_eventually fun j => at' j (sli_measurable _ a _)
  · refine .iInter fun a => MeasurableSet.union (((sm.comp (lim a)) (measurableSet_singleton 0)).compl) ?_
    exact P965.measurable_eventually fun j => (sm.comp (prim j a)) (measurableSet_singleton 0)
  · exact .iInter fun j => at' j place_measurable

/-- Trees and marks for which some maps with this tree have the stable chart `c`. -/
def Reach (Q : ℕ → ℝ) (c : FiniteChartCode) : Set (S12.PrimaryInput × MosaicMarks) :=
  {v | ∃ y : ℕ → PalmSample, Weak Q y v.1 ∧ ∃ bound, boundedChartMarks c bound v.2 ∧ ∀ᶠ j in atTop, c.Realized (y j) (Q j) v.2}

theorem reach_null (hQ : ∀ j, 0 < Q j) (c : FiniteChartCode) (μ : Measure (S12.PrimaryInput × MosaicMarks)) [SFinite μ] :
    NullMeasurableSet (Reach Q c) μ := by
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (E := {w : (S12.PrimaryInput × MosaicMarks) × (ℕ → PalmSample) |
    Weak Q w.2 w.1.1 ∧ ∃ bound, boundedChartMarks c bound w.1.2 ∧ ∀ᶠ j in atTop, c.Realized (w.2 j) (Q j) w.1.2}) ?_
  have mw : Measurable fun w : (S12.PrimaryInput × MosaicMarks) × (ℕ → PalmSample) => (w.1.1, w.2) := measurable_fst.fst.prodMk measurable_snd
  refine (mw (weak_measurable hQ)).inter ?_
  have e : {w : (S12.PrimaryInput × MosaicMarks) × (ℕ → PalmSample) | ∃ bound, boundedChartMarks c bound w.1.2 ∧ ∀ᶠ j in atTop, c.Realized (w.2 j) (Q j) w.1.2} =
      ⋃ bound, {w | boundedChartMarks c bound w.1.2} ∩ {w | ∀ᶠ j in atTop, c.Realized (w.2 j) (Q j) w.1.2} := by
    ext w; simp
  change MeasurableSet {w : (S12.PrimaryInput × MosaicMarks) × (ℕ → PalmSample) | ∃ bound, boundedChartMarks c bound w.1.2 ∧ ∀ᶠ j in atTop, c.Realized (w.2 j) (Q j) w.1.2}
  rw [e]
  refine .iUnion fun b => MeasurableSet.inter ?_ (P965.measurable_eventually fun j => ?_)
  · exact measurableSet_setOfPred.2 ((P1115.bounded_measurable c b).comp measurable_fst.snd)
  · have h : Measurable fun w : (S12.PrimaryInput × MosaicMarks) × (ℕ → PalmSample) => (w.2 j, w.1.2) :=
      ((measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst.snd
    exact h (measurableSet_setOfPred.2 (P1115.realized_measurable c (Q j)))

end CriticalFK.P1821
#print axioms CriticalFK.P1821.reach_null
