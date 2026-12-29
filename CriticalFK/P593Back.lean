import CriticalFK.P593Lower
import CriticalFK.P593Unit

/-! P593: `Restorable`. Labels which lose their number inside the entry lie outside of it and are 1 everywhere; the order is the order of
the positions. So modes and normalised trees determine the trees, and the restoring map is Borel by `factor_of_set`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 P559
open P887 (BlockRecord)
open P1294 (nodeLabels nodeMarks)
open P1786 (Zero)

/-- The root of an entry which is not fresh has the labels and the order of the mode. -/
def Root (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  e.1 = false → ∃ v, T [] = .inr v ∧ nodeLabels v = e.2.2.1 ∧ (nodeMarks v).2.2.2 = e.2.2.2

theorem mRoot : MeasurableSet {q : Entry | Root q.2.1 q.2.2} := by
  unfold Root
  refine MeasurableSet.imp (measurableSet_eq_fun measurable_snd.fst.fst measurable_const) (ex_value (mTree []) ?_)
  have h1 : Measurable fun v : S12.PrimaryNode => (nodeMarks v).2.2.2 := by unfold nodeMarks; fun_prop
  have h2 : Measurable nodeLabels := measurable_pi_iff.2 mLabels
  exact .inter (measurableSet_eq_fun (h2.comp measurable_snd) measurable_fst.snd.fst.snd.snd.fst)
    (measurableSet_eq_fun (h1.comp measurable_snd) measurable_fst.snd.fst.snd.snd.snd)

theorem normal_source (e : EntryMode) (T : S12.PrimaryInput) (a : S12.Address) : nodeSource (normalTree e T a) = nodeSource (T a) := by
  unfold normalTree
  cases h : T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem normal_injective {i : ℕ} {u u' : BlockPayload} {e : EntryMode} {T T' : S12.PrimaryInput}
    (h : P1825.Facts i u e T) (h' : P1825.Facts i u' e T') (r : Root e T) (r' : Root e T') (hn : normalTree e T = normalTree e T') : T = T' := by
  have hz : ∀ a, Zero T a ↔ Zero T' a := fun a => by
    unfold P1786.Zero
    refine forall₂_congr fun j _ => ?_
    rw [← normal_source e T, ← normal_source e T', hn]
  funext a
  have ha := congrFun hn a
  have sides : ∀ {T : S12.PrimaryInput} {v}, T a = .inr v → normalTree e T a =
      if e.1 = false ∧ Zero T a then .inr (relabelNode (transmitted e.2.2.1) v) else .inr v := by
    intro T v hv; unfold normalTree; rw [hv]; exact if_congr Iff.rfl rfl rfl
  have none : ∀ {T : S12.PrimaryInput} {w}, T a = .inl w → normalTree e T a = .inl w := by
    intro T v hv; unfold normalTree; rw [hv]
  rcases hT : T a with w | v <;> rcases hT' : T' a with w' | v'
  · rfl
  · rw [none hT, sides hT'] at ha; split_ifs at ha
  · rw [none hT', sides hT] at ha; split_ifs at ha
  · rw [sides hT, sides hT'] at ha
    by_cases hc : e.1 = false ∧ Zero T a
    · have hc' : e.1 = false ∧ Zero T' a := ⟨hc.1, (hz a).1 hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc'] at ha
      have ha := Sum.inr.inj ha
      obtain ⟨n, s, d, x, D, A, w, l, o⟩ := v
      obtain ⟨n', s', d', x', D', A', w', l', o'⟩ := v'
      simp only [relabelNode, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl, -⟩ := ha
      have key : l = l' ∧ o = o' := by
        by_cases h0 : a = []
        · subst h0
          obtain ⟨v, e1, e2, e3⟩ := r hc.1
          obtain ⟨v', e1', e2', e3'⟩ := r' hc.1
          rw [hT] at e1; rw [hT'] at e1'
          obtain rfl := Sum.inr.inj e1
          obtain rfl := Sum.inr.inj e1'
          exact ⟨e2.trans e2'.symm, e3.trans e3'.symm⟩
        · have hS := h.spread hc.1
          have el : l = l' := by
            funext m
            obtain ⟨x, hx, -, hx1⟩ := hS.inside m
            rcases hx1.lt_or_eq with hlt | rfl
            · obtain ⟨k, hk⟩ := P1825.raw_onto hS hx hlt
              have := congrFun hl k
              rwa [P1825.relabel_raw hS, P1825.relabel_raw hS, hk] at this
            · exact ((h.reg hc.1).out a h0 hc.2 _ hT m hx).trans ((h'.reg hc.1).out a h0 hc'.2 _ hT' m hx).symm
          exact ⟨el, ((h.reg hc.1).order a h0 hc.2 _ hT).trans ((congrArg P1786.orderOf el).trans ((h'.reg hc.1).order a h0 hc'.2 _ hT').symm)⟩
      rw [key.1, key.2]
    · have hc' : ¬ (e.1 = false ∧ Zero T' a) := fun k => hc ⟨k.1, (hz a).2 k.2⟩
      rwa [ite_eq_right hc, ite_eq_right hc'] at ha

/-- **The labels can be restored**, from the pieces of P1825. -/
theorem restorable_of (g1 : P1825.Gap1) (g2 : P1825.Gap2) (g3 : P1825.Gap3) (g4 : P1825.Gap4) (g5 : P1825.Gap5)
    (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hd : L7_15_dense_actual) : Restorable := by
  intro Ω _ p F L hp c hc
  let R : Set BlockRecord := {w | ∀ i, P1825.Facts i w.1.1 (w.1.2 i) (w.2 i) ∧ Root (w.1.2 i) (w.2 i)}
  have hR : MeasurableSet R := by
    change MeasurableSet {w : BlockRecord | ∀ i, _}
    simp only [ofPred_forall]
    have hf (i : ℕ) : Measurable fun w : BlockRecord => (w.1.1, w.1.2 i, w.2 i) := by fun_prop
    exact .iInter fun i => ((measurable_facts i).preimage (hf i)).inter (mRoot.preimage (hf i))
  obtain ⟨k, mk, hk⟩ := factor_of_set hR (a := fun w : BlockRecord => (w.1.2, normalTrees w.1.2 w.2)) (b := fun w => w.2)
    (measurable_fst.snd.prodMk (normalTrees_measurable.comp (measurable_fst.snd.prodMk measurable_snd))) measurable_snd
    fun v hv w hw e => by
      have e1 : v.1.2 = w.1.2 := congrArg Prod.fst e
      have e2 : normalTrees v.1.2 v.2 = normalTrees w.1.2 w.2 := congrArg Prod.snd e
      funext i
      have e3 := congrFun e2 i
      have a1 := hv i; have a2 := hw i
      rw [← e1] at a2 e3
      exact normal_injective a1.1 a2.1 a1.2 a2.2 e3
  refine ⟨fun _ => k, fun _ => mk, fun b => ?_⟩
  have hf := P505.FiniteFanRealization_of
  have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel hf Ω p F L hp c hc
  let g : BlockJoint c → BlockRecord := fun x => (localInput c b x, fun i => continuation c b i x)
  have hg : Measurable g := (measurable_localInput c b).prodMk (measurable_pi_iff.2 fun i => measurable_continuation c b i)
  have key : ∀ᵐ x ∂jointEnvelope p L c, g x ∈ R := by
    filter_upwards [P1825.facts_ae g1 g2 g3 g4 g5 h1 h3 hd hp hc b,
      ae_all_iff.2 fun i => P1786.root_marks P967.readout_borel P967.cut_borel hf hp c hc b i] with x a1 a2 i
    exact ⟨a1 i, a2 i⟩
  have hb : ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound, (((L.actual c b z).2,(L.cut c z).2.1 (some b)),(L.cut c z).2.2 (some b)) ∈ R := fun bound =>
    (ae_map_iff (p := fun x => g x ∈ R) (measurable_limitJointAt p F L hp c).aemeasurable (hg hR)).1 ((Measure.ae_sum_iff.1 key) bound)
  filter_upwards [(ae_allCharts p c _).2 hb] with z hz
  exact hk _ hz

end CriticalFK.P593
