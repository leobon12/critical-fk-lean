import CriticalFK.P1291Law
import CriticalFK.P964Limit
import CriticalFK.P1825Defs
import CriticalFK.P593Facts

/-! P1880: labels, order and start of a node of the primary limit tree which continues a list. The nodes of the fan have
these properties at every good sample; they pass to every marked extraction as in `P1291.transfer`. -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1880
open S48 S08 I01 P1153 P1311
open P1294 (Labels FirstLabel nodePath nodeLabels nodeMarks nodeLife)
open P1295 (nodePerim)

/-- The label as a number. -/
def lb (v : S12.PrimaryNode) (m : ℕ) : ℝ := Sum.elim (fun _ => 1) id (nodeLabels v m)

/-- Labels are positions in (0,1]; right of a label inside there is another one; the order is the one of the positions; the route starts
at the first label inside. -/
structure Lab (v : S12.PrimaryNode) : Prop where
  real : ∀ m, nodeLabels v m = .inr (lb v m)
  pos : ∀ m, 0 < lb v m ∧ lb v m ≤ 1
  flank : ∀ m, lb v m < 1 → ∃ m', lb v m < lb v m' ∧ lb v m' < 1
  order : (nodeMarks v).2.2.2 = P1786.orderOf (nodeLabels v)
  start : ∃ j, lb v j < 1 ∧ (∀ i < j, lb v i = 1) ∧ nodePath v 0 = nodePerim (.inr v) • P1785.vec (lb v j)

theorem Lab.first {v} (h : Lab v) : ∃ j r, FirstLabel (nodeLabels v) j r ∧ nodePath v 0 = nodePerim (.inr v) • P1785.vec r := by
  obtain ⟨j, h1, h2, h3⟩ := h.start
  refine ⟨j, _, ⟨h.real j, (h.pos j).1, h1, fun i hi s hs hs' => ?_⟩, h3⟩
  rw [h.real i, h2 i hi] at hs
  exact absurd hs'.2 (by rw [← Sum.inr.inj hs]; exact lt_irrefl _)

section fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

theorem fan_lab (h0 : Φ.start = none) (hG : P661.GoodSide Φ z) (hg : ∀ a, P660.GoodStep T (Φ.node z a)) (hn : P661.Nice Φ z)
    (n : ℕ) (r : ℝ) (d : Bool) (a : List ℕ) (hs : (P661.nodeLim Φ n r d z a).2.2.2.1 = 0) : Lab (P661.nodeLim Φ n r d z a) := by
  obtain ⟨hm, hr⟩ := P964.rim_state h0 hg hn a
  have hσ := hG.marks.1 a 0
  have hw := P652.window_rim Φ (by simp [h0]) z a
  have hf : ¬ Φ.Fresh z a := fun hf => by
    have : (P661.nodeLim Φ n r d z a).2.2.2.1 = Φ.marks z a 0 := ite_eq_left hf
    rw [this] at hs; exact hσ.1.ne' hs
  have hown : ∀ u ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi, (Φ.rim z a).own u ∈ Ioo (0 : ℝ) 1 := by
    rcases hr with hr | ⟨-, h, -⟩
    · exact absurd ⟨by rw [hr]; rfl, fun _ => h0⟩ hf
    · exact h
  have hin : ∀ k, P661.entryAt Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi → P661.slotOf Φ z a k = some ((Φ.rim z a).own (P661.entryAt Φ z a k)) :=
    fun k hk => by unfold P661.slotOf P661.placeAt; rw [ite_eq_left hk, ite_eq_right hf]
  have hout : ∀ k, P661.entryAt Φ z a k ∉ Ioo (Φ.rim z a).lo (Φ.rim z a).hi → P661.slotOf Φ z a k = none := fun k hk => by
    unfold P661.slotOf; rw [ite_eq_right hk]
  have hlab : ∀ k, nodeLabels (P661.nodeLim Φ n r d z a) k = .inr ((P661.slotOf Φ z a k).getD 1) := fun k => rfl
  have hlb : ∀ k, lb (P661.nodeLim Φ n r d z a) k = (P661.slotOf Φ z a k).getD 1 := fun k => rfl
  have hI : ∀ k, lb (P661.nodeLim Φ n r d z a) k < 1 → P661.entryAt Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := fun k hk => by
    by_contra h
    rw [hlb, hout k h] at hk; exact lt_irrefl _ hk
  have hlt : ∀ k p, P661.slotOf Φ z a k = some p → p < 1 := fun k p hp => by
    by_cases h : P661.entryAt Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi
    · rw [hin k h] at hp; cases hp; exact (hown _ h).2
    · rw [hout k h] at hp; cases hp
  refine ⟨fun m => rfl, fun m => ?_, fun m hk => ?_, ?_, ?_⟩
  · rw [hlb]
    by_cases h : P661.entryAt Φ z a m ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi
    · rw [hin m h]; exact ⟨(hown _ h).1, (hown _ h).2.le⟩
    · rw [hout m h]; exact ⟨one_pos, le_rfl⟩
  · have h := hI m hk
    obtain ⟨m', hm'⟩ := hG.dense (Φ.rim z a).birth (P661.entryAt Φ z a m) (Φ.rim z a).hi (hw.1.trans h.1.le) h.2 hw.2.2
    have h' : P661.entryAt Φ z a m' ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := ⟨h.1.trans hm'.1, hm'.2⟩
    refine ⟨m', ?_, ?_⟩
    · rw [hlb, hlb, hin m h, hin m' h']; exact (P660.own_mono hm).2 hm'.1
    · rw [hlb, hin m' h']; exact (hown _ h').2
  · funext j
    change (.inr (P661.orderOf (P661.slotOf Φ z a j.unpair.1) (P661.slotOf Φ z a j.unpair.2)) : Unit ⊕ ℕ) = P1786.orderOf _ j
    unfold P1786.orderOf
    rw [hlab, hlab]
    have h1 := hlt j.unpair.1
    have h2 := hlt j.unpair.2
    cases hp : P661.slotOf Φ z a j.unpair.1 with
    | none =>
      cases hq : P661.slotOf Φ z a j.unpair.2 with
      | none => simp [P661.orderOf]
      | some q => simp [P661.orderOf, h2 q hq]
    | some p =>
      cases hq : P661.slotOf Φ z a j.unpair.2 with
      | none => simp [P661.orderOf, (h1 p hp).le]
      | some q => simp [P661.orderOf]
  · obtain ⟨u, ⟨j, hj, hu, hfirst⟩, h2⟩ := hn.2 a
    have e : P661.entryAt Φ z a j = u := hj
    have hs : P661.slotOf Φ z a j = some ((Φ.rim z a).own u) := by rw [hin j (by rw [e]; exact hu), e]
    have hl : lb (P661.nodeLim Φ n r d z a) j = (Φ.rim z a).own u := by rw [hlb, hs]; rfl
    refine ⟨j, by rw [hl]; exact (hown _ hu).2, fun i hi => by rw [hlb, hout i (hfirst i hi)]; rfl, ?_⟩
    have hone := hG.one a
    have hper : nodePerim (.inr (P661.nodeLim Φ n r d z a)) = r * Φ.size z a := by
      change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
      rw [P661.limPath_start, hone, mul_one]
    rw [hper, hl, ← h2]
    change P661.limPath (Φ.path z a) (r * Φ.size z a) 0 = _
    rw [P661.limPath_apply, mul_zero]
    have h3 : (Φ.path z a).2.val 0 = (S07.sidePath (Φ.path z a) .left 0, 1 - S07.sidePath (Φ.path z a) .left 0) := by
      refine Prod.ext rfl ?_
      unfold S07.perimeter at hone
      change _ = 1 - ((Φ.path z a).2.val 0).1
      linarith
    rw [h3]
    ext i
    fin_cases i <;> simp [P1785.vec]
end fan

/-- **Transfer** of a property of nodes, with labels (`P1291.transfer` sees path and lifetime only). -/
theorem transfer (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Q : S12.PrimaryNode → Prop} (hQ : MeasurableSet {v | Q v})
    (hgood : ∀ {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}, Φ.start = none →
      P661.GoodSide Φ z → (∀ a, P660.GoodStep T (Φ.node z a)) → P661.Nice Φ z → ∀ n r d a, Q (P661.nodeLim Φ n r d z a))
    {Ω' : Type} [MeasurableSpace Ω'] {p : PrimaryData Ω'} (hpm : IsMarkedPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, ∀ a v, (p.limit ω).tree a = .inr v → Q v := by
  replace h3 := P660.Placement_of h3
  have hp := hpm.1
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ :=
    h3 Ω Z T Φ h h0 p.scale (fun j => (hp.2.1 j).1) hp.1
  let R : P661.Raw Z Y := ⟨law, p.scale ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hl' : law.map R.q = fairBit.prod (pairFanLaw Φ) := a5
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have good : ∀ᵐ y ∂law, ∀ s, (P661.GoodSide Φ ((R.q y).2.2 s) ∧ ∀ a, P660.GoodStep T (Φ.node ((R.q y).2.2 s) a)) ∧ P661.Nice Φ ((R.q y).2.2 s) := by
    have h1 : ∀ᵐ q ∂(law.map R.q), ∀ s, (P661.GoodSide Φ (q.2.2 s) ∧ ∀ a, P660.GoodStep T (Φ.node (q.2.2 s) a)) ∧ P661.Nice Φ (q.2.2 s) := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae ((P661.side_good P661.fanNodes h).and (P661.nice_ae h))))
    exact ae_of_ae_map hq.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hp.1.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, good] with y ⟨b1, _, b2, b3⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2 s).1.1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  have hver := P661.tree_version hN
  have hfree : ∀ᵐ y ∂law, R.tree Φ y ∈ {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Q v} := by
    filter_upwards [good, hver] with y h2 h3 A v hv
    obtain rfl := Sum.inr.inj ((h3 A).symm.trans hv)
    exact hgood h0 (h2 _).1.1 (h2 _).1.2 (h2 _).2 _ _ _ _
  have pP : IsProbabilityMeasure p.law := hp.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.2.2.1.2.1
  have mR : Measurable (R.tree Φ) := P661.tree_measurable hN
  have hlaw : p.law.map (fun ω => (p.limit ω).tree) = law.map (R.tree Φ) := by
    refine P1311.same_limit (f := fun j => p.finite (s j)) (g := x) (F := fun j x => finitePrimary x (p.scale (s j)) (pairAreaUnit (p.scale (s j))))
      (fun j => (hp.2.1 _).2.1) (fun j => (a2 j).1) (fun j => (hp.2.1 _).2.2.trans (a2 j).2.symm) (fun j => hfin _)
      mp.aemeasurable mR.aemeasurable ?_ ?_
    · filter_upwards [P872.labels_of_marked hpm] with ω hω
      exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2.comp hs.tendsto_atTop
    · filter_upwards [hc, hver] with y h1 h2
      exact tendsto_pi_nhds.2 fun a => by rw [h2 a]; exact h1 a
  have hm : MeasurableSet {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Q v} := by
    have e : {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Q v} = ⋂ a, {t | ∀ v, t a = .inr v → Q v} := by
      ext t; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    exact MeasurableSet.iInter fun a => P1291.inr_measurable hQ a
  have hfin' := P662.ae_map_of_null mR hm.nullMeasurableSet hfree
  rw [← hlaw] at hfin'
  exact ae_of_ae_map mp.aemeasurable hfin'

theorem lab_measurable : MeasurableSet {v : S12.PrimaryNode | v.2.2.2.1 = 0 → Lab v} := by
  have ml : ∀ m, Measurable fun v => lb v m := fun m => (measurable_const.sumElim measurable_id).comp (P593.mLabels m)
  have mo : MeasurableSet {v : S12.PrimaryNode | (nodeMarks v).2.2.2 = P1786.orderOf (nodeLabels v)} :=
    measurableSet_eq_fun (by unfold nodeMarks; fun_prop) (P593.order_measurable.comp (measurable_pi_iff.2 P593.mLabels))
  have mv : Measurable P1785.vec := by
    have : Continuous P1785.vec := by
      unfold P1785.vec
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => by fin_cases a <;> simp <;> fun_prop)
    exact this.measurable
  have e : {v : S12.PrimaryNode | v.2.2.2.1 = 0 → Lab v} = {v | v.2.2.2.1 = 0 → ((∀ m, nodeLabels v m = .inr (lb v m)) ∧ (∀ m, 0 < lb v m ∧ lb v m ≤ 1) ∧
      (∀ m, lb v m < 1 → ∃ m', lb v m < lb v m' ∧ lb v m' < 1) ∧ (nodeMarks v).2.2.2 = P1786.orderOf (nodeLabels v) ∧
      ∃ j, lb v j < 1 ∧ (∀ i, i < j → lb v i = 1) ∧ nodePath v 0 = nodePerim (.inr v) • P1785.vec (lb v j))} := by
    ext v
    exact forall_congr' fun _ => ⟨fun h => ⟨h.real, h.pos, h.flank, h.order, h.start⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rw [e]
  refine MeasurableSet.imp (measurableSet_eq_fun (by fun_prop) measurable_const) (.inter ?_ (.inter ?_ (.inter ?_ (.inter mo ?_))))
  · change MeasurableSet {v | ∀ m, nodeLabels v m = .inr (lb v m)}
    simp only [ofPred_forall]
    exact .iInter fun m => measurableSet_eq_fun (P593.mLabels m) (measurable_inr.comp (ml m))
  · change MeasurableSet {v | ∀ m, 0 < lb v m ∧ lb v m ≤ 1}
    simp only [ofPred_forall]
    exact .iInter fun m => (measurableSet_lt measurable_const (ml m)).inter (measurableSet_le (ml m) measurable_const)
  · change MeasurableSet {v | ∀ m, lb v m < 1 → ∃ m', lb v m < lb v m' ∧ lb v m' < 1}
    simp only [ofPred_forall]
    refine .iInter fun m => MeasurableSet.imp (measurableSet_lt (ml m) measurable_const) ?_
    simp only [ofPred_exists]
    exact .iUnion fun m' => (measurableSet_lt (ml m) (ml m')).inter (measurableSet_lt (ml m') measurable_const)
  · change MeasurableSet {v | ∃ j, lb v j < 1 ∧ (∀ i, i < j → lb v i = 1) ∧ nodePath v 0 = nodePerim (.inr v) • P1785.vec (lb v j)}
    simp only [ofPred_exists]
    refine .iUnion fun j => (measurableSet_lt (ml j) measurable_const).inter (.inter ?_ ?_)
    · change MeasurableSet {v | ∀ i, i < j → lb v i = 1}
      simp only [ofPred_forall]
      exact .iInter fun i => .iInter fun _ => measurableSet_eq_fun (ml i) measurable_const
    · exact measurableSet_eq_fun (P593.mAt 0) (P593.mPerim'.smul (mv.comp (ml j)))

/-- **Nodes of the primary limit tree which continue a list.** -/
theorem lab_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ a v, (p.limit ω).tree a = .inr v → v.2.2.2.1 = 0 → Lab v :=
  transfer h1 h3 lab_measurable (fun h0 a b c n r d a' hs => fan_lab h0 a b c n r d a' hs) hp

end CriticalFK.P1880
