import CriticalFK.P964Read
import CriticalFK.P1159Law
import CriticalFK.P1484

/-! P964: the limit nodes of both kinds of extraction have the labels of a fan. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P964
open S48 I01 S03 P659 P1160 P1374

theorem borel_tail : BorelSpace Tail ∧ PseudoMetrizableSpace Tail := by
  have a1 : BorelSpace (Unit ⊕ ℝ) := P661.sum_borel
  have a2 : SecondCountableTopology (Unit ⊕ ℝ) := instSecondCountableTopologySum
  have a3 : BorelSpace (Unit ⊕ ℕ) := P661.sum_borel
  have a4 : SecondCountableTopology (Unit ⊕ ℕ) := instSecondCountableTopologySum
  have a5 : PseudoMetrizableSpace (Unit ⊕ ℝ) := by
    let _ : MetricSpace (Unit ⊕ ℝ) := Metric.metricSpaceSum
    infer_instance
  have a6 : PseudoMetrizableSpace (Unit ⊕ ℕ) := by
    let _ : MetricSpace (Unit ⊕ ℕ) := Metric.metricSpaceSum
    infer_instance
  exact ⟨inferInstance, inferInstance⟩

/-- Source and labels of a node of the limit. -/
def limT (L : PrimaryLimit) (A : S12.Address) : Tail := tl (L.sources (Encodable.encode A)) (P661.nodePart (L.tree A))

theorem finite_valid {x : PalmSample} {A : S12.Address} {c} (h : finiteCaller x A = some c) : P656.CallerValid c := by
  have key : ∀ (a : List ℕ) {d e : FanCaller (ST1.representative x.2.1.1.1)}, P656.CallerValid d →
      descendCaller x.2.1 d a = some e → P656.CallerValid e := by
    intro a
    induction a with
    | nil => intro d e hd he; cases he; exact hd
    | cons i a ih =>
      intro d e hd he
      simp only [descendCaller, Option.bind_eq_some_iff] at he
      obtain ⟨f, hf, he⟩ := he
      exact ih (P656.child_valid hd (List.mem_of_getElem? hf)) he
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
  have hi := P505.embeddedCut_injective _ hp
  match A, h with
  | [], h => cases h; exact P656.fresh_valid _ hi.1 true
  | 0 :: a, h => exact key a (P656.fresh_valid _ hi.2 true) h
  | (i + 1) :: a, h => exact key (i :: a) (P656.fresh_valid _ hi.1 true) h

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem present (hG : ∀ A, Good (val (p.limit ω) A)) (a : S12.Address) :
    ∃ v, (p.limit ω).tree a = .inr v ∧ Good ((p.limit ω).perimeter [], part v) := by
  have h := hG a
  rcases ht : (p.limit ω).tree a with ⟨⟩ | v
  · have h := h.life_pos
    unfold val at h; rw [ht] at h
    exact absurd h (lt_irrefl _)
  · unfold val at h; rw [ht] at h; exact ⟨v, rfl, h⟩

/-- Convergence of nodes and sources at one sample. -/
structure Conv (p : PrimaryData Ω) (ω : Ω) : Prop where
  weight : ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0
  source : ∀ a, Tendsto (fun j => finitePrimarySource (p.finite j ω) a) atTop (𝓝 ((p.limit ω).sources (Encodable.encode a)))
  node : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))
  good : ∀ A, Good (val (p.limit ω) A)

theorem Conv.caller (h : Conv p ω) (A : S12.Address) : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) A = some c ∧ 0 < c.disk.filling.1 := by
  obtain ⟨v, hv, hg⟩ := present h.good A
  filter_upwards [(P872.present_ae (h.node A)).2 v hv hg.life_pos] with j ⟨c, hc, h1⟩
  refine ⟨c, hc, Nat.pos_of_ne_zero fun h0 => ?_⟩
  rw [caller_trace_zero (finite_valid hc) h0] at h1
  exact absurd h1 (by simp)

theorem tl_continuous : Continuous fun q : ℝ × S12.PrimaryNode => tl q.1 q.2 := by unfold tl; fun_prop

theorem Conv.fin (h : Conv p ω) (A : S12.Address) : Tendsto (fun j => finT (p.finite j ω) A) atTop (𝓝 (limT (p.limit ω) A)) := by
  have h1 := (tl_continuous.tendsto _).comp ((h.source A).prodMk_nhds ((P661.nodePart_continuous.tendsto _).comp (h.node A)))
  refine h1.congr' ?_
  filter_upwards [h.caller A] with j ⟨c, hc, h0⟩
  simp only [Function.comp_apply, finT, finitePrimarySource, finitePrimary, hc, Option.map_some, Option.getD_some, valT, ite_eq_left h0]
  rfl

theorem Conv.obs (hP : Tendsto p.scale atTop atTop) (h : Conv p ω) (s : Bool) (a : List ℕ) :
    Tendsto (fun j => P964.obs P660.ring_law s a (p.finite j ω)) atTop (𝓝 (limT (p.limit ω) (sideAddress s a))) := by
  have h3 := (read_tendsto hP h.weight h.node (h.good []).root s a).1 s
  refine (h.fin (sideAddress s a)).congr' ?_
  filter_upwards [h3.eventually (lt_mem_nhds (h.good []).root), hP.eventually_gt_atTop 0] with j h4 h5
  have h6 : 0 < (codeDisk (readCode (p.finite j ω)) s).1 := by exact_mod_cast (div_pos_iff_of_pos_right h5).1 h4
  exact (obs_eq _ s a (weight_support (h.weight j)).1 h6).symm

/-- What is common to both kinds of extraction. -/
structure Ext (p : PrimaryData Ω) : Prop where
  prob : IsProbabilityMeasure p.law
  scale : Tendsto p.scale atTop atTop
  pos : ∀ j, 0 < p.scale j
  finite : ∀ j, Measurable (p.finite j)
  tree : Measurable fun ω => (p.limit ω).tree
  conv : ∀ᵐ ω ∂p.law, Conv p ω
  mesh : ExplorationMesh p
  req : PrimaryRequests p
  bound : ∀ m : ℝ, 1 < m → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ j in atTop, ∀ (s : Bool) (a : List ℕ) (V : Set Tail), MeasurableSet V →
    p.law.map (p.finite j) {x | Window m (p.scale j) s (readCode x) ∧ P964.obs P660.ring_law s a x ∈ V} ≤
      K * pairLaw (p.scale j) {x | P964.obs P660.ring_law s a x ∈ V}

theorem good_has : P1159.FanHas Good := fun _ _ _ _ _ _ _ hq hr s a n d => fan_good hq hr s a n d

theorem ext_raw (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hpm : IsMarkedPrimaryExtraction p) : Ext p := by
  have hg := P1159.raw_has good_has (fun μ _ => good_null μ) h1 h3 hpm
  have hp := hpm.1
  have hw : ∀ᵐ ω ∂p.law, ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0 := ae_all_iff.2 fun j => by
    have := free_weight (p.scale j)
    rw [← (hp.2.1 j).2.2] at this
    exact ae_of_ae_map (hp.2.1 j).2.1.aemeasurable this
  refine ⟨hp.2.2.1.1, hp.1, fun j => (hp.2.1 j).1, fun j => (hp.2.1 j).2.1, hp.2.2.1.2.1, ?_, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
    fun m _ => ⟨1, ENNReal.one_ne_top, .of_forall fun j s a V _ => ?_⟩⟩
  · filter_upwards [hw, P872.labels_of_marked hpm, hg] with ω a1 a2 a3 using ⟨a1, fun a => (a2 a).1, fun a => (a2 a).2.2.2, a3⟩
  · rw [(hp.2.1 j).2.2, one_mul]
    exact measure_mono fun x hx => hx.2

theorem ext_exact (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {n : ℕ → ℕ} (hp : IsUnitPrimaryExtraction n p) : Ext p := by
  have hg := exact_good h1 h3 hp
  obtain ⟨hn, hscale, hf, hD, -, -, -, -, hlab, hmesh, -, hreq, -⟩ := hp
  have hB : Tendsto (fun n : ℕ => unitScale n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))
  have hw : ∀ᵐ ω ∂p.law, ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0 := ae_all_iff.2 fun j => by
    have := exact_weight (n j) (p.scale j)
    rw [← (hf j).2] at this
    exact ae_of_ae_map (hf j).1.aemeasurable this
  refine ⟨hD.1, by rw [hscale]; exact hB.comp hn, fun j => by rw [hscale]; exact lt_of_lt_of_le two_pos (le_max_left _ _),
    fun j => (hf j).1, hD.2.1, ?_, hmesh, hreq, fun m hm => ?_⟩
  · filter_upwards [hw, hlab, hg] with ω a1 a2 a3 using ⟨a1, fun a => (a2 a).1, fun a => (a2 a).2.2.2, a3⟩
  · obtain ⟨K, hK, h⟩ := P964.exact_bound hm
    refine ⟨K, hK, (hn.eventually h).mono fun j hj s a V hV => ?_⟩
    rw [(hf j).2, hscale]
    exact hj s a V hV

/-- Free pairs along a subsequence of given scales. -/
theorem free_exists (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      ∀ᵐ y ∂p.law, Conv p y ∧ ∀ A, Keyed (limT (p.limit y) A) := by
  replace h3 := P660.Placement_of h3
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ := h3 Ω Z T Φ h h0 P hP hPl
  let R : P661.Raw Z Y := ⟨law, P ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hl' : law.map R.q = fairBit.prod (pairFanLaw Φ) := a5
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have nice : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, P661.Nice Φ (q.2 s) := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (P661.nice_ae h))
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 ∧ ∀ s, P661.Nice Φ ((R.q y).2.2 s) := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 ∧ ∀ s, P661.Nice Φ (q.2.2 s) := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae ((P1376.typical_ae h).and nice)
    exact ae_of_ae_map hq.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hPl.comp hs.tendsto_atTop
  have hpl : ∀ᵐ y ∂law, 0 < (R.q y).2.1 ∧ P661.Placed Φ R y := by
    filter_upwards [a6] with y ⟨b1, _, b2, b3⟩
    exact ⟨b1, b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [hpl, typ] with y b h2 using P661.conv_of h0 hsl b.2 b.1 fun s => (h2.1.pair s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  have hw : ∀ᵐ y ∂law, ∀ j, palmWeight (R.scale j) (R.x j y) ≠ 0 := ae_all_iff.2 fun j => by
    have := free_weight (R.scale j)
    rw [← show law.map (x j) = pairLaw (R.scale j) from (a2 j).2] at this
    exact ae_of_ae_map (a2 j).1.aemeasurable this
  refine ⟨s, hs, Y, i5, R.data Φ, rfl, a1, a2, ?_⟩
  filter_upwards [hc, P661.tree_version hN, typ, hpl, hw] with y h1 h2 h3 ⟨b1, b2⟩ h4
  have ga : P661.GoodAt Φ R y := ⟨h2, fun s => (h3.1.pair s).1, b1⟩
  have e1 : ∀ A, ((R.data Φ).limit y).tree A = R.node Φ A y := h2
  refine ⟨⟨h4, fun A => (P661.labels_of h0 b2 ga h1 A).1, fun A => (P661.labels_of h0 b2 ga h1 A).2.2.2, fun A => ?_⟩, fun A => ?_⟩
  · have e0 : ((R.data Φ).limit y).perimeter [] = (R.q y).2.1 := by
      rw [perimeter_start]
      change P1311.start (R.tree Φ y []) = _
      rw [h2]
      change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
      rw [P661.limPath_start]
      change (R.q y).2.1 * Φ.size ((R.q y).2.2 false) [] * S07.perimeter (Φ.path ((R.q y).2.2 false) []) 0 = _
      rw [(h3.1.pair false).1.one]
      change (R.q y).2.1 * 1 * 1 = _
      ring
    unfold val
    rw [e0, e1]
    exact fan_good h3.1 b1 _ _ _ _
  · unfold limT
    rw [e1, show ((R.data Φ).limit y).sources (Encodable.encode A) = _ from R.sources_encode Φ y A]
    exact fan_keyed h0 (h3.1.pair _).1 (h3.1.pair _).2.1 (h3.2 _) _ _ _ _

/-- **Every node of the limit has the labels of a fan.** -/
theorem keyed_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (X : Ext p) : ∀ᵐ ω ∂p.law, ∀ A, Keyed (limT (p.limit ω) A) := by
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, yg⟩ := free_exists h1 h3 p.scale X.pos X.scale
  have pp := X.prob
  obtain ⟨b1, b2⟩ := borel_tail
  have hyP : Tendsto y.scale atTop atTop := by rw [ys]; exact X.scale.comp ht.tendsto_atTop
  have mr : Measurable fun ω => (p.limit ω).perimeter [] := measurable_fst.comp (val_measurable X.tree [])
  have key : ∀ (A : S12.Address) (m : ℕ), ∀ᵐ ω ∂p.law, ω ∈ {ω | ((m : ℝ) + 2)⁻¹ < (p.limit ω).perimeter [] ∧ (p.limit ω).perimeter [] < (m : ℝ) + 2} →
      limT (p.limit ω) A ∈ {e | Keyed e} := by
    intro A m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := X.bound _ hm
    obtain ⟨s, a, rfl⟩ : ∃ s a, sideAddress s a = A := ⟨_, _, P661.sideAddress_sideOf A⟩
    have mo := P964.obs_measurable P660.ring_law s a
    have c1 : ∀ᵐ ω ∂p.law, Tendsto (fun j => P964.obs P660.ring_law s a (p.finite (t j) ω)) atTop (𝓝 (limT (p.limit ω) (sideAddress s a))) :=
      X.conv.mono fun ω h => (h.obs X.scale s a).comp ht.tendsto_atTop
    have c2 : ∀ᵐ ω ∂y.law, Tendsto (fun j => P964.obs P660.ring_law s a (y.finite j ω)) atTop (𝓝 (limT (y.limit ω) (sideAddress s a))) :=
      yg.mono fun ω h => h.1.obs hyP s a
    refine limit_null (μ := p.law) (ν := y.law) (K := K) (f := fun j ω => P964.obs P660.ring_law s a (p.finite (t j) ω))
      (g := fun j ω => P964.obs P660.ring_law s a (y.finite j ω))
      (u := fun ω => limT (p.limit ω) (sideAddress s a)) (v := fun ω => limT (y.limit ω) (sideAddress s a))
      (Wj := fun j => {ω | Window ((m : ℝ) + 2) (p.scale (t j)) s (readCode (p.finite (t j) ω))})
      (fun j => mo.comp (X.finite _)) (fun j => mo.comp (yf _).1)
      (aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (mo.comp (X.finite (t j))).aemeasurable) c1)
      (aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (mo.comp (yf j).1).aemeasurable) c2)
      (fun j => (readCode_measurable.comp (X.finite _)) (MeasurableSet.of_discrete (s := {c | Window ((m : ℝ) + 2) (p.scale (t j)) s c})))
      hK c1 c2 ?_ ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr measurable_const)) ?_ keyed_measurable.nullMeasurableSet
      (yg.mono fun ω h => h.2 _)
    · filter_upwards [X.conv] with ω q q4
      have q5 := ((read_tendsto X.scale q.weight q.node (q.good []).root s a).1 (!s)).comp ht.tendsto_atTop
      filter_upwards [q5.eventually (lt_mem_nhds q4.1), q5.eventually (gt_mem_nhds q4.2)] with j r1 r2
      exact ⟨r1.le, r2.le⟩
    · filter_upwards [ht.tendsto_atTop.eventually hbound] with j hj V hV
      have hj' := hj s a V hV
      have m1 : MeasurableSet {x | P964.obs P660.ring_law s a x ∈ V} := mo hV
      have m2 : MeasurableSet {x | Window ((m : ℝ) + 2) (p.scale (t j)) s (readCode x) ∧ P964.obs P660.ring_law s a x ∈ V} :=
        (readCode_measurable (MeasurableSet.of_discrete (s := {c | Window ((m : ℝ) + 2) (p.scale (t j)) s c}))).inter m1
      have l2 := (yf j).2
      rw [show y.scale j = p.scale (t j) by rw [ys]; rfl] at l2
      rw [← l2, Measure.map_apply (X.finite _) m2, Measure.map_apply (yf j).1 m1] at hj'
      exact hj'
  filter_upwards [ae_all_iff.2 fun A => ae_all_iff.2 fun m => key A m, X.conv] with ω h hc A
  have h4 := (hc.good []).root
  change 0 < (p.limit ω).perimeter [] at h4
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹)
  refine h A m ⟨?_, ?_⟩
  · refine inv_lt_of_inv_lt₀ h4 ?_
    linarith [le_max_right ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹]
  · linarith [le_max_left ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹]

/-- The conditions of `P1374` at almost every sample. -/
theorem base_ae (X : Ext p) : ∀ᵐ ω ∂p.law, Base p ω := by
  filter_upwards [X.conv, X.mesh, X.req] with ω hc q2 q3
  obtain ⟨v, hv, -⟩ := present hc.good []
  have hn : ∀ {a v}, (p.limit ω).tree a = .inr v → Good ((p.limit ω).perimeter [], part v) := fun {a v} hv => by
    obtain ⟨v', hv', h⟩ := present hc.good a
    rw [hv] at hv'; cases hv'; exact h
  exact ⟨X.scale, hc.node, q2.2.2.2.1, fun a v hv => (hn hv).life_top, (hc.good []).root,
    P1153.blue_limit X.scale hv (hc.node []), fun a i => P1153.requested hc.node q3 a i, fun a v hv => (hn hv).free⟩

end CriticalFK.P964
#print axioms CriticalFK.P964.keyed_ae
#print axioms CriticalFK.P964.base_ae
