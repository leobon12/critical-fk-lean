import CriticalFK.P2126Kind
import CriticalFK.P2126Rare
import CriticalFK.P2126Close
import CriticalFK.P2121
import CriticalFK.P2120Fair
import CriticalFK.P1926Mostly
import CriticalFK.P1985

/-! P2126: near almost every limit scale all charts of the code with balanced rings are `H22.Balanced`. One such chart lies near the scale, because
the others are rare (`rare_null`); its shape is the shape of all charts with the same numbers of large bridges (`P2121.mother`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2126
open I01 P563 P564 P1192 P1893
open P2121 (Fine HasNumbers)

section Shape
variable {c : FiniteChartCode} {x₁ x : PalmSample} {P₁ P : ℝ} {m₁ m : MosaicMarks}

/-- A balanced chart is good in the sense of P2121. -/
theorem fine_of (hx : c.Realized x P m) (h : H22.Balanced c P x m) : Fine c P m x :=
  ⟨hx, P2121.apart_all hx, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩

/-- **Equal numbers carry the shape over.** -/
theorem balanced_all {M : ℕ → ℚ → ℕ} (h : H22.Balanced c P₁ x₁ m₁) (h1 : HasNumbers c M x₁ P₁ m₁) (hx : HasNumbers c M x P m)
    (hS : P1300.SidesBalanced c P x m) : H22.Balanced c P x m := by
  have H := fine_of h1.1 h
  have closed : ∀ p ∈ finiteMosaicPieces x P c.key.requests m, p.request.isJump = true → p.first ∈ P1302.entered c x p.request.address := by
    intro p hp hj
    obtain ⟨i, hi, hq⟩ := P1302.piece_read hp
    generalize p.request = r at hi hq hj ⊢
    subst hq
    have h2 := H.closed.2 _ (P1597.piece_mem (x := x₁) (P := P₁) (m := m₁) hi) (by rw [P562.readMosaicPiece_request]; exact hj)
    rw [P562.readMosaicPiece_request] at h2
    unfold P1302.entered at h2 ⊢
    obtain ⟨b, hb, hs⟩ := List.mem_filterMap.1 h2
    split_ifs at hs with hb'
    obtain ⟨j, q, e1, e2, e3, e4⟩ := P2121.mother H M hb hb'.1 hb'.2.1
    have h3 := e4 _ _ _ h1
    refine List.mem_filterMap.2 ⟨b, hb, ?_⟩
    rw [ite_eq_left hb', e4 _ _ _ hx]
    exact congrArg some (P1959.carry h1.1 H.apart hx.1 H.linked e1 hi e2 hj (e3.trans hb'.2.2) (Option.some.inj (h3.symm.trans hs)))
  have tight : ∀ p ∈ finiteMosaicPieces x P c.key.requests m, p.request.isJump = true →
      ∃ q ∈ finiteMosaicPieces x P c.key.requests m, (∃ t i, q.request = .sweep p.request.address t (.beforeJump i)) ∧ q.last = p.first := by
    intro p hp hj
    obtain ⟨i, hi, hq⟩ := P1302.piece_read hp
    generalize p.request = r at hi hq hj ⊢
    subst hq
    obtain ⟨q, hq, ⟨t, i', he⟩, hl⟩ := H.tight _ (P1597.piece_mem (x := x₁) (P := P₁) (m := m₁) hi) (by rw [P562.readMosaicPiece_request]; exact hj)
    rw [P562.readMosaicPiece_request] at he
    obtain ⟨j, hj', hq'⟩ := P1302.piece_read hq
    rw [he] at hj' hq'
    have hv := (P1752.piece_valid h1.1 hj').1.2.2.2
    rw [P562.readMosaicPiece_request] at hv
    obtain ⟨s, hs, a1, a2, a3, -⟩ := P1959.named h1.1 (hv.2.1.2.2 i' (.inl rfl))
    rw [hq'] at hl
    refine ⟨_, P1597.piece_mem (x := x) (P := P) (m := m) hj', ⟨t, i', P562.readMosaicPiece_request ..⟩, ?_⟩
    have hv' := (P1752.piece_valid hx.1 hj').1.2.2.2
    rw [P562.readMosaicPiece_request] at hv'
    obtain ⟨s', hs', -, -, b3, -⟩ := P1959.named hx.1 (hv'.2.1.2.2 i' (.inl rfl))
    obtain rfl := Option.some.inj (hs.symm.trans hs')
    exact b3.trans (P1959.carry h1.1 H.apart hx.1 H.linked hs hi a1 hj a2 (a3.symm.trans hl))
  exact ⟨⟨hS, H.linked, P2121.noGap_all H hx.1, ⟨H.closed.1, closed⟩, tight, h.2.2.2⟩, ⟨H.closed.1, closed⟩, tight, h.2.2.2⟩

end Shape

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

/-- Almost all scales are generic. -/
theorem generic_ae (h16 : I01.L7_16_actual) (hcomplete : I01.CompletionLimitExists) (hB : I01.BlockReadoutBorel)
    (hex : IsBlockExtraction p F L) (hc : c.Separable) (bound : ℕ) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), Generic c s := by
  have hlarge : ∀ᶠ j in atTop, 1 < p.scale j :=
    (tendsto_atTop.1 hex.1.1.1 2).mono fun j hj => lt_of_lt_of_le (by norm_num) hj
  obtain ⟨n, hn⟩ := eventually_atTop.1 hlarge
  let q := padPrimary p n
  let G : I01.LocalReaders := fun j => F (max n j)
  have hq : I01.IsBlockExtraction q G L := blockExtraction_pad p F L n hex
  have hq1 : ∀ j, 1 < q.scale j := fun j => hn _ (le_max_left n j)
  obtain ⟨N, hN⟩ := hcomplete Ω q G L hq c hc bound
  have hD := h16 Ω q G L hq c hc bound N hN hq1
  have hR := P1402.scales_limit hB q G L hq c N.reference hN.2.1
  have h1 : ∀ᵐ s ∂_, Generic c s := P1985.Gap5_of c hc bound _ hq1 hq.1.1.1 _ hR
  have hm : Measurable fun e : ChartRecord c => e.1.1 := measurable_fst.comp measurable_fst
  have hac : N.actual.map (fun e => e.1.1) ≪ N.reference.map fun e => e.1.1 := by
    rw [completion_density q G c bound N hD]
    exact (withDensity_absolutelyContinuous _ _).map hm
  have he : N.actual.map (fun e => e.1.1) = (limitChartMeasure p c bound).map (fun z => (L.cut c z).1) := by
    have h := congrArg (fun μ => μ.map Prod.fst) hN.2.2.2.1
    have hz : Measurable (fun z => ((L.cut c z).1, fun b => L.actual c b z)) :=
      (hq.2.2.2.2.1 c).fst.prodMk (Measurable.of_eval (hq.2.2.2.1 c))
    rw [Measure.map_map measurable_fst (hm.prodMk measurable_snd), Measure.map_map measurable_fst hz,
      limitChartMeasure_pad] at h
    exact h
  exact he ▸ hac.ae_le h1

/-- Charts which are not balanced are rare. -/
theorem unbalanced_rare (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L) (hc : c.Separable) (bound : ℕ) :
    Tendsto (fun j => finiteChartMeasure p c bound j {z | c.Realized (p.finite j z.1) (p.scale j) z.2 ∧ ¬ H22.Balanced c (p.scale j) (p.finite j z.1) z.2})
      atTop (𝓝 0) := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have pr : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have hP : Tendsto p.scale atTop atTop := h.1.1.1
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hP.eventually_gt_atTop 1)
  have h2 := P1926.mostly h1 h3 c hc bound (fun j => p.scale (max n j)) (fun j => hn _ (le_max_left _ _))
    (hP.comp (tendsto_atTop_mono (fun j => le_max_right n j) tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  rw [max_eq_right hj]
  have hm := (h.1.1.2.1 j).2.1
  have e : (pairLaw (p.scale j)).prod mosaicMarkLaw = (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) := by
    rw [← (h.1.1.2.1 j).2.2]
    conv_lhs => rw [← Measure.map_id (μ := mosaicMarkLaw)]
    exact Measure.map_prod_map _ _ hm measurable_id
  rw [e]
  refine le_trans ?_ (Measure.le_map_apply (hm.prodMap measurable_id).aemeasurable _)
  unfold finiteChartMeasure
  rw [Measure.restrict_apply₀' ((⟨P551.BlockReadoutBorel_of, P551.ChartCutBorel_of, P551.ChartMarkingFinite_of⟩ : BorelReads).marks Ω p h.1 c bound j).1]
  exact measure_mono fun z hz => ⟨hz.2, hz.1.2⟩

/-- **Near almost every scale there is a balanced chart.** -/
theorem balanced_near (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L) (hc : c.Separable)
    (B : BorelReads) (bound : ℕ) : ∀ᵐ s ∂scaleLaw p L c bound, ∀ U ∈ 𝓝 s, ∃ᶠ j in atTop, ∃ x m, c.Realized x (p.scale j) m ∧
      keyScales c (p.scale j) (rawChartKey c x (p.scale j) m) ∈ U ∧ H22.Balanced c (p.scale j) x m := by
  have h2 := rare_null h hc B bound (C := 1) (T := {s | ¬ ∀ U ∈ 𝓝 s, ∃ᶠ j in atTop, ∃ x m, c.Realized x (p.scale j) m ∧
      keyScales c (p.scale j) (rawChartKey c x (p.scale j) m) ∈ U ∧ H22.Balanced c (p.scale j) x m})
    (A := fun _ j z => c.Realized (p.finite j z.1) (p.scale j) z.2 ∧ ¬ H22.Balanced c (p.scale j) (p.finite j z.1) z.2) (fun s hs ε _ => ?_)
    ENNReal.one_lt_top (fun ε hε => ?_)
  · filter_upwards [h2] with s hs
    exact not_not.1 hs
  · simp only [mem_ofPred_eq, not_forall, not_frequently] at hs
    obtain ⟨U, hU, hj⟩ := hs
    refine surely_of_key h hc B (T := fun _ _ => True) (fun _ => .of_forall fun _ => trivial) fun σ hσ => ?_
    filter_upwards [hj, hσ hU] with j hj hu z _ hz hk
    refine ⟨hz, fun hb => hj ⟨_, _, hz, ?_, hb⟩⟩
    rw [P562.KeyScalesExact_of c _ _ _ hc hz, hk]
    exact hu
  · filter_upwards [(unbalanced_rare h1 h3 h hc bound).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with j hj
    rw [one_mul]; exact hj.le

/-- What holds for all samples with a typical key, up to a null set of `p.law`, holds surely. -/
theorem surely_typical (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) {T : ℕ → Ω → Prop} (hT : ∀ j, ∀ᵐ ω ∂p.law, T j ω) :
    Surely p c bound s fun j z => T j z.1 ∧ boundedChartMarks c bound z.2 ∧ KeyTypical c (p.scale j) (finiteKey p c j z) := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  intro κ hκ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hκ.1] with j hj
  have hk : MeasurableSet {z | finiteKey p c j z = κ j} :=
    finiteKey_measurable (h.1.1.2.1 j).2.1 (measurableSet_singleton _)
  have h1 : ∀ᵐ z ∂finiteChartMeasure p c bound j, z ∈ finiteChartEvent p c bound j :=
    ae_restrict_mem₀ (B.marks Ω p h.1 c bound j).1
  have h2 : ∀ᵐ z ∂finiteChartMeasure p c bound j, T j z.1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (hT j))
  suffices hall : ∀ᵐ z ∂givenKey p c bound j (κ j), T j z.1 ∧ boundedChartMarks c bound z.2 ∧ KeyTypical c (p.scale j) (finiteKey p c j z) from
    (ae_iff.1 hall).symm
  have hac : givenKey p c bound j (κ j) ≪ finiteChartMeasure p c bound j :=
    ProbabilityTheory.cond_absolutelyContinuous
  have h3 : ∀ᵐ z ∂givenKey p c bound j (κ j), finiteKey p c j z = κ j :=
    ProbabilityTheory.ae_cond_mem hk
  filter_upwards [hac.ae_le h1, hac.ae_le h2, h3] with z z1 z2 z3
  exact ⟨z2, z1.1, z3 ▸ hj.2.1⟩

/-- **Along the keys all charts are usable.** -/
theorem usable_surely (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h16 : I01.L7_16_actual)
    (hcomplete : I01.CompletionLimitExists) (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) (bound : ℕ) :
    ∀ᵐ s ∂scaleLaw p L c bound, Surely p c bound s fun j z => Usable c bound (p.scale j) z.2 (p.finite j z.1) := by
  have hP : Tendsto p.scale atTop atTop := h.1.1.1
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hP.eventually_gt_atTop 1)
  filter_upwards [balanced_near h1 h3 h hc B bound, P2121.typical_ae h16 hcomplete P551.BlockReadoutBorel_of h hc bound] with s hs ht
  obtain ⟨M, V, hV, hsV, hM⟩ := P2121.numbers hc (P := fun j => p.scale (max n j)) (fun j => hn _ (le_max_left _ _))
    (hP.comp (tendsto_atTop_mono (fun j => le_max_right n j) tendsto_id)) ht
  obtain ⟨j₁, ⟨x₁, m₁, a1, a2, a3⟩, a4, a5⟩ := ((hs V (hV.mem_nhds hsV)).and_eventually (hM.and (eventually_ge_atTop n))).exists
  rw [max_eq_right a5] at a4
  have H₁ : HasNumbers c M x₁ (p.scale j₁) m₁ := ⟨a1, a4 _ _ a1 a2⟩
  have g1 : Surely p c bound s fun j z => HasNumbers c M (p.finite j z.1) (p.scale j) z.2 := by
    refine surely_of_key h hc B (T := fun _ _ => True) (fun j => .of_forall fun _ => trivial) fun σ hσ => ?_
    filter_upwards [hM, hσ.eventually (hV.mem_nhds hsV), eventually_ge_atTop n] with j g1 g2 g3 z _ hz hk
    refine ⟨hz, ?_⟩
    rw [max_eq_right g3] at g1
    refine g1 _ _ hz ?_
    rw [P562.KeyScalesExact_of c _ _ _ hc hz, hk]
    exact g2
  have g2 : Surely p c bound s fun j z => P1300.SidesBalanced c (p.scale j) (p.finite j z.1) z.2 := fun κ hκ =>
    P2120.balanced_of_fair h.1 (hκ.1.mono fun _ k => k.2.2)
  have g3 := surely_typical (s := s) (bound := bound) h hc B (T := fun j ω => 0 < p.scale j → palmWeight (p.scale j) (p.finite j ω) ≠ 0 ∧
      (p.finite j ω).2.2.2 = false ∧ P1920.Aimed c (p.finite j ω) ∧ ∀ q, 0 < (p.finite j ω).2.1.2 q ∧ (p.finite j ω).2.1.2 q < 1) fun j => by
    have hj := h.1.1.2.1 j
    have := (weight_ae (p.scale j)).and (P1920.good_ae c hj.1)
    rw [← hj.2.2] at this
    exact (ae_of_ae_map hj.2.1.aemeasurable this).mono fun ω h _ => h
  have g4 : Surely p c bound s fun j _ => 1 < p.scale j := by
    refine surely_of_key h hc B (T := fun _ _ => True) (fun j => .of_forall fun _ => trivial) fun σ hσ => ?_
    filter_upwards [eventually_ge_atTop n] with j hj z _ _ _
    exact hn j hj
  refine (((g1.and g2).and g3).and g4).mono fun j z ⟨⟨⟨b1, b2⟩, b3, b4, b5⟩, b6⟩ => ?_
  obtain ⟨d1, d2, d3, d4⟩ := b3 (one_pos.trans b6)
  obtain ⟨-, d5, d6⟩ := P659.weight_support d1
  exact ⟨b6, b4, .of_whole ⟨b1.1, balanced_all a3 H₁ b1 b2⟩ d2 d5 d6 d3 d4, b1.1.2, b5⟩

end CriticalFK.P2126
#print axioms CriticalFK.P2126.usable_surely
