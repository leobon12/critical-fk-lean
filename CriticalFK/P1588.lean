import CriticalFK.P1588Node
import CriticalFK.P1193Plan
import CriticalFK.P1172Plan
import CriticalFK.P661Nodes

/-! P1588: **the limit law of a fresh entry** (`P1193.Gap1`): the law of the limit tree over the limit fan. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1588
open I01 S48 P1193
open P564 (entryTree entryTree_measurable)

/-- A function of the second coordinate which is almost surely a measurable function of a coupling is measurable up to a null set. -/
theorem descends {E F X : Type} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F] [MeasurableSpace X]
    {Q : Measure (E × F)} [IsProbabilityMeasure Q] {g : F → X} (h : AEMeasurable (fun v : E × F => g v.2) Q) :
    AEMeasurable g (Q.map Prod.snd) := by
  obtain ⟨f, hf, he⟩ := P191.noise (Q := Q)
  have hν : IsProbabilityMeasure (Q.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hq : Measurable fun z : F × unitInterval => (f z.1 z.2, z.1) := hf.prodMk measurable_fst
  have h1 : ∀ᵐ z ∂(Q.map Prod.snd).prod (volume : Measure unitInterval), g z.1 = h.mk _ (f z.1 z.2, z.1) :=
    ae_of_ae_map (f := fun z : F × unitInterval => (f z.1 z.2, z.1)) (p := fun v => g v.2 = h.mk _ v) hq.aemeasurable (he.symm ▸ h.ae_eq_mk)
  have h2 : ∀ᵐ w ∂(volume : Measure unitInterval).prod (Q.map Prod.snd), g w.2 = h.mk _ (f w.2 w.1, w.2) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
  obtain ⟨u, hu⟩ := (Measure.ae_ae_of_ae_prod h2).exists
  exact ⟨fun z => h.mk _ (f z u, z), h.measurable_mk.comp ((hf.comp (measurable_id.prodMk measurable_const)).prodMk measurable_id), hu⟩

section fan
variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}
  {m : EntryMode} {r : ℝ}

/-- Along a subsequence the trees of fresh entries converge almost surely, up to depth `d`. -/
theorem coupled (hΦ : IsFan Φ) (h0 : Φ.start = none) (hm : m.1 = true) (hr : 0 < r) {P : ℕ → ℝ} {n : ℕ → ℕ}
    (hP : Tendsto P atTop atTop) (hn : Tendsto (fun j => (n j : ℝ) / P j) atTop (𝓝 r)) (d : ℕ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ Q : Measure ((ℕ → FanInput) × Z), IsProbabilityMeasure Q ∧
      (∀ j, Q.map (fun v => v.1 j) = fanLaw (n (s j))) ∧ Q.map Prod.snd = Φ.law ∧
      ∀ᵐ v ∂Q, ∀ a : List ℕ, a.length < d →
        Tendsto (fun j => entryTree (P (s j)) (v.1 j).1 (v.1 j).2 m a) atTop (𝓝 (limTree Φ r m v.2 a)) := by
  have hn1 : Tendsto n atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 ((hn.pos_mul_atTop hr hP).congr' ?_)
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ hj.ne'
  have hc : ∀ ε > 0, ∀ᶠ j in atTop, P191.CoupledUpTo ε (fanLaw (n j)) Φ.law (Seen Φ d ε) := fun ε hε => by
    obtain ⟨δ, -, h⟩ := fan_all P655.FanStart_of P1172.fanStep d Z Φ hΦ ε hε
    filter_upwards [hn1.eventually h] with j hj
    obtain ⟨Q, q1, q2, q3, q4⟩ := hj none h0
    refine ⟨Q, q1, q2, q3, (measure_mono fun v hv => ?_).trans q4⟩
    exact fun h => hv ⟨hε, h.imp fun F hF => ⟨hF.1, hF.2.2⟩⟩
  obtain ⟨s, hs, Q, q1, q2, q3, N, -, hN, hg⟩ := P191.couple_sequence (E := FanInput) (F := Z) (p := Seen Φ d)
    (fun _ _ _ _ h => seen_mono h) hc strictMono_id
  refine ⟨s, hs, Q, q1, q2, q3, ?_⟩
  have g1 : ∀ᵐ v ∂Q, ∀ j, (v.1 j).1.1 = n (s j) := ae_all_iff.2 fun j => by
    have hj : Measurable fun v : (ℕ → FanInput) × Z => v.1 j := (measurable_pi_apply j).comp measurable_fst
    exact ae_of_ae_map (p := fun x : FanInput => x.1.1 = n (s j)) hj.aemeasurable (by rw [q2 j]; exact P658.fanLaw_perimeter _)
  have g2 : ∀ᵐ v ∂Q, P661.GoodSide Φ v.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [q3]; exact (P661.side_good P661.fanNodes hΦ).mono fun _ h => h.1)
  filter_upwards [g1, g2, measure_eq_zero_iff_ae_notMem.1 hN] with v h1 h2 h3 a ha
  refine tree_conv h0 (hP.comp hs.tendsto_atTop) hr h2 hm ?_ (hg v h3) ha
  simp only [h1]
  exact hn.comp hs.tendsto_atTop

omit [StandardBorelSpace Z] in
theorem read_measurable (P : ℝ) (m : EntryMode) (j : ℕ) :
    Measurable fun v : (ℕ → FanInput) × Z => entryTree P (v.1 j).1 (v.1 j).2 m :=
  have h : Measurable fun v : (ℕ → FanInput) × Z => (v.1 j, m) := ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_const
  (entryTree_measurable P).comp h

/-- The limit tree is measurable up to a null set. -/
theorem limTree_aemeasurable (hΦ : IsFan Φ) (h0 : Φ.start = none) (hm : m.1 = true) (hr : 0 < r) : AEMeasurable (limTree Φ r m) Φ.law := by
  obtain ⟨_, _, _⟩ := good_slot
  refine aemeasurable_pi_iff.2 fun a => ?_
  obtain ⟨s, -, Q, q1, -, q3, hc⟩ := coupled hΦ h0 hm hr (sizes hr).1 (sizes hr).2 (a.length + 1)
  rw [← q3]
  refine descends (aemeasurable_of_tendsto_metrizable_ae atTop
    (fun j => ((measurable_pi_apply a).comp (read_measurable ((s j : ℝ) + 1) m j)).aemeasurable) ?_)
  filter_upwards [hc] with v hv
  exact hv a (Nat.lt_succ_self _)
end fan

/-- **`P1193.Gap1`.** -/
theorem Gap1_of : CriticalFK.P1193.Gap1 := by
  rintro ⟨Ω, i1, i2, T, hT, hF⟩ m hm r hr
  obtain ⟨Z, i3, i4, Φ, h0, hΦ⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  have hp := hΦ.2.2.2.1
  have hL := limTree_aemeasurable hΦ h0 hm hr
  have hν : IsProbabilityMeasure (Φ.law.map (limTree Φ r m)) := (Measure.isProbabilityMeasure_map_iff hL).2 hp
  refine ⟨_, hν, fun P n hP hn => weak_of_looks (fun j => entryLaw_probability _ _ _) hν fun I f => ?_⟩
  obtain ⟨_, _, _⟩ := good_slot
  have hd : ∀ a ∈ I, a.length < I.sup List.length + 1 := fun a ha => Nat.lt_succ_of_le (Finset.le_sup ha)
  have hf : Measurable fun t : S12.PrimaryInput => f (look I t) := f.continuous.measurable.comp (look_measurable I)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨s, hs, Q, q1, q2, q3, hc⟩ := coupled hΦ h0 hm hr (hP.comp hns) (hn.comp hns) (I.sup List.length + 1)
  refine ⟨s, ?_⟩
  have e1 : ∀ j, ∫ t, f (look I t) ∂entryLaw (P (ns (s j))) (n (ns (s j))) m =
      ∫ v, f (look I (entryTree (P (ns (s j))) (v.1 j).1 (v.1 j).2 m)) ∂Q := fun j => by
    have hj : Measurable fun v : (ℕ → FanInput) × Z => v.1 j := (measurable_pi_apply j).comp measurable_fst
    have ht : Measurable fun x : FanInput => entryTree (P (ns (s j))) x.1 x.2 m :=
      (entryTree_measurable _).comp (measurable_id.prodMk measurable_const)
    have e : entryLaw (P (ns (s j))) (n (ns (s j))) m = Q.map fun v => entryTree (P (ns (s j))) (v.1 j).1 (v.1 j).2 m := by
      change (fanLaw (n (ns (s j)))).map (fun x : FanInput => entryTree (P (ns (s j))) x.1 x.2 m) = _
      have := q2 j
      change _ = fanLaw (n (ns (s j))) at this
      rw [← this, Measure.map_map ht hj]
      rfl
    rw [e]
    exact integral_map (read_measurable _ m j).aemeasurable hf.aestronglyMeasurable
  have hL' : AEMeasurable (limTree Φ r m) (Q.map Prod.snd) := by rw [q3]; exact hL
  have e2 : ∫ t, f (look I t) ∂Φ.law.map (limTree Φ r m) = ∫ v, f (look I (limTree Φ r m v.2)) ∂Q := by
    rw [integral_map hL hf.aestronglyMeasurable, ← q3]
    exact integral_map measurable_snd.aemeasurable (hf.comp_aemeasurable hL').aestronglyMeasurable
  rw [e2]
  simp only [e1]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun j => (hf.comp (read_measurable _ m j)).aestronglyMeasurable)
    (integrable_const _) (fun j => .of_forall fun v => f.norm_coe_le_norm _) ?_
  filter_upwards [hc] with v hv
  exact (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun a => hv a (hd a a.2))

end CriticalFK.P1588

#print axioms CriticalFK.P1588.Gap1_of
