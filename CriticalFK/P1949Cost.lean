import CriticalFK.P1949Actual
import CriticalFK.P1949Build
import CriticalFK.P599Entry

/-! P1949: the law of the costs of an actual block which is one fresh disk, on events of its entry data. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1949
open I01 P1768

section Reference
variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i])
variable {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u))
variable {ρ : Measure Block} [IsFiniteMeasure ρ] {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {u : ℕ → (ℕ → ℝ) × (ℕ → ℝ)}
  (hw : S03.WeakLimit (fun j => referencePairLaw c b (P j) (readerOf Ψ (u j) c b)) ρ)

def one (V : Set (ℕ → ℝ≥0∞)) (w : ℕ → ℝ≥0∞) : ℝ≥0∞ := V.indicator (fun _ => 1) w
theorem one_measurable {V : Set (ℕ → ℝ≥0∞)} (hV : MeasurableSet V) : Measurable (one V) := measurable_const.indicator hV

include h hm hP hw in
theorem cost_weight (hΨ : Rootless Ψ) {V : Set (ℕ → ℝ≥0∞)} (hV : MeasurableSet V) {g : Seen × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Pos, g (seenX x,srcX x) * one V (costsOf x.2) ∂ρ = ∫⁻ x in Pos, g (seenX x,srcX x) * costKernel ρ (seenX x) V ∂ρ := by
  have h1 := cost_law h hm hP hw hΨ
  have m0 : Measurable fun x : Block => (seenX x,srcX x) := seenX_continuous.measurable.prodMk srcX_continuous.measurable
  have mG : Measurable fun q : (Seen × ℝ) × (ℕ → ℝ≥0∞) => g q.1 * one V q.2 := (hg.comp measurable_fst).mul ((one_measurable hV).comp measurable_snd)
  have e1 := lintegral_map (μ := ρ.restrict Pos) mG (m0.prodMk costs_continuous.measurable)
  refine e1.symm.trans ?_
  rw [h1, Measure.lintegral_compProd mG]
  have e2 : ∀ q : Seen × ℝ, ∫⁻ w, g q * one V w ∂((costKernel ρ).comap Prod.fst measurable_fst : Kernel (Seen × ℝ) (ℕ → ℝ≥0∞)) q = g q * costKernel ρ q.1 V := fun q => by
    rw [lintegral_const_mul _ (one_measurable hV), Kernel.comap_apply]
    unfold one
    rw [lintegral_indicator hV, lintegral_const, Measure.restrict_apply_univ, one_mul]
  simp only [e2]
  exact lintegral_map (hg.mul ((Kernel.measurable_coe _ hV).comp measurable_fst)) m0
end Reference

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {b : Fin c.blocks}

/-- Size and duration in the entry data. -/
def bigE (e : EntryData) : ℝ := min (e.1.1 0) (durN (e.2.2 0 []))
/-- Entry data of a fresh block of positive size and duration. -/
def Fresh : Set EntryData := {e | (∀ k, (e.2.1 k).1 = true) ∧ 0 < bigE e}

theorem dur_core {n m : Node} (h : P1785.core n = P1785.core m) : durN n = durN m := by
  cases n with
  | inl => cases m with
    | inl => rfl
    | inr w => cases h
  | inr v => cases m with
    | inl => cases h
    | inr w =>
      have h1 := congrArg (fun q => q.2.2.1) (Sum.inr.inj h)
      change (min v.2.2.2.2.1 1).toReal = (min w.2.2.2.2.1 1).toReal
      rw [show v.2.2.2.2.1 = w.2.2.2.2.1 from h1]

theorem normal_fst (e : EntryMode) : (normalMode e).1 = e.1 := by unfold normalMode; split_ifs <;> rfl

theorem block_measurable (hex : IsBlockExtraction p F L) (hs : Measurable (scaleParameter c b)) : Measurable (blockAt L c b) :=
  (hs.comp (hex.2.2.2.2.1 c).fst).prodMk (payload_measurable hex b)

/-- The entry data and the block show the same. -/
theorem entry_ae {i : ℕ} (h : c.rows[b] = [.terminal i]) {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u)) (hΨ : Rootless Ψ)
    {u : ℕ → (ℕ → ℝ) × (ℕ → ℝ)} (hF : ∀ j, F j c b = readerOf Ψ (u j) c b)
    (hR : L7_15_readers) (hf : U7_4_factorization_actual) (h16 : L7_16_actual) (hcomplete : CompletionLimitExists) (hd : L7_15_dense_actual)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hex : IsBlockExtraction p F L) (hc : c.Separable) (bound : ℕ) :
    ∀ᵐ z ∂limitChartMeasure p c bound, (∀ k, ((L.cut c z).2.1 (some b) k).1 = true) →
      (0 < bigE (entryData c b (L.cut c z)) ↔ blockAt L c b z ∈ Pos) ∧ (blockAt L c b z ∈ Pos →
      seenE (entryData c b (L.cut c z)) = seenX (blockAt L c b z) ∧ Strong ((entryData c b (L.cut c z)).2.2 0 []) ∧
      entryData c b (L.cut c z) = build ((L.cut c z).2.1 (some b),seenX (blockAt L c b z),srcX (blockAt L c b z))) := by
  have hr : IsProbabilityMeasure (L.reference c b) := (hex.2.2.1 c b).1
  have hw : S03.WeakLimit (fun j => referencePairLaw c b (p.scale j) (readerOf Ψ (u j) c b)) (L.reference c b) := by
    have := (hex.2.2.1 c b).2
    simp only [hF] at this
    exact this
  have hj := P1292.finiteJoint_measurable P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of p F L hex c
  have a1 := actual_ae hR hf h16 hcomplete hex hc b bound ((ae_restrict_iff' pos_measurable).1 (strong_ae h hm hex.1.1.1 hw hΨ))
  have a2 := ae_all_iff.2 fun k => (ae_allCharts p c _).1 (P1785.new_ae (b := b) h1 h3 hex hj k) bound
  have a3 := (ae_allCharts p c _).1 (area_ae (b := b) h1 h3 hex hj 0) bound
  have a4 := (ae_allCharts p c _).1 (hd Ω p F L hex c hc b) bound
  filter_upwards [a1, a2, a3, a4] with z b1 b2 b3 b4 hfr
  refine ⟨?_,fun hpos => ?_⟩
  · have e1 : bigE (entryData c b (L.cut c z)) = bigX (blockAt L c b z) := by
      have e2 : durN ((entryData c b (L.cut c z)).2.2 0 []) = durN (payloadTree (blockAt L c b z).2 0 0 []) := by
        rw [show (entryData c b (L.cut c z)).2.2 0 = (L.cut c z).2.2 (some b) 0 from normalTree_fresh _ (hfr 0) _]
        exact dur_core (b2 0 (hfr 0)).1
      unfold bigE bigX; rw [e2]; rfl
    rw [e1]; rfl
  obtain ⟨c1,-,c3⟩ := b1 hpos
  have et : ∀ k, (entryData c b (L.cut c z)).2.2 k = (L.cut c z).2.2 (some b) k := fun k => normalTree_fresh _ (hfr k) _
  have em : (entryData c b (L.cut c z)).2.1 = (L.cut c z).2.1 (some b) := funext fun k => normalMode_fresh _ (hfr k)
  have := entry_build (e := entryData c b (L.cut c z)) (x := blockAt L c b z) rfl
    (fun k => by rw [et]; exact (b2 k (hfr k)).1) (by rw [et]; exact b3 (hfr 0))
    (fun v hv => by rw [em]; exact (b2 0 (hfr 0)).2 v (by rw [← et]; exact hv)) (fun k a ha => by rw [et]; exact (b4 k).2 (hfr k) a ha) c1 c3
  rwa [em] at this

/-- **The law of the costs given the modes, the source and the view.** -/
theorem cost_joint {i : ℕ} (h : c.rows[b] = [.terminal i]) {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u)) (hΨ : Rootless Ψ)
    {u : ℕ → (ℕ → ℝ) × (ℕ → ℝ)} (hF : ∀ j, F j c b = readerOf Ψ (u j) c b)
    (hR : L7_15_readers) (hf : U7_4_factorization_actual) (h16 : L7_16_actual) (hcomplete : CompletionLimitExists)
    (hex : IsBlockExtraction p F L) (hc : c.Separable) (bound : ℕ) [IsFiniteMeasure (L.reference c b)] {V : Set (ℕ → ℝ≥0∞)} (hV : MeasurableSet V)
    (hs : Measurable (scaleParameter c b)) {E : Set ((ℕ → EntryMode) × Seen × ℝ)} (hE : MeasurableSet E) :
    limitChartMeasure p c bound {z | blockAt L c b z ∈ Pos ∧ costsOf (L.actual c b z).2 ∈ V ∧
        ((L.cut c z).2.1 (some b),seenX (blockAt L c b z),srcX (blockAt L c b z)) ∈ E} =
      ∫⁻ z in {z | blockAt L c b z ∈ Pos ∧ ((L.cut c z).2.1 (some b),seenX (blockAt L c b z),srcX (blockAt L c b z)) ∈ E},
        costKernel (L.reference c b) (seenX (blockAt L c b z)) V ∂limitChartMeasure p c bound := by
  have hfin := finite_limitChart (c := c) hex bound
  have hw : S03.WeakLimit (fun j => referencePairLaw c b (p.scale j) (readerOf Ψ (u j) c b)) (L.reference c b) := by
    have := (hex.2.2.1 c b).2
    simp only [hF] at this
    exact this
  set Q := limitChartMeasure p c bound
  have mb := block_measurable hex hs
  have mm : Measurable fun z => (L.cut c z).2.1 (some b) := (measurable_pi_apply _).comp (hex.2.2.2.2.1 c).snd.fst
  have mk : Measurable fun x : Block => costKernel (L.reference c b) (seenX x) V := (Kernel.measurable_coe _ hV).comp seenX_continuous.measurable
  have ms : Measurable fun x : Block => (seenX x,srcX x) := seenX_continuous.measurable.prodMk srcX_continuous.measurable
  let f : Ω × MosaicMarks → (ℕ → EntryMode) × Seen × ℝ := fun z => ((L.cut c z).2.1 (some b),seenX (blockAt L c b z),srcX (blockAt L c b z))
  have mf : Measurable f := mm.prodMk (ms.comp mb)
  have mV : MeasurableSet {z | blockAt L c b z ∈ Pos ∧ costsOf (L.actual c b z).2 ∈ V} :=
    (mb pos_measurable).inter ((costs_continuous.measurable.comp mb) hV)
  have mP : MeasurableSet {z | blockAt L c b z ∈ Pos} := mb pos_measurable
  let ν₁ := (Q.restrict {z | blockAt L c b z ∈ Pos ∧ costsOf (L.actual c b z).2 ∈ V}).map f
  let ν₂ := ((Q.restrict {z | blockAt L c b z ∈ Pos}).withDensity fun z => costKernel (L.reference c b) (seenX (blockAt L c b z)) V).map f
  have hν : ν₁ = ν₂ := by
    have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_prod fun {A H} hA hH => ?_
    let A' : Set OutsideData := {o | o.2.1 b.val ∈ A}
    have hA' : MeasurableSet A' := ((measurable_pi_apply b.val).comp measurable_snd.fst) hA
    have eA : ∀ z, (outsideOf c (L.cut c z)).2.1 b.val = (L.cut c z).2.1 (some b) := fun z => by
      unfold outsideOf; simp
    obtain ⟨d,hdm,hd⟩ := transfer hR hf h16 hcomplete hex hc b bound hA'
    let g : Seen × ℝ → ℝ≥0∞ := fun q => d q.1.1 * H.indicator (fun _ => 1) q
    have hg : Measurable g := (hdm.comp measurable_fst.fst).mul (measurable_const.indicator hH)
    have w1 := cost_weight h hm hex.1.1.1 hw hΨ hV hg
    let G₁ : Block → ℝ≥0∞ := Pos.indicator fun x => H.indicator (fun _ => 1) (seenX x,srcX x) * one V (costsOf x.2)
    let G₂ : Block → ℝ≥0∞ := Pos.indicator fun x => H.indicator (fun _ => 1) (seenX x,srcX x) * costKernel (L.reference c b) (seenX x) V
    have mH : Measurable fun x : Block => H.indicator (fun _ => (1:ℝ≥0∞)) (seenX x,srcX x) := (measurable_const.indicator hH).comp ms
    have m1 : Measurable G₁ := (mH.mul ((one_measurable hV).comp costs_continuous.measurable)).indicator pos_measurable
    have m2 : Measurable G₂ := (mH.mul mk).indicator pos_measurable
    have pull : ∀ K : Block → ℝ≥0∞, ∫⁻ x, d x.1 * Pos.indicator (fun x => H.indicator (fun _ => 1) (seenX x,srcX x) * K x) x ∂L.reference c b =
        ∫⁻ x in Pos, g (seenX x,srcX x) * K x ∂L.reference c b := fun K => by
      rw [← lintegral_indicator pos_measurable]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Pos
      · rw [indicator_of_mem hx, indicator_of_mem hx, ← mul_assoc]; rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    have key : ∫⁻ z in (fun z => outsideOf c (L.cut c z)) ⁻¹' A', G₁ (blockAt L c b z) ∂Q =
        ∫⁻ z in (fun z => outsideOf c (L.cut c z)) ⁻¹' A', G₂ (blockAt L c b z) ∂Q := by
      rw [hd G₁ m1, hd G₂ m2]
      exact (pull _).trans (w1.trans (pull _).symm)
    have mO : MeasurableSet ((fun z => outsideOf c (L.cut c z)) ⁻¹' A') := out_measurable hex hA'
    rw [Measure.map_apply mf (hA.prod hH), Measure.map_apply mf (hA.prod hH), Measure.restrict_apply (mf (hA.prod hH)),
      withDensity_apply _ (mf (hA.prod hH)), Measure.restrict_restrict (mf (hA.prod hH))]
    refine Eq.trans ?_ (key.trans ?_)
    · rw [← lintegral_indicator mO, ← lintegral_indicator_one ((mf (hA.prod hH)).inter mV)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ (fun z => outsideOf c (L.cut c z)) ⁻¹' A'
      · have hz' : (L.cut c z).2.1 (some b) ∈ A := by rw [← eA]; exact hz
        rw [indicator_of_mem hz]
        by_cases hp : blockAt L c b z ∈ Pos
        · by_cases hh : (seenX (blockAt L c b z),srcX (blockAt L c b z)) ∈ H
          · by_cases hv : costsOf (L.actual c b z).2 ∈ V
            · rw [indicator_of_mem (show z ∈ f ⁻¹' A ×ˢ H ∩ {z | blockAt L c b z ∈ Pos ∧ costsOf (L.actual c b z).2 ∈ V} from ⟨⟨hz',hh⟩,hp,hv⟩)]
              simp only [G₁, indicator_of_mem hp, indicator_of_mem hh, one_mul]
              exact (indicator_of_mem (s := V) (show costsOf (blockAt L c b z).2 ∈ V from hv) (fun _ => (1:ℝ≥0∞))).symm
            · rw [indicator_of_notMem (show z ∉ f ⁻¹' A ×ˢ H ∩ {z | blockAt L c b z ∈ Pos ∧ costsOf (L.actual c b z).2 ∈ V} from fun h => hv h.2.2)]
              simp only [G₁, indicator_of_mem hp, one]
              rw [indicator_of_notMem (show costsOf (blockAt L c b z).2 ∉ V from hv), mul_zero]
          · rw [indicator_of_notMem (show z ∉ f ⁻¹' A ×ˢ H ∩ _ from fun h => hh h.1.2)]
            simp only [G₁, indicator_of_mem hp, indicator_of_notMem hh, zero_mul]
        · rw [indicator_of_notMem (show z ∉ f ⁻¹' A ×ˢ H ∩ _ from fun h => hp h.2.1)]
          simp only [G₁, indicator_of_notMem hp]
      · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ f ⁻¹' A ×ˢ H ∩ _ from fun h => hz (by
          change (outsideOf c (L.cut c z)).2.1 b.val ∈ A
          rw [eA]; exact h.1.1))]
    · rw [← lintegral_indicator mO, ← lintegral_indicator ((mf (hA.prod hH)).inter mP)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ (fun z => outsideOf c (L.cut c z)) ⁻¹' A'
      · have hz' : (L.cut c z).2.1 (some b) ∈ A := by rw [← eA]; exact hz
        rw [indicator_of_mem hz]
        by_cases hp : blockAt L c b z ∈ Pos
        · by_cases hh : (seenX (blockAt L c b z),srcX (blockAt L c b z)) ∈ H
          · rw [indicator_of_mem (show z ∈ f ⁻¹' A ×ˢ H ∩ {z | blockAt L c b z ∈ Pos} from ⟨⟨hz',hh⟩,hp⟩)]
            simp only [G₂, indicator_of_mem hp, indicator_of_mem hh, one_mul]
          · rw [indicator_of_notMem (show z ∉ f ⁻¹' A ×ˢ H ∩ _ from fun h => hh h.1.2)]
            simp only [G₂, indicator_of_mem hp, indicator_of_notMem hh, zero_mul]
        · rw [indicator_of_notMem (show z ∉ f ⁻¹' A ×ˢ H ∩ _ from fun h => hp h.2)]
          simp only [G₂, indicator_of_notMem hp]
      · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ f ⁻¹' A ×ˢ H ∩ _ from fun h => hz (by
          change (outsideOf c (L.cut c z)).2.1 b.val ∈ A
          rw [eA]; exact h.1.1))]
  have h2 := congrArg (fun ν : Measure _ => ν E) hν
  dsimp only [ν₁, ν₂] at h2
  rw [Measure.map_apply mf hE, Measure.map_apply mf hE, Measure.restrict_apply (mf hE), withDensity_apply _ (mf hE), Measure.restrict_restrict (mf hE)] at h2
  have s1 : f ⁻¹' E ∩ {z | blockAt L c b z ∈ Pos ∧ costsOf (L.actual c b z).2 ∈ V} = {z | blockAt L c b z ∈ Pos ∧ costsOf (L.actual c b z).2 ∈ V ∧ f z ∈ E} := by
    ext z; exact Iff.intro (fun h => And.intro h.2.1 (And.intro h.2.2 h.1)) (fun h => And.intro h.2.2 (And.intro h.1 h.2.1))
  have s2 : f ⁻¹' E ∩ {z | blockAt L c b z ∈ Pos} = {z | blockAt L c b z ∈ Pos ∧ f z ∈ E} := by
    ext z; exact and_comm
  rw [s1, s2] at h2
  exact h2

end CriticalFK.P1949
