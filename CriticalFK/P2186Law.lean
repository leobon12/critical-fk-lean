import CriticalFK.P1677
import CriticalFK.P1679
import CriticalFK.P1678Final
import CriticalFK.P1682Disc

/-! P2186, part 2: a fixed level is almost surely no value and no left limit of a side of a caller, between the start and the end. For the raw path this is the polarity of points (`P1644.avoid_level`, `no_return`);
it goes to the corner path by `P149.corner_prefix_avoids`, to the split by a mixture, and to every caller by `P1645.ChainLaw` (the unit of the caller is given by the paths above it). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2186
open S08 S07 I01 P1645 P143 P1644
open P1153 (path tot)

/-- The level c is taken by a side after the start and before the end. -/
def Hit (c : ℝ) (w : S12.SidePath) : Prop := ∃ t : ℝ≥0, (0 < t ∧ 0 < tot w t) ∧ ∃ i, Val (side w i).val t c

theorem hit_null (c : ℝ) (μ : Measure S12.SidePath) [SFinite μ] : NullMeasurableSet {w | Hit c w} μ := by
  have hk : ∀ i, Measurable fun q : S12.SidePath × ℝ≥0 => side q.1 i := fun i => (measurable_pi_apply i).comp (measurable_side.comp measurable_fst)
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ (E := {q : S12.SidePath × ℝ≥0 | (0 < q.2 ∧ 0 < tot q.1 q.2) ∧ ∃ i, Val (side q.1 i).val q.2 c}) ?_
  refine ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_const ((meas_val (hk 0) measurable_snd).add (meas_val (hk 1) measurable_snd)))).inter ?_
  change MeasurableSet {q : S12.SidePath × ℝ≥0 | ∃ i, Val (side q.1 i).val q.2 c}
  simp only [ofPred_exists]
  exact .iUnion fun i => meas_Val (hk i) measurable_snd measurable_const

/-- The level c is taken after the start and before H, by the path of the pair. -/
def Near (c : ℝ) (H : ℝ≥0) (w : RawPath) : Prop := ∃ t : ℝ≥0, (0 < t ∧ t < H) ∧ ∃ i, Val (two w i).val t c

theorem near_null (c : ℝ) (H : ℝ≥0) (μ : Measure RawPath) [SFinite μ] : NullMeasurableSet {w | Near c H w} μ := by
  have hk : ∀ i, Measurable fun q : RawPath × ℝ≥0 => two q.1 i := fun i => (measurable_pi_apply i).comp (measurable_two.comp measurable_fst)
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ (E := {q : RawPath × ℝ≥0 | (0 < q.2 ∧ q.2 < H) ∧ ∃ i, Val (two q.1 i).val q.2 c}) ?_
  refine ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)).inter ?_
  change MeasurableSet {q : RawPath × ℝ≥0 | ∃ i, Val (two q.1 i).val q.2 c}
  simp only [ofPred_exists]
  exact .iUnion fun i => meas_Val (hk i) measurable_snd measurable_const

theorem raw_miss {P : Measure RawPath} (hP : IsRawCauchyLaw P) (c : ℝ) : ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → ∀ i, ¬ Val (two w i).val t c := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have := hμ.prob
  have one : ∀ᵐ w ∂μ, ∀ t : ℝ≥0, 0 < t → ¬ Val w.val t c := by
    by_cases hc : c = 0
    · subst hc; exact no_return hμ
    · exact (avoid_level hμ hc).mono fun w hw t _ => hw t
  filter_upwards [hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae one), hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae one)] with w h1 h2 t ht i
  fin_cases i
  · exact h1 t ht
  · exact h2 t ht

theorem corner_miss {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) : ∀ᵐ v ∂cornerLaw z, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < v.1 → ∀ i, ¬ Val (two v.2 i).val t c := by
  obtain ⟨hP, hL⟩ := P149.L5_1_of
  obtain ⟨hQ, -, -⟩ := hL z hz
  have h1 : ∀ᵐ v ∂cornerLaw z, ∀ n : ℕ, (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) < v.1 → P145.stopPath (TopologicalSpace.denseSeq ℝ≥0 n) v.2 ∉ {w : RawPath | Near c (TopologicalSpace.denseSeq ℝ≥0 n) w} := by
    refine ae_all_iff.2 fun n => P149.corner_prefix_avoids hQ _ (fun μ _ => near_null c _ μ) ?_
    filter_upwards [ae_all_iff.2 fun i : Fin 2 => raw_miss hP (-![z.1, z.2] i + c)] with w hw
    rintro ⟨t, ⟨h1, h2⟩, i, h3⟩
    refine hw i t h1 i (Sh.val (q := TopologicalSpace.denseSeq ℝ≥0 n) (f := (two (P145.stopPath (TopologicalSpace.denseSeq ℝ≥0 n) (P145.shiftPath z w)) i).val) (fun r hr => ?_) (two _ i).property h2 h3)
    have e : (P145.stopPath (TopologicalSpace.denseSeq ℝ≥0 n) (P145.shiftPath z w)).val r = z + w.val r := by
      change z + w.val (min r _) = _; rw [min_eq_left hr.le]
    fin_cases i
    · change (w.val r).1 = -z.1 + ((P145.stopPath (TopologicalSpace.denseSeq ℝ≥0 n) (P145.shiftPath z w)).val r).1
      rw [e]; simp
    · change (w.val r).2 = -z.2 + ((P145.stopPath (TopologicalSpace.denseSeq ℝ≥0 n) (P145.shiftPath z w)).val r).2
      rw [e]; simp
  filter_upwards [h1] with v hv t h0 ht i hi
  obtain ⟨n, h2, h3⟩ := exists_dn ht
  refine hv n h3 ⟨t, ⟨h0, h2⟩, i, ?_⟩
  have hs : ∀ r < TopologicalSpace.denseSeq ℝ≥0 n, (P145.stopPath (TopologicalSpace.denseSeq ℝ≥0 n) v.2).val r = (0 : ℝ × ℝ) + v.2.val r := fun r hr => by
    rw [zero_add]; change v.2.val (min r _) = _; rw [min_eq_left hr.le]
  have := (sh_two hs i).val (two v.2 i).property h2 hi
  have e : (![(0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2] i : ℝ) = 0 := by fin_cases i <;> rfl
  rwa [e, zero_add] at this

/-- One path of the split, in any unit. -/
theorem split_miss (L c : ℝ) : ∀ᵐ v ∂uniformSplitLaw 1, ¬ Hit c (P661.limPath v L) := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf : IsFiniteMeasure (uniformSplitLaw 1) := by
    refine ⟨?_⟩
    rw [uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
    calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
      _ < ⊤ := by simp
  have hn : NullMeasurableSet {v | ¬ Hit c (P661.limPath v L)} (uniformSplitLaw 1) :=
    ((hit_null c ((uniformSplitLaw 1).map fun v => P661.limPath v L)).preimage ⟨P1677.measurable_lim L, Measure.AbsolutelyContinuous.rfl⟩).compl
  refine ae_mix hk.aemeasurable hn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
  filter_upwards [corner_miss hz (c / L), (P149.L5_1_of.2 _ hz).2.1] with v h1 hr
  rintro ⟨t, ⟨h0, h2⟩, i, h3⟩
  rw [P1677.tot_limPath] at h2
  rcases le_or_gt L 0 with hL | hL
  · have e : P1677.fac L * t = 0 := by rw [P1677.fac, Real.toNNReal_of_nonpos (inv_nonpos.2 hL), zero_mul]
    have hq := hr.2.2.2.1 0 (by exact_mod_cast hr.1)
    rw [e] at h2
    have h4 : 0 < (v.2.val 0).1 := hq.1
    have h5 : 0 < (v.2.val 0).2 := hq.2
    nlinarith
  · have h4 : ((P1677.fac L * t : ℝ≥0) : ℝ≥0∞) < v.1 := by
      by_contra hn
      rw [hr.2.2.2.2.2.1 _ (not_lt.1 hn)] at h2
      simp at h2
    have D : Dil L (P1677.fac L) (two v.2 i).val (side (P661.limPath v L) i).val :=
      ⟨hL, P1677.fac_pos hL, fun t => by fin_cases i <;> rfl, (two v.2 i).property⟩
    exact h1 _ (mul_pos (P1677.fac_pos hL) h0) h4 i (D.val h3)

/-- **Every caller misses the level c.** -/
theorem caller_miss (hC : ChainLaw) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law] (hp : P965.Extraction p) (hm : HasMosaicLimits p) (b : S12.Address) (c : ℝ) :
    ∀ᵐ ω ∂p.law, ¬ Hit c (path (P661.nodePart ((p.limit ω).tree b))) := by
  obtain ⟨s, a, rfl⟩ : ∃ s a, S48.sideAddress s a = b := ⟨_, _, P661.sideAddress_sideOf b⟩
  obtain ⟨a1, a2, a3, -, a5⟩ := hC Ω p hp hm s a
  have hf : IsFiniteMeasure (uniformSplitLaw 1) := by
    have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
    refine ⟨?_⟩
    rw [uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
    calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
      _ < ⊤ := by simp
  set ρ := p.law.map fun ω => (above (p.limit ω) s a, (p.limit ω).sources (Encodable.encode (S48.sideAddress s a))) with hρ
  have hρf : IsFiniteMeasure ρ := inferInstance
  let g : ((((Fin a.length → S12.SidePath) × (Fin a.length → ℝ) × ℝ) × ℝ) × CornerPath) → (((Fin a.length → S12.SidePath) × (Fin a.length → ℝ) × ℝ) × ℝ) × S12.SidePath :=
    fun q => (q.1, P661.limPath q.2 q.1.1.2.2)
  have mg : Measurable g := measurable_fst.prodMk (limPath_measurable.comp (measurable_snd.prodMk measurable_fst.fst.snd.snd))
  have mB : NullMeasurableSet {y : (((Fin a.length → S12.SidePath) × (Fin a.length → ℝ) × ℝ) × ℝ) × S12.SidePath | Hit c y.2} ((ρ.prod (uniformSplitLaw 1)).map g) :=
    (hit_null c (((ρ.prod (uniformSplitLaw 1)).map g).map Prod.snd)).preimage ⟨measurable_snd, Measure.AbsolutelyContinuous.rfl⟩
  have h1 : ∀ᵐ y ∂(ρ.prod (uniformSplitLaw 1)).map g, y ∉ {y : (((Fin a.length → S12.SidePath) × (Fin a.length → ℝ) × ℝ) × ℝ) × S12.SidePath | Hit c y.2} := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [Measure.map_apply₀ mg.aemeasurable mB]
    refine measure_eq_zero_iff_ae_notMem.2 (ae_swap (mB.preimage ⟨mg, Measure.AbsolutelyContinuous.rfl⟩) (.of_forall fun r => ?_))
    exact split_miss r.1.2.2 c
  exact ae_of_ae_map ((a1.prodMk a2).prodMk a3) (a5.ae_le h1)

end CriticalFK.P2186
#print axioms CriticalFK.P2186.caller_miss
