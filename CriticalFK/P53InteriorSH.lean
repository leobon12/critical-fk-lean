import CriticalFK.P52RandomField
import CriticalFK.P53TransferAssembly
import CriticalFK.P05Ceiling

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53.Interior
open S01 MoT.S03A2 P52

def shMeasure {U : Window} (ε : ℝ) (h : Fld U) : Measure ℂ :=
  densityMeasure U (fun z => Real.sqrt (Real.log (1 / ε)) * additiveDensity h ε z)

def shLimit {U : Window} (h : Fld U) : Measure ℂ :=
  ENNReal.ofReal (Real.sqrt (2 / Real.pi)) • criticalChaos h

theorem measurable_shMeasure (U : Window) (ε : ℝ) :
    Measurable (shMeasure ε : Fld U → Measure ℂ) :=
  measurable_densityMeasure U ((measurable_additiveDensity U ε).const_mul _)

theorem measurable_shLimit (U : Window) : Measurable (shLimit : Fld U → Measure ℂ) :=
  by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [shLimit, Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe hB).comp (measurable_criticalChaos U)).const_mul _

theorem shLimit_local {U : Window} (h : Fld U) : LocalMeasure U (shLimit h) := by
  refine ⟨?_, fun K hK hKU => ?_⟩
  · simp [shLimit, Measure.smul_apply, (criticalChaos_localMeasure h).1]
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((criticalChaos_localMeasure h).2 K hK hKU)

theorem shLimit_integral {U : Window} (h : Fld U) (f : ℂ → ℝ) :
    (∫ z, f z ∂shLimit h) = Real.sqrt (2 / Real.pi) * ∫ z, f z ∂criticalChaos h := by
  simp only [shLimit, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]

def SHGood {U : Window} (a : ℕ → ℝ) (h : Fld U) : Prop :=
  Lib.N76_1Fin.CircleGood h ∧ P47.CriticalGood h ∧
    Vg (points U) (fun n => shMeasure (a n) h) (shLimit h)

theorem shGood_add {U : Window} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) {h : Fld U} (H : SHGood a h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : SHGood a (h + regular U u) := by
  have hp := circleGood_patch H.1
  refine ⟨circleGood_add H.1 hu, P47.criticalGood_add H.2.1 hu, ?_⟩
  have he : shLimit (h + regular U u) =
      (shLimit h).withDensity (fun z => ENNReal.ofReal (Real.exp (2 * u z))) := by
    rw [shLimit, P47.criticalChaos_eq (P47.sequenceLimit_add H.2.1.1 H.2.1.2.2 hu)]
    exact (withDensity_smul_measure _ _).symm
  rw [he]
  exact H.2.2.weyl U.isOpen (hu.const_mul 2).rexp (fun _ => Real.exp_nonneg _)
    (density_locFin hp ha (fun n => Real.sqrt (Real.log (1 / a n)))).1
    (scaled_additive_near hp hu ha _ (fun n => Real.sqrt_nonneg _))

theorem disk_shGood (hE : E2_1) (hSH : U2_1_SHZero) (z : ℂ) {r : ℝ} (hr : 0 < r)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ h ∂diskLaw z r, SHGood (a ∘ ns) h := by
  letI := disk_probability z hr
  obtain ⟨F, hFc, hFt, hF⟩ := QLE.Xa.exists_family (diskWindow z r).isOpen
  haveI : Countable F := hFc.to_subtype
  have ht (f : F) : TendstoInMeasure (diskLaw z r)
      (fun n h => Real.sqrt (Real.log (1 / a n)) * additivePair h (a n) f.1) atTop
      (fun h => Real.sqrt (2 / Real.pi) * ∫ z, f.1 z ∂criticalChaos h) :=
    ((hSH z r hr ⟨f.1, (hFt _ f.2).1⟩ (hFt _ f.2).2).1).comp ha
  obtain ⟨ns, hns, hn⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all ht
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hn, disk_circleGood z hr,
    P47.criticalGood_gff hE (P47.disk_gff z r)] with h hn hc hg
  refine ⟨hc, hg, hF _ _ ?_ (shLimit_local h).1
    (fun K hKU hK => (shLimit_local h).2 K hK hKU) ?_⟩
  · exact (density_locFin (circleGood_patch hc) (ha.comp hns.tendsto_atTop) _).1
  · intro f hf
    have he (n : ℕ) := scaled_additive_integral h (a (ns n)) (Real.sqrt (Real.log (1 / a (ns n)))) (Real.sqrt_nonneg _)
      ⟨f, (hFt f hf).1⟩ (hFt f hf).2
    simp only [ContinuousMap.coe_mk] at he
    simpa only [shMeasure, Function.comp_apply, he, shLimit_integral] using hn ⟨f, hf⟩

theorem dom_shGood (hE : E2_1) (hSH : U2_1_SHZero)
    {z : ℂ} {r : ℝ} {P : Measure (Fld (ballW z r))} (HD : DomGFF (ballW z r) P)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ h ∂P, SHGood (a ∘ ns) h := by
  by_cases hr : 0 < r
  · obtain ⟨ns, hns, hn⟩ := disk_shGood hE hSH z hr ha
    refine ⟨ns, hns, ?_⟩
    haveI : LocallyCompactSpace (points (ballW z r)) := (ballW z r).isOpen.locallyCompactSpace
    have hadd : ∀ (h : Fld (ballW z r)) (u : ℂ → ℝ),
        ContinuousOn u (points (ballW z r)) → SHGood (a ∘ ns) h →
          SHGood (a ∘ ns) (h + regular (ballW z r) u) :=
      fun h u hu hh => shGood_add (ha.comp hns.tendsto_atTop) hh hu
    apply dom_event (A := points (ballW z r)) (E := id) (Good := SHGood (a ∘ ns))
      (ballW z r).isOpen.measurableSet subset_rfl subset_closure measurable_id hadd _ HD
    intro Ω _ Q Z hZ
    have hz := (S03S2.gff_iff_zb.mp hZ).2
    have he : Q.map Z = diskLaw z r := Lib.N25_2.map_eq_gffLaw_zero
      (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hz
    rw [← he] at hn
    exact ae_of_ae_map hz.measurable.aemeasurable hn
  · have he : points (ballW z r) = ∅ := Metric.ball_eq_empty.mpr (le_of_not_gt hr)
    refine ⟨id, strictMono_id, ?_⟩
    filter_upwards [P47.criticalGood_dom hE HD] with h hh
    refine ⟨circleGood_empty he h, hh, ?_⟩
    have h0 := P47.measure_eq_zero_of_empty he (shLimit_local h)
    simp only [shMeasure, densityMeasure_empty he, h0]
    exact ⟨by simp, by simp, fun _ _ _ _ => tendsto_const_nhds⟩

theorem dom_sh (hE : E2_1) (hSH : U2_1_SHZero)
    {z : ℂ} {r : ℝ} {P : Measure (Fld (ballW z r))} [IsFiniteMeasure P]
    (HD : DomGFF (ballW z r) P) (φ : C(ℂ, ℝ)) (hφ : TestIn (ballW z r) φ) :
    TendstoInMeasure P (fun ε h => shPair φ ε h) (𝓝[>] 0)
      (fun h => Real.sqrt (2 / Real.pi) * critPair φ h) := by
  have ht : LocalWeakInProbability P (𝓝[>] (0 : ℝ)) (ballW z r) shMeasure shLimit := by
    apply localWeak_density_of_subseq (measurable_shMeasure _) (measurable_shLimit _)
    intro a ha
    obtain ⟨ns, hns, hn⟩ := dom_shGood hE hSH HD ha
    exact ⟨ns, hns, hn.mono fun h hh => hh.2.2⟩
  simpa only [shMeasure, scaled_additive_integral _ _ _ (Real.sqrt_nonneg _) φ hφ,
    shLimit_integral, shPair, critPair] using (ht φ hφ).2.2

end CriticalFK.P53.Interior
