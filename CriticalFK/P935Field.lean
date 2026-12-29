import CriticalFK.P616Last
import CriticalFK.P616Path
import CriticalFK.P616Area
import CriticalFK.P626Area
import CriticalFK.P626Good
import CriticalFK.P791Good
import CriticalFK.P602Base
import CriticalFK.P935Loops

/-! P935 (4), deterministic part and tails: the field of the turned disk in the window, areas of the windows, the last time is measurable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P935
open S49 P616 P723

theorem conf_turn (θ : ℝ) : Conf (fun z => turnC θ * z) pWin pWin := P612.rotation_conf (turnC_norm θ)

theorem turnBy_def (θ : ℝ) (h : PField) : turnBy 2 θ h = chg 2 pWin (fun z => turnC θ * z) h := rfl

/-- The field clause of `Seen`. -/
theorem seen_field {K T θ : ℝ} (hK : K ≤ T) (h : PField) :
    chg 2 (coreWin K) (dil T) (turnBy 2 θ h) = chg 2 (coreWin K) (fun z => turnC θ * expC (-T) * z) h := by
  rw [turnBy_def, chg_comp 2 (conf_turn θ) (conf_core hK)]
  congr 1
  funext z
  exact (mul_assoc _ _ _).symm

theorem conf_seen {K T : ℝ} (θ : ℝ) (hK : K ≤ T) : Conf (fun z => turnC θ * expC (-T) * z) (coreWin K) pWin := by
  have h1 := conf_turn θ
  have h2 := conf_core hK
  have e : (fun z => turnC θ * expC (-T) * z) = (fun z => turnC θ * z) ∘ dil T := by
    funext z; exact mul_assoc _ _ _
  rw [e]
  exact ⟨h1.diff.comp h2.diff h2.maps, h1.inj.comp h2.inj h2.maps, h1.maps.comp h2.maps⟩

theorem mass_chg_le {V : Window} {f : ℂ → ℂ} {h : PField} (hg : P47.CriticalGood h) (hf : Conf f V pWin) : mass 2 (chg 2 V f h) ≤ mass 2 h := by
  unfold S49.mass
  rw [P626.critical_area_total hf hg]
  exact measure_mono (subset_univ _)

theorem mass_turn {h : PField} (hg : P47.CriticalGood h) (θ : ℝ) : mass 2 (turnBy 2 θ h) = mass 2 h := by
  have himg : (fun z => turnC θ * z) '' points pWin = points pWin := by
    refine Subset.antisymm (conf_turn θ).maps.image_subset fun z hz => ?_
    refine ⟨(turnC θ)⁻¹ * z, ?_, mul_inv_cancel_left₀ (turnC_ne θ) z⟩
    have hi : ‖(turnC θ)⁻¹‖ = 1 := by rw [norm_inv, turnC_norm, inv_one]
    exact (P612.rotation_conf hi).maps hz
  unfold S49.mass
  rw [turnBy_def, P626.critical_area_total (conf_turn θ) hg, himg, P291.area_two]
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  have := (P47.criticalChaos_local h).1
  calc _ ≤ S01.criticalChaos h (points pWin ∪ (points pWin)ᶜ) := measure_mono (by rw [union_compl_self])
    _ ≤ _ := (measure_union_le _ _).trans (by rw [this, add_zero])

theorem mass_core {y : CField} (hy : 0 < mass 2 y) (K : ℝ) :
    mass 2 (restrictField (coreWin K) y) = S01.criticalChaos y (points (coreWin K)) := by
  have hn : S01.criticalChaos y ≠ 0 := fun h => by
    unfold S49.mass at hy
    rw [P291.area_two, h] at hy; exact lt_irrefl _ hy
  unfold S49.mass
  rw [P291.area_two, P54.criticalChaos_restrict_nonzero (core_le K) hn, Measure.restrict_apply_univ]

/-! ## The sphere far out -/

theorem height_box (m : ℝ) : heightLaw {q | |q.1| ≤ m} = ENNReal.ofReal (4 * m) := by
  have e : {q : ℝ × S01.ShapeSample | |q.1| ≤ m} = Icc (-m) m ×ˢ univ := by
    ext q; simp [abs_le]
  rw [e, heightLaw, Measure.prod_prod, measure_univ, mul_one, Measure.smul_apply, Real.volume_Icc, smul_eq_mul,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
  congr 1; ring

theorem measurable_box (m : ℝ) : MeasurableSet {q : ℝ × S01.ShapeSample | |q.1| ≤ m} :=
  measurableSet_le measurable_fst.abs measurable_const

/-- The sphere has little area outside `e^K`. -/
theorem sphere_tail (ht : E1_twoEnded) {m δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ K₀ : ℝ, ∀ K ≥ K₀,
    heightLaw {q | |q.1| ≤ m ∧ S01.criticalChaos (twoEndedAt q) (points (coreWin K)) + ENNReal.ofReal δ < mass 2 (twoEndedAt q)} ≤
      ENNReal.ofReal ε := by
  let E : ℝ → Set (ℝ × S01.ShapeSample) := fun K =>
    {q | |q.1| ≤ m ∧ S01.criticalChaos (twoEndedAt q) (points (coreWin K)) + ENNReal.ofReal δ < mass 2 (twoEndedAt q)}
  have hcore : ∀ {K K' : ℝ}, K ≤ K' → points (coreWin K) ⊆ points (coreWin K') := fun h z hz =>
    mem_core.2 ⟨(mem_core.1 hz).1, (mem_core.1 hz).2.trans_le (Real.exp_le_exp.2 h)⟩
  have hanti : Antitone E := fun K K' h q hq => ⟨hq.1, lt_of_le_of_lt (by gcongr; exact hcore h) hq.2⟩
  have hmeas : ∀ K, MeasurableSet (E K) := fun K => (measurable_box m).inter (measurableSet_lt
    (((Measure.measurable_coe (coreWin K).isOpen.measurableSet).comp ((P53.measurable_criticalChaos deletedPlane).comp P602.measurable_twoEndedAt)).add_const _)
    (P602.measurable_mass.comp P602.measurable_twoEndedAt))
  have hfin : ∀ᵐ q ∂heightLaw, mass 2 (twoEndedAt q) < ⊤ :=
    (ae_of_ae_map P602.measurable_twoEndedAt.aemeasurable (show ∀ᵐ h ∂heightLaw.map twoEndedAt, _ from ht.2.2.2.1)).mono fun _ h => h.2
  have hgood : ∀ᵐ q ∂heightLaw, P47.CriticalGood (twoEndedAt q) :=
    ae_of_ae_map P602.measurable_twoEndedAt.aemeasurable (show ∀ᵐ h ∂heightLaw.map twoEndedAt, _ from P791.twoEnded_good)
  have hnull : heightLaw (⋂ n : ℕ, E n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hfin, hgood] with q h1 h2 hq
    set μ := S01.criticalChaos (twoEndedAt q)
    have hm : mass 2 (twoEndedAt q) = μ univ := by unfold S49.mass; rw [P291.area_two]
    have hU : (⋃ n : ℕ, points (coreWin n)) = ({0} : Set ℂ)ᶜ := by
      ext z
      simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff]
      refine ⟨fun ⟨n, hn⟩ => (mem_core.1 hn).1, fun hz => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
      exact ⟨n, mem_core.2 ⟨hz, hn.trans (by linarith [Real.add_one_le_exp (n : ℝ)])⟩⟩
    have hmon : Monotone fun n : ℕ => points (coreWin n) := fun a b h => hcore (Nat.cast_le.2 h)
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmon
    have h0 : μ {0} = 0 := h2.2.1.2.1 0
    have hu : μ ({0} : Set ℂ)ᶜ = μ univ := by
      rw [← union_compl_self ({0} : Set ℂ)]
      refine le_antisymm (measure_mono subset_union_right) ((measure_union_le _ _).trans (by rw [h0, zero_add]))
    rw [hU, hu] at ht
    rw [hm] at h1
    have hlt : ∀ n : ℕ, μ (points (coreWin n)) + ENNReal.ofReal δ ≤ μ univ := fun n => by
      have := (mem_iInter.1 hq n).2
      rw [hm] at this; exact this.le
    have h3 : μ univ + ENNReal.ofReal δ ≤ μ univ := le_of_tendsto' (ht.add_const _) hlt
    exact absurd h3 (not_le.2 (ENNReal.lt_add_right h1.ne (ENNReal.ofReal_pos.2 hδ).ne'))
  have hbox : heightLaw (E ((0 : ℕ) : ℝ)) < ⊤ := by
    have h1 : heightLaw (E ((0 : ℕ) : ℝ)) ≤ heightLaw {q | |q.1| ≤ m} := measure_mono fun q hq => hq.1
    exact h1.trans_lt (by rw [height_box]; exact ENNReal.ofReal_lt_top)
  have hlim := tendsto_measure_iInter_atTop (μ := heightLaw) (s := fun n : ℕ => E n) (fun n => (hmeas n).nullMeasurableSet)
    (fun a b h => hanti (Nat.cast_le.2 h)) ⟨0, hbox.ne⟩
  rw [hnull] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨n, fun K hK => (measure_mono (hanti hK)).trans hn⟩

/-- Heights are bounded when the area is in a compact window. -/
theorem height_tail (ht : E1_twoEnded) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ m : ℝ, 0 < m ∧
    heightLaw {q | m < |q.1| ∧ mass 2 (twoEndedAt q) ∈ areaWin a} ≤ ENNReal.ofReal ε := by
  let E : ℕ → Set (ℝ × S01.ShapeSample) := fun n => {q | (n : ℝ) + 1 < |q.1| ∧ mass 2 (twoEndedAt q) ∈ areaWin a}
  have mA : MeasurableSet {q : ℝ × S01.ShapeSample | mass 2 (twoEndedAt q) ∈ areaWin a} :=
    (P602.measurable_mass.comp P602.measurable_twoEndedAt) measurableSet_Icc
  have hmeas : ∀ n, MeasurableSet (E n) := fun n => (measurableSet_lt measurable_const measurable_fst.abs).inter mA
  have hf : heightLaw {q | mass 2 (twoEndedAt q) ∈ areaWin a} < ⊤ := by
    have h1 : heightLaw {q | mass 2 (twoEndedAt q) ∈ areaWin a} ≤ twoEnded.map (fun h => (mass 2 h).toReal) (Icc a a⁻¹) := by
      rw [Measure.map_apply P602.measurable_massReal measurableSet_Icc, twoEnded,
        Measure.map_apply P602.measurable_twoEndedAt (P602.measurable_massReal measurableSet_Icc)]
      refine measure_mono fun q hq => ?_
      have h2 := ENNReal.ofReal_le_iff_le_toReal (hq.2.trans_lt ENNReal.ofReal_lt_top).ne |>.1 hq.1
      exact ⟨h2, ENNReal.toReal_le_of_le_ofReal (by positivity) hq.2⟩
    refine h1.trans_lt ?_
    rw [ht.2.2.2.2.1, withDensity_apply _ measurableSet_Icc]
    refine lt_of_le_of_lt (setLIntegral_mono measurable_const (g := fun _ => ENNReal.ofReal a⁻¹) fun v hv =>
      ENNReal.ofReal_le_ofReal (inv_anti₀ ha hv.1)) ?_
    rw [setLIntegral_const]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((Measure.restrict_apply_le _ _).trans_lt ?_)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hlim := tendsto_measure_iInter_atTop (μ := heightLaw) (s := E) (fun n => (hmeas n).nullMeasurableSet)
    (fun i j h q hq => ⟨lt_of_le_of_lt (by have := (Nat.cast_le (α := ℝ)).2 h; linarith) hq.1, hq.2⟩)
    ⟨0, ((measure_mono fun q hq => hq.2).trans_lt hf).ne⟩
  have he : (⋂ n, E n) = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |q.1|
    have := (mem_iInter.1 hq n).1
    linarith
  rw [he, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨n + 1, by positivity, hn⟩

/-! ## The last time -/

/-- Distance of the maximum from the circle. -/
def lastT (p : PolarSample) : ℝ := lastTime p.1 p.2.2

theorem good_paths : ∃ G : Set Paths, MeasurableSet G ∧ (∀ w ∈ G, Up w) ∧ ∀ᵐ w ∂pathLaw, w ∈ G := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 ae_up)
  refine ⟨Nᶜ, h2.compl, fun w hw => ?_, measure_eq_zero_iff_ae_notMem.1 h3⟩
  by_contra hn; exact hw (h1 hn)

theorem polar_eq : polarLaw = pathLaw.prod (halfLat.prod (volume.restrict (Ioi 0))) := rfl

theorem aem_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure (B × ℝ)} [SFinite μ] [SFinite ν]
    {G : Set A} (hG : MeasurableSet G) (h1 : ∀ᵐ a ∂μ, a ∈ G) (h2 : ∀ᵐ b ∂ν, 0 ≤ b.2) {f : A → ℝ → ℝ}
    (hf : Measurable fun p : (G ×ˢ Ici (0 : ℝ) : Set (A × ℝ)) => f p.1.1 p.1.2) : AEMeasurable (fun p : A × B × ℝ => f p.1 p.2.2) (μ.prod ν) := by
  let S : Set (A × B × ℝ) := {p | (p.1, p.2.2) ∈ G ×ˢ Ici (0 : ℝ)}
  have hr : Measurable fun p : A × B × ℝ => (p.1, p.2.2) := measurable_fst.prodMk measurable_snd.snd
  have hS : MeasurableSet S := hr (hG.prod measurableSet_Ici)
  have hm : Measurable fun p : S => f p.1.1 p.1.2.2 := hf.comp ((hr.comp measurable_subtype_coe).subtype_mk (h := fun p => p.2))
  have hae : ∀ᵐ p ∂μ.prod ν, p ∈ S := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with p b1 b2
    exact ⟨b1, b2⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact aemeasurable_restrict_of_measurable_subtype hS hm

theorem lastT_meas : AEMeasurable lastT polarLaw := by
  obtain ⟨G, h1, h2, h3⟩ := good_paths
  rw [polar_eq]
  refine aem_prod h1 h3 ?_ (lastTime_meas h2)
  have : ∀ᵐ M ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ M := (ae_restrict_mem measurableSet_Ioi).mono fun M hM => le_of_lt hM
  exact Measure.quasiMeasurePreserving_snd.ae this

end CriticalFK.P935
