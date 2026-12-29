import CriticalFK.P466Line
import CriticalFK.P466Ae
import IGBlueprint.Lib.N72_7FinFplFix
import IGBlueprint.Lib.N72_7FinAcsMea
import IGBlueprint.Lib.N5_3FinField
import IGBlueprint.Lib.N4_6FieldCompose

/-! P466: the line under a random dilation, independent of the field, and the line of the dilated field from the targets `±1`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
attribute [-instance] IGBlueprint.curveTopology
open S44
open P431 (trunk trunk_legal)

/-- The field `h` seen in the scaled half-plane. -/
def dil (ρ : ℝ) (h : HField) : HField := pullAdd hWin (fun z => (ρ : ℂ) * z) (fun _ => 0) h

theorem dil_conf {ρ : ℝ} (hρ : 0 < ρ) : MoT.Conf (fun z : ℂ => (ρ : ℂ) * z) hWin hWin := by
  refine ⟨(differentiable_const _ |>.mul differentiable_id).differentiableOn, fun z _ w _ h =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') h, fun z hz => ?_⟩
  show 0 < ((ρ : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos hρ hz

theorem dil_facts {ρ : ℝ} (hρ : 0 < ρ) : zeroLaw.map (dil ρ) = zeroLaw ∧
    ∀ᵐ h ∂zeroLaw, line (dil ρ h) = (line h).map (dilation ρ⁻¹) := by
  have h := N72_7Fin.Fpl.graph_dil (k := 4) (by norm_num) trunk_legal.1 (inv_pos.2 hρ)
  rw [show N61_1.wdil ρ⁻¹ trunk = trunk by simp [N61_1.wdil, Word.adjacent], show trunk.field 4 = zeroLaw from P213.lineWord_field] at h
  have e : InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 hρ) = dil ρ := funext fun f => N5_3Fin.dilField_pull hρ (inv_pos.2 hρ) f
  rw [e] at h
  exact h

theorem measurable_line : Measurable line := N7_4Fin.meas_graph (by norm_num : (0 : ℝ) < 4) trunk_legal.1

def dilMap (v : ℝ) (z : ℂ) : ℂ := ((Real.exp v : ℝ) : ℂ) * z
theorem dilMap_conf (v : ℝ) : MoT.Conf (dilMap v) hWin hWin := dil_conf (Real.exp_pos v)
theorem measurable_dilMap (z : ℂ) : Measurable fun v => dilMap v z :=
  (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z
theorem measurable_dilFam0 : Measurable fun p : Fld hWin × ℝ => pullAdd hWin (dilMap p.2) (fun _ => 0) p.1 :=
  N29_2.measurable_pullAdd_chartFamily dilMap (fun _ _ => 0) (fun v => (dilMap_conf v).diff) (fun v => (dilMap_conf v).inj)
    (fun v => (dilMap_conf v).maps) (fun z _ => measurable_dilMap z) (fun _ => continuousOn_const) (fun _ _ => measurable_const)
theorem measurable_dilFam : Measurable fun p : ℝ × HField => dil (Real.exp p.1) p.2 := by
  have e : (fun p : ℝ × HField => dil (Real.exp p.1) p.2) =
      (fun p : Fld hWin × ℝ => pullAdd hWin (dilMap p.2) (fun _ => 0) p.1) ∘ Prod.swap := rfl
  rw [e]
  exact measurable_dilFam0.comp measurable_swap

/-- The line of `p.2` is covariant under the dilation with factor `exp p.1`. -/
def Cov (p : ℝ × HField) : Prop := line (dil (Real.exp p.1) p.2) = (line p.2).map (dilation (Real.exp p.1)⁻¹)

theorem measurable_covariant : MeasurableSet {p | Cov p} := by
  have h1 : Measurable fun p : ℝ × HField => line p.2 := measurable_line.comp measurable_snd
  have h2 : Measurable fun p : ℝ × HField => (Real.exp p.1)⁻¹ := (Real.measurable_exp.comp measurable_fst).inv
  have h3 := N72_7Fin.Acs.dil_meas h1 h2 fun p => inv_pos.2 (Real.exp_pos p.1)
  have h4 : Measurable fun p : ℝ × HField => line (dil (Real.exp p.1) p.2) := measurable_line.comp measurable_dilFam
  exact measurableSet_eq_fun h4 h3

section Random
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X Y : Ω → ℂ} {c : ℝ}

theorem ae_cov (hc : Fair c) (hX : Measurable X) (hY : Measurable Y) (hg : ∀ᵐ ω ∂ν, GoodMarks (X ω) (Y ω)) {v : Ω → ℝ} (hv : Measurable v) :
    ∀ᵐ w ∂ν.prod (levelLaw c), Cov (v w.1, chordField c (X w.1) (Y w.1) w.2) := by
  have hm : Measurable fun p : Ω × HField => (v p.1, p.2) := (hv.comp measurable_fst).prodMk measurable_snd
  refine ae_field hc hX hY hg (R := fun ω k => Cov (v ω, k)) (hm measurable_covariant) (ae_of_all _ fun ω => ?_)
  exact (dil_facts (Real.exp_pos (v ω))).2

/-- An almost sure property of the field holds for the field in the randomly scaled chart. -/
theorem ae_dil (hc : Fair c) (hX : Measurable X) (hY : Measurable Y) (hg : ∀ᵐ ω ∂ν, GoodMarks (X ω) (Y ω)) {v : Ω → ℝ} (hv : Measurable v)
    {R : HField → Prop} (h : ∀ᵐ k ∂zeroLaw, R k) :
    ∀ᵐ w ∂ν.prod (levelLaw c), R (dil (Real.exp (v w.1)) (chordField c (X w.1) (Y w.1) w.2)) := by
  obtain ⟨S, hS, hSm, hSR⟩ := h.exists_measurable_mem
  have hm0 : Measurable fun p : Ω × HField => (v p.1, p.2) := (hv.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable fun p : Ω × HField => dil (Real.exp (v p.1)) p.2 := by
    have h := measurable_dilFam.comp hm0
    exact h
  refine (ae_field hc hX hY hg (R := fun ω k => dil (Real.exp (v ω)) k ∈ S) (hm hSm) (ae_of_all _ fun ω => ?_)).mono fun w hw => hSR _ hw
  have h1 : ∀ᵐ k ∂zeroLaw.map (dil (Real.exp (v ω))), k ∈ S := by rw [(dil_facts (Real.exp_pos (v ω))).1]; exact hS
  have h3 : Measurable (Prod.mk (v ω) : HField → ℝ × HField) := measurable_prodMk_left
  have h2 : Measurable (dil (Real.exp (v ω))) := by
    have h := measurable_dilFam.comp h3
    exact h
  exact ae_of_ae_map h2.aemeasurable h1

end Random

/-! ## The time of the trunk -/

def qt (u : ℝ≥0) : ℝ := (u : ℝ) / (1 + u)
def pt' (t : ℝ) : ℝ≥0 := (t / (1 - t)).toNNReal

theorem qt_mem (u : ℝ≥0) : qt u ∈ Ico (0 : ℝ) 1 := by
  have := u.coe_nonneg
  exact ⟨by unfold qt; positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem pt'_qt (u : ℝ≥0) : pt' (qt u) = u := by
  have h := u.coe_nonneg
  have h1 : (1 : ℝ) + u ≠ 0 := by positivity
  have e : qt u / (1 - qt u) = u := by unfold qt; field_simp; ring
  unfold pt'; rw [e]; exact Real.toNNReal_coe

theorem qt_pt' {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : qt (pt' t) = t := by
  have h1 : (0 : ℝ) < 1 - t := sub_pos.2 ht.2
  have e : ((pt' t : ℝ≥0) : ℝ) = t / (1 - t) := Real.coe_toNNReal _ (div_nonneg ht.1 h1.le)
  unfold qt; rw [e]; field_simp; ring

theorem qt_lt {u v : ℝ≥0} : qt u < qt v ↔ u < v := by
  have hu := u.coe_nonneg
  have hv := v.coe_nonneg
  unfold qt
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← NNReal.coe_lt_coe]
  constructor <;> intro h <;> nlinarith

theorem qt_le {u v : ℝ≥0} : qt u ≤ qt v ↔ u ≤ v := by rw [← not_lt, ← not_lt, qt_lt]

theorem run_trunk {k : HField} (hs : (line k).Simple) (hc : halfChord (line k)) (u : ℝ≥0) : (line k).run (qt u) = pt (trunkAt k u) := by
  have h1 : (line k).run (qt u) ≠ pole := fun h => by
    have h2 : (line k).run 1 = pole := hc.2.1
    have := hs ⟨(qt_mem u).1, (qt_mem u).2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h2.symm)
    exact (qt_mem u).2.ne this
  exact (N17_2Chart.pt_value h1).symm

theorem dilation_inj {a : ℝ} (ha : a ≠ 0) : Function.Injective (dilation a) := by
  refine Function.LeftInverse.injective (g := dilation a⁻¹) fun q => ?_
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (((a⁻¹ : ℝ) : ℂ) * ((a : ℂ) * z)) = pt z
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha, Complex.ofReal_one, one_mul]

theorem simple_map {C : Curve} (hC : C.Simple) {f : SphereMap} (hf : Continuous f) (hi : Function.Injective f) : (C.map f).Simple := by
  obtain ⟨φ, h1, h2, h3, h4, h5, -⟩ := N77_3Fin.Sup.map_clock (c := C) hf.continuousOn
  intro s hs t ht e
  obtain ⟨s', hs', rfl⟩ := h4 s hs
  obtain ⟨t', ht', rfl⟩ := h4 t ht
  rw [h5 s' hs', h5 t' ht'] at e
  rw [hC hs' ht' (hi e)]

theorem map_back {C : Curve} {a : ℝ} (ha : 0 < a) (hC : C.trace ⊆ closure half) : (C.map (dilation a⁻¹)).map (dilation a) = C := by
  have h := N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hC (N61_1.continuous_dilation (inv_pos.2 ha).ne').continuousOn
    (N6_5.dilation_mapsTo_closure_half (inv_pos.2 ha)) (N61_1.continuous_dilation ha.ne').continuousOn
  rw [h]
  have e : dilation a ∘ dilation a⁻¹ = id := funext fun q => by
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
  rw [e]; exact N42_1Fin.ofFun_run C

/-- **One sample**: the trunk of `k'` follows the trunk of `k`, seen in the other coordinate, until this comes behind the target. -/
theorem follow {k k' : HField} {e e' ε : ℝ} (he : e ≠ 0) (he' : e' = ε * |e'|) (he0 : e = -ε * |e|) (hε : ε = 1 ∨ ε = -1)
    (h0' : e' ≠ 0) (hs : (line k).Simple) (hc : halfChord (line k)) (hs' : (line k').Simple) (hc' : halfChord (line k'))
    (H1 : line (dil |e'| k') = (line k').map (dilation |e'|⁻¹)) (H2 : line (dil |e| k) = (line k).map (dilation |e|⁻¹))
    (H3 : targetField 4 ε (dil |e'| k') = dil |e| k)
    (H4 : ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, (line (targetField 4 ε (dil |e'| k'))).run t ≠ pole ∧
      ∀ y : ℝ, (line (targetField 4 ε (dil |e'| k'))).run t = realPt y → 0 < ε * (y + ε)) →
      (((line (targetField 4 ε (dil |e'| k'))).part 0 T).map (targetMap ε)).Prefix (line (dil |e'| k')))
    {U : ℝ≥0} (hU : ∀ u ≤ U, ∀ r : ℝ, trunkAt k u = r → r * e < e ^ 2) :
    ∃ ψ : ℝ≥0 → ℝ≥0, StrictMonoOn ψ (Icc 0 U) ∧ ψ '' Icc 0 U = Icc 0 (ψ U) ∧
      ∀ u ≤ U, trunkAt k' (ψ u) = e' * trunkAt k u / (trunkAt k u - e) := by
  have hμ : 0 < |e| := abs_pos.2 he
  have hρ : 0 < |e'| := abs_pos.2 h0'
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [H3, H1, H2] at H4
  set D := (line k).map (dilation |e|⁻¹) with hD
  set D' := (line k').map (dilation |e'|⁻¹) with hD'
  have hDs : D.Simple := simple_map hs (N61_1.continuous_dilation (inv_pos.2 hμ).ne') (dilation_inj (inv_pos.2 hμ).ne')
  have hDs' : D'.Simple := simple_map hs' (N61_1.continuous_dilation (inv_pos.2 hρ).ne') (dilation_inj (inv_pos.2 hρ).ne')
  have hS : qt U ∈ Icc (0 : ℝ) 1 := ⟨(qt_mem U).1, (qt_mem U).2.le⟩
  have hw : ∀ s ∈ Icc 0 (qt U), ∃ u ≤ U, s = qt u := fun s hs => by
    have h1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_lt (qt_mem U).2⟩
    exact ⟨pt' s, by rw [← qt_le, qt_pt' h1]; exact hs.2, (qt_pt' h1).symm⟩
  obtain ⟨θ, a1, a2, a3, a4⟩ := fw_map hs hDs (N61_1.continuous_dilation (inv_pos.2 hμ).ne') (dilation_inj (inv_pos.2 hμ).ne') hS
  have hDr : ∀ t ∈ Icc 0 (θ (qt U)), ∃ u ≤ U, D.run t = pt (((|e|⁻¹ : ℝ) : ℂ) * trunkAt k u) := fun t ht => by
    rw [← a2] at ht
    obtain ⟨s, hsS, rfl⟩ := ht
    obtain ⟨u, hu, rfl⟩ := hw s hsS
    exact ⟨u, hu, by rw [a4 _ hsS, run_trunk hs hc]; rfl⟩
  have b1 : Fw D.run D'.run (targetMap ε) (θ (qt U)) := by
    refine fw_of_part a3 hDs hDs' (N33_1Fin.continuous_targetMap hε0) ?_ fun T hT => ?_
    · exact (Function.LeftInverse.injective (g := targetMap (-ε)) fun q => by
        have h := N33_1Fin.targetMap_inv (neg_ne_zero.2 hε0) q
        rwa [neg_neg] at h).injOn
    · refine H4 T ⟨hT.1, hT.2.trans a3.2⟩ fun t ht => ?_
      obtain ⟨u, hu, e1⟩ := hDr t ⟨ht.1, ht.2.trans hT.2⟩
      rw [e1]
      refine ⟨OnePoint.coe_ne_infty _, fun y hy => ?_⟩
      have h1 : ((|e|⁻¹ : ℝ) : ℂ) * trunkAt k u = (y : ℂ) := OnePoint.coe_injective hy
      have h2 : trunkAt k u = ((|e| * y : ℝ) : ℂ) := by
        push_cast at h1 ⊢
        rw [← h1, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hμ.ne'), one_mul]
      have h3 := hU u hu _ h2
      rw [show e ^ 2 = |e| * |e| by rw [← pow_two, sq_abs]] at h3
      have h4 : |e| * y * e = |e| * |e| * (-(ε * y)) := by
        calc |e| * y * e = |e| * y * (-ε * |e|) := by rw [← he0]
          _ = _ := by ring
      rw [h4] at h3
      have h5 : -(ε * y) < 1 := by
        by_contra hn
        have := mul_le_mul_of_nonneg_left (not_lt.1 hn) (mul_pos hμ hμ).le
        linarith
      rw [mul_add, hε2]; linarith
  have b2 : Fw (line k).run D'.run (targetMap ε ∘ dilation |e|⁻¹) (qt U) := Fw.comp a1 a2 a4 b1
  obtain ⟨η, c1, c2, c3, c4⟩ := b2
  have hback : D'.map (dilation |e'|) = line k' := map_back hρ hc'.2.2
  have b3 := fw_map hDs' (by rw [hback]; exact hs') (N61_1.continuous_dilation hρ.ne') (dilation_inj hρ.ne') c3
  rw [hback] at b3
  obtain ⟨σ, d1, d2, d3, d4⟩ := Fw.comp c1 c2 c4 b3
  have hF : ∀ u ≤ U, (line k').run (σ (qt u)) = pt (e' * trunkAt k u / (trunkAt k u - e)) := fun u hu => by
    have hq : qt u ∈ Icc 0 (qt U) := ⟨(qt_mem u).1, qt_le.2 hu⟩
    rw [d4 _ hq, run_trunk hs hc]
    set z := trunkAt k u with hz
    have hze : z ≠ (e : ℂ) := fun h => by
      have := hU u hu e h; rw [pow_two] at this; exact lt_irrefl _ this
    have hμc : ((|e| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0
    have hec : (e : ℂ) = -ε * ((|e| : ℝ) : ℂ) := by exact_mod_cast he0
    have hec' : (e' : ℂ) = ε * ((|e'| : ℝ) : ℂ) := by exact_mod_cast he'
    have h1 : ((|e|⁻¹ : ℝ) : ℂ) * z ≠ -(ε : ℂ) := fun h => hze (by
      rw [hec]; push_cast at h
      rw [← h, mul_comm, ← mul_assoc, mul_inv_cancel₀ hμc, one_mul])
    show dilation |e'| (targetMap ε (pt (((|e|⁻¹ : ℝ) : ℂ) * z))) = _
    rw [N44_2Fin.target_pt h1]
    show pt (((|e'| : ℝ) : ℂ) * (ε * (((|e|⁻¹ : ℝ) : ℂ) * z) / (ε + ((|e|⁻¹ : ℝ) : ℂ) * z))) = _
    congr 1
    have h2 : z - e ≠ 0 := sub_ne_zero.2 hze
    have h3 : (ε : ℂ) + ((|e|⁻¹ : ℝ) : ℂ) * z = (z - e) / ((|e| : ℝ) : ℂ) := by
      rw [hec]; push_cast; field_simp; ring
    rw [h3, hec', eq_div_iff h2, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff (div_ne_zero h2 hμc)]
    push_cast; field_simp
  have hlt : ∀ u ≤ U, σ (qt u) ∈ Ico (0 : ℝ) 1 := fun u hu => by
    have hq : qt u ∈ Icc 0 (qt U) := ⟨(qt_mem u).1, qt_le.2 hu⟩
    have h1 : σ (qt u) ∈ Icc 0 (σ (qt U)) := d2 ▸ mem_image_of_mem σ hq
    refine ⟨h1.1, lt_of_le_of_ne (h1.2.trans d3.2) fun h => ?_⟩
    have h2 := hF u hu
    rw [h, show (line k').run 1 = pole from hc'.2.1] at h2
    exact OnePoint.coe_ne_infty _ h2.symm
  have hψ : ∀ u ≤ U, qt (pt' (σ (qt u))) = σ (qt u) := fun u hu => qt_pt' (hlt u hu)
  refine ⟨fun u => pt' (σ (qt u)), fun u hu v hv huv => ?_, Subset.antisymm ?_ fun v hv => ?_, fun u hu => ?_⟩
  · show pt' _ < pt' _
    rw [← qt_lt, hψ u hu.2, hψ v hv.2]
    exact d1 ⟨(qt_mem u).1, qt_le.2 hu.2⟩ ⟨(qt_mem v).1, qt_le.2 hv.2⟩ (qt_lt.2 huv)
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨zero_le, ?_⟩
    show pt' _ ≤ pt' _
    rw [← qt_le, hψ u hu.2, hψ U le_rfl]
    exact d1.monotoneOn ⟨(qt_mem u).1, qt_le.2 hu.2⟩ ⟨(qt_mem U).1, le_rfl⟩ (qt_le.2 hu.2)
  · have h1 : qt v ∈ Icc 0 (σ (qt U)) := ⟨(qt_mem v).1, by rw [← hψ U le_rfl]; exact qt_le.2 hv.2⟩
    rw [← d2] at h1
    obtain ⟨s, hsS, h2⟩ := h1
    obtain ⟨u, hu, rfl⟩ := hw s hsS
    exact ⟨u, ⟨zero_le, hu⟩, by show pt' (σ (qt u)) = v; rw [h2, pt'_qt]⟩
  · have h1 := run_trunk hs' hc' (pt' (σ (qt u)))
    rw [hψ u hu, hF u hu] at h1
    exact (OnePoint.coe_injective h1).symm

end CriticalFK.P466
