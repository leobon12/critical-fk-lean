import CriticalFK.P603Palm
import CriticalFK.P604Defs
import CriticalFK.S04Statements2
import MoT.S03S2G

/-! P845: in the flat chart of the circle the free field, and the lateral field, of the punctured disk are locally a free field up to the edge;
the length does not see the term `Q log|E'|`; the length under a rotation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P845
open MoT MoT.Anc MoT.S03F1 MoT.S03A5 CriticalFK.S49 CriticalFK.P603

variable {γ : ℝ}

/-- The class of the edge, in the flat chart. -/
def LE (γ : ℝ) (μ : Measure PField) : Prop := LocGFFEdge (slab 0) Jc (μ.map (slabF γ))

theorem LE_mono {μ ν : Measure PField} (H : LE γ μ) (h : ν ≪ μ) : LE γ ν :=
  S03S2.edge_mono H (h.map (measurable_slabF γ))

theorem meas_addreg {Ω : Type} [MeasurableSpace Ω] {h : Ω → PField} {u : Ω → ℂ → ℝ} (hh : Measurable h)
    (mu : ∀ z, Measurable fun ω => u ω z) (cu : ∀ ω, ContinuousOn (u ω) (Sc Jc)) :
    Measurable fun ω => h ω + regular pWin (u ω) :=
  S03S2.meas_add hh (S03S2.meas_reg_cont mu fun ω => (cu ω).mono subset_union_left)

theorem LE_add {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {h : Ω → PField} {u : Ω → ℂ → ℝ} (hh : Measurable h)
    (mu : ∀ z, Measurable fun ω => u ω z) (cu : ∀ ω, ContinuousOn (u ω) (Sc Jc)) (H : LE γ (P.map h)) :
    LE γ (P.map fun ω => h ω + regular pWin (u ω)) := by
  unfold LE at H ⊢
  rw [Measure.map_map (measurable_slabF γ) hh] at H
  rw [Measure.map_map (measurable_slabF γ) (meas_addreg hh mu cu)]
  have e : (slabF γ ∘ fun ω => h ω + regular pWin (u ω)) = fun ω => (slabF γ ∘ h) ω + regular (slab 0) fun z => u ω (E z) :=
    funext fun ω => slab_add γ _ ((cu ω).mono subset_union_left)
  rw [e]
  exact S03S2.locGFFEdge_add isOpen_Ioo ((measurable_slabF γ).comp hh).aemeasurable (fun z => mu (E z))
    (ae_of_all _ fun ω => (cu ω).comp continuous_E.continuousOn (maps_Sc Jc)) H

theorem mc : Measurable (comp pWin fi : HField → PField) := measurable_comp (conf_rootH Iim)

theorem LE_chart (γ : ℝ) : LE γ (S24N8A.fr.map (comp pWin fi)) := by
  have hP : IsProbabilityMeasure S24N8A.fr := gauss_fr.1
  have h1 : LocGFFEdge hWin univ S24N8A.fr := S03S2.edge_pinned semi_pin.1 univ
  have h2 := S03S2.locGFFEdge_chg γ (S08L.flat_open isOpen_univ) chart_fi h1
  have m : Measurable (chg γ pWin fi : HField → PField) := measurable_chg γ (conf_rootH Iim)
  have h3 : LE γ (S24N8A.fr.map (chg γ pWin fi)) := by
    unfold LE
    rw [Measure.map_map (measurable_slabF γ) m]
    exact (funext fun G => slab_chart γ G : slabF γ ∘ chg γ pWin fi = chg γ (slab 0) (fi ∘ E)) ▸ h2
  have h4 := LE_add (u := fun _ u => -ci γ u) m (fun _ => measurable_const) (fun _ => (cont_ci γ).neg) h3
  exact (funext fun G => (slab_comp γ G).symm : (fun G => chg γ pWin fi G + regular pWin fun u => -ci γ u) = comp pWin fi) ▸ h4

/-- The exchange as an identity of laws. -/
theorem exchange_law : ((volume : Measure ℝ).prod S24N8A.fr).map (fun p => shift (comp pWin fi p.2) p.1) =
    ((volume : Measure ℝ).prod freeP).map fun p => shift p.2 p.1 := by
  have hP : IsProbabilityMeasure S24N8A.fr := gauss_fr.1
  have m1 : Measurable fun p : ℝ × HField => shift (comp pWin fi p.2) p.1 := measurable_shift2.comp ((mc.comp measurable_snd).prodMk measurable_fst)
  have m2 : Measurable fun p : ℝ × PField => shift p.2 p.1 := measurable_shift2.comp (measurable_snd.prodMk measurable_fst)
  ext s hs
  have e := exchange Iim 0 (Ψ := s.indicator 1) (measurable_one.indicator hs)
  have z : ∀ u : ℝ, ex (0 * u) = 1 := fun u => by rw [zero_mul, ex_zero]
  have r : regular pWin (fun z => -0 * pw Complex.I z) = 0 := by
    refine S03S2.fext fun φ => ?_
    have c : ContinuousOn (fun z => -0 * pw Complex.I z) (points pWin) := (continuous_pw Iim).continuousOn.const_mul _
    rw [S03S2.reg_apply (S03S2.loc_cont c)]; simp
  simp only [z, one_mul, r, add_zero] at e
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) m1,
    lintegral_map (measurable_one.indicator hs) m2]
  exact (lintegral_prod _ ((measurable_one.indicator hs).comp m1).aemeasurable).trans
    (e.trans (lintegral_prod _ ((measurable_one.indicator hs).comp m2).aemeasurable).symm)

theorem LE_free (γ : ℝ) : LE γ freeP := by
  have hP : IsProbabilityMeasure S24N8A.fr := gauss_fr.1
  have m2 : Measurable fun p : ℝ × PField => shift p.2 p.1 := measurable_shift2.comp (measurable_snd.prodMk measurable_fst)
  have h1 : LE γ (((volume : Measure ℝ).prod S24N8A.fr).map fun p => comp pWin fi p.2) := by
    refine LE_mono (LE_chart γ) ?_
    rw [show (fun p : ℝ × HField => comp pWin fi p.2) = comp pWin fi ∘ Prod.snd from rfl, ← Measure.map_map mc measurable_snd]
    refine Measure.AbsolutelyContinuous.map ?_ mc
    rw [Measure.map_snd_prod]
    exact Measure.smul_absolutelyContinuous
  have h2 := LE_add (u := fun (p : ℝ × HField) _ => p.1) (mc.comp measurable_snd) (fun _ => measurable_fst) (fun _ => continuousOn_const) h1
  have h3 : LE γ (((volume : Measure ℝ).prod freeP).map fun p => shift p.2 p.1) := exchange_law ▸ h2
  have h4 := LE_add (u := fun (p : ℝ × PField) _ => -p.1) m2 (fun _ => measurable_fst.neg) (fun _ => continuousOn_const) h3
  have e : (fun p : ℝ × PField => shift p.2 p.1 + regular pWin fun _ => -p.1) = Prod.snd := funext fun p => shift_back p.2 p.1
  rw [e, Measure.map_snd_prod] at h4
  refine LE_mono h4 fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hs
  exact hs.resolve_left (by simp)

theorem cont_rad (b : MoT.HalfPath) : ContinuousOn (radF b) (Sc Jc) := by
  unfold radF
  exact b.continuous.comp_continuousOn (continuous_real_toNNReal.comp_continuousOn
    (continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 (Sc_nz hz)).neg)

theorem reg_cancel (h : PField) {u : ℂ → ℝ} (cu : ContinuousOn u (points pWin)) : h + regular pWin u + regular pWin (fun z => -u z) = h := by
  have cn : ContinuousOn (fun z => -u z) (points pWin) := cu.neg
  have ca : ContinuousOn (fun z => u z + -u z) (points pWin) := cu.add cn
  have h3 : regular pWin (fun z => u z + -u z) = 0 := by
    refine S03S2.fext fun φ => ?_
    rw [S03S2.reg_apply (S03S2.loc_cont ca)]; simp
  rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont cu) (S03S2.loc_cont cn), h3, add_zero]

theorem LE_lat (γ : ℝ) : LE γ halfLat := by
  have h4 := LE_add (P := MoT.wiener.prod halfLat) (h := glue) (u := fun p z => -radF p.1 z) measurable_glue
    (fun z => ((ContinuousMap.measurable_eval _).comp measurable_fst).neg) (fun p => (cont_rad p.1).neg) (LE_free γ)
  have e : (fun p : MoT.HalfPath × PField => glue p + regular pWin fun z => -radF p.1 z) = Prod.snd :=
    funext fun p => reg_cancel p.2 (cont_radF p.1)
  rwa [e, Measure.map_snd_prod, measure_univ, one_smul] at h4

/-! ## Additions which vanish on the circle -/

theorem ML_zero' {h : PField} (H : ¬GoodL γ h) : ML γ h = 0 := by
  have : ¬∃ μ, QuantumZipper.IsVagueLimitOnR Jc (edgeSeq γ (slabF γ h)) μ := fun hc => H (by
    unfold GoodL ML edgeLen
    rw [dite_eq_left hc]; exact hc.choose_spec)
  unfold ML edgeLen
  rw [dite_eq_right this]

theorem ML_null (γ : ℝ) (h : PField) {u : ℂ → ℝ} (hu : ContinuousOn u (Sc Jc)) (h0 : ∀ x ∈ Jc, u (E x) = 0) :
    ML γ (h + regular pWin u) = ML γ h := by
  by_cases H : GoodL γ h
  · rw [(good_add H hu).2]
    have hJ : ∀ᵐ x ∂ML γ h, x ∈ Jc := ae_iff.2 (ML_props γ h).1
    refine (withDensity_congr_ae (g := 1) (hJ.mono fun x hx => ?_)).trans withDensity_one
    show ex (γ / 2 * u (E x)) = 1
    rw [h0 x hx, mul_zero, ex_zero]
  · have H' : ¬GoodL γ (h + regular pWin u) := fun h1 => H (by
      have h2 := (good_add h1 (u := fun z => -u z) hu.neg).1
      rwa [reg_cancel h (hu.mono subset_union_left)] at h2)
    rw [ML_zero' H, ML_zero' H']

theorem deriv_E (z : ℂ) : ‖deriv E z‖ = ‖E z‖ := by rw [(E_deriv z).deriv, norm_mul, Complex.norm_I, mul_one]

theorem slab_two (γ : ℝ) (G : PField) : slabF γ (G + regular pWin fun u => (Q 2 - Q γ) * Real.log ‖u‖) = slabF 2 G := by
  have c0 : ContinuousOn (fun u : ℂ => (Q 2 - Q γ) * Real.log ‖u‖) (points pWin) := cont_logp.const_mul _
  have c1 : ContinuousOn (fun z : ℂ => Real.log ‖E z‖) (points (slab 0)) := cont_logp.comp continuous_E.continuousOn conf_E.maps
  have e : ∀ g, corr g E = fun z => Q g * Real.log ‖E z‖ := fun g => funext fun z => by unfold corr; rw [deriv_E]
  have c2 : ∀ g : ℝ, ContinuousOn (fun z : ℂ => g * Real.log ‖E z‖) (points (slab 0)) := fun g => c1.const_mul g
  rw [slab_add γ G c0]
  unfold slabF
  rw [S03S2.chg_eq γ conf_E, S03S2.chg_eq 2 conf_E, e, e, add_assoc, ← S03S2.reg_add (S03S2.loc_cont (c2 _)) (S03S2.loc_cont (c2 _))]
  congr 2
  funext z; ring

/-- The length is read in the chart with the parameter 2. -/
theorem len_two (γ : ℝ) (G : PField) : edgeLen γ Jc (slabF 2 G) = ML γ G := by
  rw [← slab_two γ G]
  refine ML_null γ G (continuousOn_const.mul (continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 (Sc_nz hz))) fun x _ => ?_
  rw [norm_Er, Real.log_one, mul_zero]

/-- The length does not see the radial part. -/
theorem ML_glue (γ : ℝ) : ∀ᵐ p ∂MoT.wiener.prod halfLat, ML γ (glue p) = ML γ p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae MoT.S09C.ae_zero_wiener] with p hp
  refine ML_null γ p.2 (cont_rad p.1) fun x _ => ?_
  unfold radF; rw [norm_Er, Real.log_one, neg_zero, Real.toNNReal_zero]; exact hp

theorem lint_glue (γ : ℝ) {F : Measure ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F (ML γ G) ∂halfLat = ∫⁻ h, F (ML γ h) ∂freeP := by
  have m := hF.comp (measurable_ML γ)
  unfold freeP
  rw [show ∫⁻ h, F (ML γ h) ∂(MoT.wiener.prod halfLat).map glue = _ from lintegral_map m measurable_glue,
    lintegral_congr_ae ((ML_glue γ).mono fun p hp => congrArg F hp)]
  have := lintegral_map (μ := MoT.wiener.prod halfLat) m measurable_snd
  rw [Measure.map_snd_prod, measure_univ, one_smul] at this
  exact this

/-! ## Rotations -/

/-- The part of the slab which stays in the slab when it is moved by `θ`. -/
def Vr (θ : ℝ) : Window := win {z | 0 < z.im ∧ |z.re| < π ∧ |z.re + θ| < π}
def Ir (θ : ℝ) : Set ℝ := {x | |x| < π ∧ |x + θ| < π}

theorem mem_Vr {θ : ℝ} {z : ℂ} : z ∈ points (Vr θ) ↔ 0 < z.im ∧ |z.re| < π ∧ |z.re + θ| < π := by
  have ho : IsOpen {z : ℂ | 0 < z.im ∧ |z.re| < π ∧ |z.re + θ| < π} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt (Complex.continuous_re.add continuous_const).abs continuous_const))
  show z ∈ interior {z : ℂ | 0 < z.im ∧ |z.re| < π ∧ |z.re + θ| < π} ↔ _
  rw [ho.interior_eq]; rfl

theorem flat_Vr (θ : ℝ) : FlatEdge (Vr θ) (Ir θ) := by
  refine ⟨(isOpen_lt continuous_abs continuous_const).inter (isOpen_lt (continuous_id.add continuous_const).abs continuous_const), fun x hx => ?_⟩
  have ho : IsOpen {z : ℂ | |z.re| < π ∧ |z.re + θ| < π} := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt (Complex.continuous_re.add continuous_const).abs continuous_const)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho (x : ℂ) hx
  refine ⟨r, hr, ?_⟩
  ext z
  exact ⟨fun ⟨a, b⟩ => ⟨b, (mem_Vr.1 a).1⟩, fun ⟨a, b⟩ => ⟨mem_Vr.2 ⟨b, hb a⟩, a⟩⟩

theorem chart_move (θ : ℝ) {t : ℝ} (ht : t = 0 ∨ t = θ) : EdgeChart (fun z => z + (t : ℂ)) (Vr θ) (slab 0) (Ir θ) Jc fun x => x + t := by
  refine ⟨⟨by fun_prop, fun _ _ _ _ h => add_right_cancel h, fun z hz => ?_⟩, flat_Vr θ, fun x hx => ⟨?_, ?_⟩⟩
  · have := mem_Vr.1 hz
    refine mem_slab.2 ⟨by simpa using this.1, ?_⟩
    rcases ht with rfl | rfl
    · simpa using this.2.1
    · simpa using this.2.2
  · refine abs_lt.1 ?_
    rcases ht with rfl | rfl
    · simpa using hx.1
    · exact hx.2
  · have : Tendsto (fun z : ℂ => z + (t : ℂ)) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) + t)) := (continuous_id.add continuous_const).tendsto _
    push_cast; exact this.mono_left nhdsWithin_le_nhds

theorem E_add (z : ℂ) (θ : ℝ) : E (z + θ) = E θ * E z := by unfold E; rw [← Complex.exp_add]; congr 1; ring

/-- The field turned by the angle `θ`. -/
def rot (θ : ℝ) (h : PField) : PField := comp pWin (fun u => E θ * u) h

theorem mp_rot' (θ : ℝ) : MeasurePreserving (rot θ) freeP freeP := mp_rot (norm_Er θ)

theorem rot_chg (γ θ : ℝ) (h : PField) : rot θ h = chg γ pWin (fun u => E θ * u) h := by
  rw [S03S2.chg_eq γ (conf_rot (norm_Er θ))]
  have : corr γ (fun u => E θ * u) = fun _ => 0 := funext fun z => by
    have hd : deriv (fun u => E θ * u) z = E θ := by simp
    unfold corr; rw [hd, norm_Er, Real.log_one, mul_zero]
  have h0 : regular pWin (fun _ => (0 : ℝ)) = 0 := by
    refine S03S2.fext fun φ => ?_
    rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]; simp
  rw [this, h0, add_zero]; rfl

theorem good_free' (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂freeP, Sk03.EdgeGood γ Jc (slabF γ h) :=
  ae_of_ae_map (measurable_slabF γ).aemeasurable (S03A9A.edge_good hγ flat_J (LE_free γ))

/-- **The length of the turned field.** -/
theorem ML_rot (hγ : γ ∈ Ioo 0 2) (θ : ℝ) : ∀ᵐ h ∂freeP, ∀ B ⊆ Ir θ, MeasurableSet B → ML γ (rot θ h) B = ML γ h ((fun x => x + θ) '' B) := by
  filter_upwards [good_free' hγ, (mp_rot' θ).quasiMeasurePreserving.ae (good_free' hγ)] with h h1 h2 B hB hBm
  have c0 := chart_move θ (Or.inl rfl)
  have c1 := chart_move θ (Or.inr rfl)
  have a0 := (S03A4.edge_chart hγ flat_J h2 c0).2.2.2 B hB hBm
  have a1 := (S03A4.edge_chart hγ flat_J h1 c1).2.2.2 B hB hBm
  have e : chg γ (Vr θ) (fun z => z + ((0 : ℝ) : ℂ)) (slabF γ (rot θ h)) = chg γ (Vr θ) (fun z => z + (θ : ℂ)) (slabF γ h) := by
    have h3 : slabF γ (rot θ h) = chg γ (slab 0) (fun z => E θ * E z) h := by
      rw [rot_chg γ θ]; exact chg_comp γ (conf_rot (norm_Er θ)) conf_E h
    have h4 : Conf (fun z => E θ * E z) (slab 0) pWin := (conf_rot (norm_Er θ)).comp conf_E
    rw [h3, chg_comp γ h4 c0.1]
    unfold slabF
    rw [chg_comp γ conf_E c1.1]
    refine S03S2.chg_congr' γ (fun z _ => ?_) h
    show E θ * E (z + ((0 : ℝ) : ℂ)) = E (z + θ)
    rw [E_add, E_add]; simp [E]
  rw [e, a1] at a0
  have i0 : (fun x : ℝ => x + 0) '' B = B := by simp
  rw [i0] at a0
  exact a0.symm

end CriticalFK.P845
