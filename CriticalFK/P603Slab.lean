import CriticalFK.P603Mob
import MoT.S08LA
import MoT.Sk03Bridge

/-! P603, the flat chart `z ↦ exp(iz)` near the unit circle: the length of a field on the punctured disk, the rule for continuous additions, the chart by the
half-plane, and almost every free field has a good length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03A5 CriticalFK.S49

/-! ## The chart -/

/-- The circle without -1, as an interval of angles. -/
def Jc : Set ℝ := Ioo (-π) π
/-- `z ↦ exp(iz)`. -/
def E (z : ℂ) : ℂ := Complex.exp (Complex.I * z)

theorem norm_E (z : ℂ) : ‖E z‖ = Real.exp (-z.im) := by
  unfold E; rw [Complex.norm_exp]; simp

theorem norm_Er (x : ℝ) : ‖E x‖ = 1 := by rw [norm_E]; simp

theorem continuous_E : Continuous E := by unfold E; fun_prop

theorem mem_slab {z : ℂ} : z ∈ points (slab 0) ↔ 0 < z.im ∧ |z.re| < π := by
  have ho : IsOpen {z : ℂ | 0 < z.im ∧ (0 : ℝ) < Real.exp (-z.im) ∧ |z.re| < π} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter ((isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun z : ℂ => Real.exp (-z.im))
      continuous_const (by fun_prop)).inter (isOpen_lt Complex.continuous_re.abs continuous_const))
  show z ∈ interior {z : ℂ | 0 < z.im ∧ (0 : ℝ) < Real.exp (-z.im) ∧ |z.re| < π} ↔ _
  rw [ho.interior_eq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Real.exp_pos _, h.2⟩⟩

theorem E_deriv (z : ℂ) : HasDerivAt E (E z * Complex.I) z := by
  unfold E
  simpa using ((hasDerivAt_id z).const_mul Complex.I).cexp

theorem E_inj {z v : ℂ} (hz : |z.re| < π) (hv : |v.re| < π) (h : E z = E v) : z = v := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : z = v + n * (2 * π) := by
    have := Complex.I_ne_zero
    have h2 : Complex.I * z = Complex.I * (v + n * (2 * π)) := by rw [hn]; ring
    exact mul_left_cancel₀ this h2
  have h2 : z.re = v.re + n * (2 * π) := by
    have := congrArg Complex.re h1
    simpa using this
  have a := abs_lt.1 hz; have b := abs_lt.1 hv
  have h3 : n = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith [Real.pi_pos]
  rw [h1, h3]; simp

theorem conf_E : Conf E (slab 0) pWin := by
  refine ⟨fun z _ => (E_deriv z).differentiableAt.differentiableWithinAt, fun z hz v hv h => E_inj (mem_slab.1 hz).2 (mem_slab.1 hv).2 h, fun z hz => ?_⟩
  rw [mem_p, norm_E]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mem_slab.1 hz).1)⟩

theorem flat_sub {I : Set ℝ} (hI : IsOpen I) (h : I ⊆ Jc) : FlatEdge (slab 0) I := by
  refine ⟨hI, fun x hx => ?_⟩
  have hx' := h hx
  have ho : IsOpen {z : ℂ | |z.re| < π} := isOpen_lt Complex.continuous_re.abs continuous_const
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho (x : ℂ) (by rw [mem_ofPred_eq, Complex.ofReal_re]; exact abs_lt.2 hx')
  refine ⟨r, hr, ?_⟩
  ext z
  constructor
  · exact fun ⟨a, b⟩ => ⟨b, (mem_slab.1 a).1⟩
  · exact fun ⟨a, b⟩ => ⟨mem_slab.2 ⟨b, hb a⟩, a⟩

theorem flat_J : FlatEdge (slab 0) Jc := flat_sub isOpen_Ioo Subset.rfl

/-- The field in the flat chart. -/
def slabF (γ : ℝ) (h : PField) : Fld (slab 0) := chg γ (slab 0) E h
theorem measurable_slabF (γ : ℝ) : Measurable (slabF γ) := measurable_chg γ conf_E

/-- The length on the circle, in the angle. -/
def ML (γ : ℝ) (h : PField) : Measure ℝ := edgeLen γ Jc (slabF γ h)
theorem measurable_ML (γ : ℝ) : Measurable (ML γ) := ((S03A2M.choice_borel γ).2 _ _ flat_J).1.comp (measurable_slabF γ)

/-- The good event for the length. -/
def GoodL (γ : ℝ) (h : PField) : Prop := QuantumZipper.IsVagueLimitOnR Jc (edgeSeq γ (slabF γ h)) (ML γ h)
theorem meas_good (γ : ℝ) : MeasurableSet {h | GoodL γ h} := measurable_slabF γ ((S03A2M.choice_borel γ).2 _ _ flat_J).2

/-- The punctured disk with the part `I` of the circle. -/
def Sc (I : Set ℝ) : Set ℂ := points pWin ∪ (fun x : ℝ => E x) '' I

theorem maps_Sc (I : Set ℝ) : MapsTo E (points (slab 0) ∪ onLine I) (Sc I) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact Or.inl (conf_E.maps hz)
  · exact Or.inr ⟨x, hx, rfl⟩

/-- The rule for continuous additions needs only the limit. -/
theorem lim_add {γ : ℝ} {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h))
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) :
    QuantumZipper.IsVagueLimitOnR J (edgeSeq γ (h + regular U u)) (edgeLen γ J (h + regular U u)) ∧
      edgeLen γ J (h + regular U u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  have h1 : S03A2.Vg J (edgeSeq γ (h + regular U u)) ((edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))) :=
    S03A2.Rep.weyl (S03A2.edgeS_fits γ hJ) hu (S03A2.edge_rep γ h J) (S03A2.edge_rep γ _ J) H
  exact ⟨S03A2.edgeLen_spec h1, (S03A2.edgeLen_spec h1).unique hJ.1 h1⟩

theorem slab_add (γ : ℝ) (h : PField) {u : ℂ → ℝ} (hu : ContinuousOn u (points pWin)) :
    slabF γ (h + regular pWin u) = slabF γ h + regular (slab 0) fun z => u (E z) := MoT.S03S2.chg_add γ conf_E h hu

theorem good_add {γ : ℝ} {h : PField} (H : GoodL γ h) {u : ℂ → ℝ} (hu : ContinuousOn u (Sc Jc)) :
    GoodL γ (h + regular pWin u) ∧ ML γ (h + regular pWin u) = (ML γ h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u (E x))) := by
  unfold GoodL ML
  rw [slab_add γ h (hu.mono subset_union_left)]
  exact lim_add flat_J H (hu.comp continuous_E.continuousOn (maps_Sc Jc))

theorem shift_reg (h : PField) (a : ℝ) : shift h a = h + regular pWin fun _ => a := rfl

theorem good_shift {γ : ℝ} {h : PField} (H : GoodL γ h) (a : ℝ) :
    GoodL γ (shift h a) ∧ ML γ (shift h a) = ex (γ / 2 * a) • ML γ h := by
  have := good_add H (u := fun _ => a) continuousOn_const
  refine ⟨this.1, this.2.trans ?_⟩
  exact withDensity_const _

/-! ## The chart by the half-plane -/

/-- The chart with the pole at -1. -/
def fi : ℂ → ℂ := rootH Complex.I

theorem Iim : 0 < Complex.I.im := by simp

theorem den_I (u : ℂ) : den Complex.I u = -Complex.I * (1 + u) := by simp [den]; ring

theorem E_ne {x : ℝ} (hx : x ∈ Jc) : 1 + E x ≠ 0 := fun h => by
  have h1 : E x = E (π : ℝ) := by
    rw [eq_neg_of_add_eq_zero_right h]
    unfold E; rw [mul_comm, Complex.exp_pi_mul_I]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : (x : ℂ) = π + n * (2 * π) := by
    have h2 : Complex.I * x = Complex.I * (π + n * (2 * π)) := by rw [hn]; ring
    exact mul_left_cancel₀ Complex.I_ne_zero h2
  have h3 : x = π + n * (2 * π) := by exact_mod_cast h2
  have h4 : (n : ℝ) < 0 := by nlinarith [hx.2, Real.pi_pos]
  have h5 : (-1 : ℝ) < n := by nlinarith [hx.1, Real.pi_pos]
  have h6 : n < 0 := by exact_mod_cast h4
  have h7 : -1 < n := by exact_mod_cast h5
  omega

theorem den_E {x : ℝ} (hx : x ∈ Jc) : den Complex.I (E x) ≠ 0 := by
  rw [den_I]; exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (E_ne hx)

/-- The boundary values. -/
def gi (x : ℝ) : ℝ := (fi (E x)).re

theorem fi_real {x : ℝ} (hx : x ∈ Jc) : fi (E x) = (gi x : ℂ) := by
  refine Complex.ext (by simp [gi]) ?_
  rw [Complex.ofReal_im]
  unfold fi
  rw [rootH_im Iim (den_E hx), norm_Er]; simp

theorem chart_fi : EdgeChart (fi ∘ E) (slab 0) hWin Jc univ gi := by
  refine ⟨⟨?_, ?_, ?_⟩, flat_J, fun x hx => ⟨mem_univ _, ?_⟩⟩
  · exact (conf_rootH Iim).diff.comp conf_E.diff conf_E.maps
  · exact (conf_rootH Iim).inj.comp conf_E.inj conf_E.maps
  · exact (conf_rootH Iim).maps.comp conf_E.maps
  · rw [← fi_real hx]
    exact ((rootH_deriv (den_E hx)).continuousAt.comp (f := E) continuous_E.continuousAt).continuousWithinAt.tendsto

/-- The correction of the chart, up to the circle. -/
def ci (γ : ℝ) (u : ℂ) : ℝ := Q γ * Real.log (2 / ‖1 + u‖ ^ 2)

theorem Sc_ne {u : ℂ} (hu : u ∈ Sc Jc) : 1 + u ≠ 0 := by
  rcases hu with hu | ⟨x, hx, rfl⟩
  · intro h
    have := (mem_p.1 hu).2
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at this
    exact lt_irrefl _ this
  · exact E_ne hx

theorem norm_fi {u : ℂ} (hu : u ∈ Sc Jc) : ‖deriv fi u‖ = 2 / ‖1 + u‖ ^ 2 := by
  have h := Sc_ne hu
  unfold fi
  rw [norm_deriv Iim (by rw [den_I]; exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) h), den_I]
  simp

theorem cont_ci (γ : ℝ) : ContinuousOn (ci γ) (Sc Jc) := by
  unfold ci
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun u hu => ?_)
  · exact continuousOn_const.div (by fun_prop) fun u hu => pow_ne_zero _ (norm_ne_zero_iff.2 (Sc_ne hu))
  · have := norm_pos_iff.2 (Sc_ne hu); positivity

/-- The pinned half-plane field in the chart, seen from the flat chart. -/
theorem slab_comp (γ : ℝ) (G : HField) :
    comp pWin fi G = chg γ pWin fi G + regular pWin fun u => -ci γ u := by
  have h1 := MoT.S03S2.chg_eq γ (conf_rootH Iim) G
  have h2 : regular pWin (corr γ fi) = regular pWin (ci γ) := MoT.S03S2.reg_congr fun u hu => by
    unfold corr ci; rw [norm_fi (Or.inl hu)]
  have c := (cont_ci γ).mono (subset_union_left : points pWin ⊆ Sc Jc)
  have h3 : regular pWin (ci γ) + regular pWin (fun u => -ci γ u) = 0 := by
    have c' : ContinuousOn (fun u => -ci γ u) (points pWin) := c.neg
    rw [← MoT.S03S2.reg_add (MoT.S03S2.loc_cont c) (MoT.S03S2.loc_cont c')]
    refine MoT.S03S2.fext fun φ => ?_
    have c2 : ContinuousOn (fun u => ci γ u + -ci γ u) (points pWin) := c.add c'
    rw [MoT.S03S2.reg_apply (MoT.S03S2.loc_cont c2)]; simp
  show comp pWin fi G = chg γ pWin fi G + _
  rw [show chg γ pWin fi G = comp pWin fi G + regular pWin (corr γ fi) from h1, h2, add_assoc, h3, add_zero]

theorem slab_chart (γ : ℝ) (G : HField) : slabF γ (chg γ pWin fi G) = chg γ (slab 0) (fi ∘ E) G := chg_comp γ (conf_rootH Iim) conf_E G

theorem good_fr {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ G ∂S24N8A.fr, Sk03.EdgeGood γ univ G :=
  S08L.good_edge hγ (S08L.flat_open isOpen_univ) ((S03S2.fields hγ).2.1 _ semi_pin.1)

theorem good_comp {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {G : HField} (H : Sk03.EdgeGood γ univ G) :
    GoodL γ (comp pWin fi G) ∧ ∀ B ⊆ Jc, MeasurableSet B → ML γ (comp pWin fi G) B =
      ∫⁻ x in B, ex (-(γ / 2 * ci γ (E x))) ∂edgeLen γ Jc (chg γ (slab 0) (fi ∘ E) G) := by
  obtain ⟨-, -, h1, h2⟩ := S03A4.edge_chart hγ (S08L.flat_open isOpen_univ) H chart_fi
  have h3 : GoodL γ (chg γ pWin fi G) := by
    unfold GoodL ML; rw [slab_chart]; exact h1.lim
  have h4 := good_add h3 (u := fun u => -ci γ u) (cont_ci γ).neg
  rw [← slab_comp] at h4
  refine ⟨h4.1, fun B hB hBm => ?_⟩
  rw [h4.2, withDensity_apply _ hBm]
  unfold ML
  rw [slab_chart]
  refine lintegral_congr fun x => ?_
  unfold ex; congr 2; ring

/-! ## Almost every free field is good -/

/-- A property of the pinned field, for all constants, passes to the free field of the disk. -/
theorem exchange_ae {P : PField → Prop} (mP : MeasurableSet {k | P k}) (h : ∀ᵐ G ∂S24N8A.fr, ∀ u, P (shift (comp pWin fi G) u)) :
    ∃ u, ∀ᵐ k ∂freeP, P (shift k u) := by
  have e := exchange Iim 0 (Ψ := {k | ¬P k}.indicator 1) (measurable_one.indicator mP.compl)
  have z : ∀ u : ℝ, ex (0 * u) = 1 := fun u => by rw [zero_mul, ex_zero]
  have r : regular pWin (fun z => -0 * pw Complex.I z) = 0 := by
    refine MoT.S03S2.fext fun φ => ?_
    have c : ContinuousOn (fun z => -0 * pw Complex.I z) (points pWin) := (continuous_pw Iim).continuousOn.const_mul _
    rw [MoT.S03S2.reg_apply (MoT.S03S2.loc_cont c)]; simp
  simp only [z, one_mul, r, add_zero] at e
  have l : ∫⁻ u : ℝ, ∫⁻ G, {k | ¬P k}.indicator 1 (shift (comp pWin (rootH Complex.I) G) u) ∂S24N8A.fr = 0 := by
    refine (lintegral_congr fun u => (lintegral_congr_ae ?_).trans lintegral_zero).trans lintegral_zero
    filter_upwards [h] with G hG
    exact indicator_of_notMem (s := {k | ¬P k}) (fun hn : ¬P _ => hn (hG u)) _
  rw [l] at e
  have mT : Measurable fun q : ℝ × PField => {k | ¬P k}.indicator (1 : PField → ℝ≥0∞) (shift q.2 q.1) :=
    (measurable_one.indicator mP.compl).comp (measurable_shift2.comp (measurable_snd.prodMk measurable_fst))
  have a := (lintegral_eq_zero_iff mT.lintegral_prod_right').1 e.symm
  obtain ⟨u, hu⟩ := a.exists
  refine ⟨u, ?_⟩
  have b := (lintegral_eq_zero_iff (mT.comp measurable_prodMk_left)).1 hu
  filter_upwards [b] with k hk
  by_contra hn
  have : {k | ¬P k}.indicator (1 : PField → ℝ≥0∞) (shift k u) = 0 := hk
  rw [indicator_of_mem (show shift k u ∈ {k | ¬P k} from hn)] at this
  exact one_ne_zero this

theorem shift_back (h : PField) (a : ℝ) : shift (shift h a) (-a) = h := by
  rw [shift_shift', add_neg_cancel, shift_zero']

theorem good_free {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂freeP, GoodL γ h := by
  obtain ⟨u, hu⟩ := exchange_ae (meas_good γ) ((good_fr hγ).mono fun G hG a => (good_shift (good_comp hγ hG).1 a).1)
  filter_upwards [hu] with h H
  have := (good_shift H (-u)).1
  rwa [shift_back] at this

end CriticalFK.P603
