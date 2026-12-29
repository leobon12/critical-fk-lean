import CriticalFK.P603Mean
import MoT.S33P3AA

/-! P603, the rooted formula for the length on the circle: the free field seen from one, and from two, points chosen by the length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03A5 MoT.S03A12 CriticalFK.S49

variable {γ : ℝ}

/-! ## The length as a kernel; atoms -/

theorem ML_props (γ : ℝ) (h : PField) : ML γ h Jcᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ Jc → ML γ h K < ⊤ := by
  unfold ML edgeLen
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · exact ⟨rfl, fun _ _ _ => by simp⟩

/-- Pieces of the interval on which the length is finite. -/
def cN (x : ℝ) : ℕ := if |x| < π then ⌊(π - |x|)⁻¹⌋₊ else 0

theorem measurable_cN : Measurable cN :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const) (Nat.measurable_floor.comp (measurable_const.sub measurable_norm).inv) measurable_const

theorem exists_kerL (γ : ℝ) : ∃ κ : Kernel PField ℝ, IsSFiniteKernel κ ∧ ∀ h, κ h = ML γ h := by
  obtain ⟨κ, h1, h2⟩ := S33P3A.exists_ker (measurable_ML γ) measurable_cN
  refine ⟨κ, h1, fun h => h2 h fun n => ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hsub : cN ⁻¹' {n} ⊆ Jcᶜ ∪ Icc (-(π - (n + 1 : ℝ)⁻¹)) (π - (n + 1 : ℝ)⁻¹) := fun x hx => by
    by_cases hp : |x| < π
    · right
      have h3 : ⌊(π - |x|)⁻¹⌋₊ = n := by have : cN x = n := hx; rwa [cN, ite_eq_left hp] at this
      have h4 : (π - |x|)⁻¹ < n + 1 := h3 ▸ Nat.lt_floor_add_one _
      have h5 : (n + 1 : ℝ)⁻¹ < π - |x| := inv_lt_of_inv_lt₀ (sub_pos.2 hp) h4
      exact abs_le.1 (by linarith)
    · exact Or.inl fun hx => hp (abs_lt.2 hx)
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt (ENNReal.add_lt_top.2 ⟨?_, (ML_props γ h).2 _ isCompact_Icc fun x hx => ?_⟩)
  · rw [(ML_props γ h).1]; exact ENNReal.zero_lt_top
  · have := inv_pos.2 hn
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem sfin_ML (γ : ℝ) (h : PField) : SFinite (ML γ h) := by
  obtain ⟨κ, h1, h2⟩ := exists_kerL γ
  rw [← h2]; infer_instance

theorem measurable_lint {X : Type} [MeasurableSpace X] {f : X → PField} (hf : Measurable f) {F : X × ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a => ∫⁻ x, F (a, x) ∂ML γ (f a) := by
  obtain ⟨κ, h1, h2⟩ := exists_kerL γ
  have h : Measurable fun a => ∫⁻ x, F (a, x) ∂(κ.comap f hf) a := hF.lintegral_kernel_prod_right'
  simpa only [Kernel.comap_apply, h2] using h

/-- The mass of the atoms. -/
def atoms (γ : ℝ) (h : PField) : ℝ≥0∞ := ∫⁻ x, ML γ h {x} ∂ML γ h

theorem measurable_atoms (γ : ℝ) : Measurable (atoms γ) := by
  obtain ⟨κ, h1, h2⟩ := exists_kerL γ
  have hs : MeasurableSet {q : (PField × ℝ) × ℝ | q.2 = q.1.2} := measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
  have h3 : Measurable fun q : PField × ℝ => (κ.comap Prod.fst measurable_fst) q (Prod.mk q ⁻¹' {q : (PField × ℝ) × ℝ | q.2 = q.1.2}) :=
    Kernel.measurable_kernel_prodMk_left hs
  refine measurable_lint (γ := γ) measurable_id (F := fun q => ML γ q.1 {q.2}) ?_
  have e : ∀ q : PField × ℝ, Prod.mk q ⁻¹' {q : (PField × ℝ) × ℝ | q.2 = q.1.2} = {q.2} := fun q => by
    ext y; simp
  simpa only [Kernel.comap_apply, h2, e] using h3

theorem atoms_zero {h : PField} (H : atoms γ h = 0) (x : ℝ) : ML γ h {x} = 0 := by
  by_contra hx
  have h1 : ML γ h {x} * ML γ h {x} ≤ atoms γ h := by
    have : ∫⁻ y in {x}, ML γ h {y} ∂ML γ h ≤ atoms γ h := setLIntegral_le_lintegral _ _
    rwa [lintegral_singleton] at this
  rw [H] at h1
  exact hx (by simpa using h1)

theorem atoms_of {h : PField} (H : ∀ x, ML γ h {x} = 0) : atoms γ h = 0 := by unfold atoms; simp [H]

/-- Good for the length: limit and no atoms. -/
def Good2 (γ : ℝ) (h : PField) : Prop := GoodL γ h ∧ atoms γ h = 0

theorem meas_good2 (γ : ℝ) : MeasurableSet {h | Good2 γ h} := (meas_good γ).inter (measurable_atoms γ (measurableSet_singleton 0))

theorem good2_add {h : PField} (H : Good2 γ h) {u : ℂ → ℝ} (hu : ContinuousOn u (Sc Jc)) : Good2 γ (h + regular pWin u) := by
  have h1 := good_add H.1 hu
  exact ⟨h1.1, atoms_of fun x => by rw [h1.2]; exact withDensity_absolutelyContinuous _ _ (atoms_zero H.2 x)⟩

theorem good2_free (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂freeP, Good2 γ h := by
  have hd := (diffuse_support hγ).2 hWin univ S24N8A.fr (S08L.flat_open isOpen_univ) ((S03S2.fields hγ).2.1 _ semi_pin.1)
  have h1 : ∀ᵐ G ∂S24N8A.fr, ∀ u, Good2 γ (shift (comp pWin fi G) u) := by
    filter_upwards [good_fr hγ, hd] with G hG hD u
    refine good2_add ⟨(good_comp hγ hG).1, atoms_of fun x => ?_⟩ continuousOn_const
    by_cases hx : x ∈ Jc
    · rw [(good_comp hγ hG).2 {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x)]
      refine setLIntegral_measure_zero _ _ ?_
      rw [(S03A4.edge_chart hγ (S08L.flat_open isOpen_univ) hG chart_fi).2.2.2 {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]
      exact hD.1 _
    · exact measure_mono_null (singleton_subset_iff.2 hx) (ML_props γ _).1
  obtain ⟨u, hu⟩ := exchange_ae (meas_good2 γ) h1
  filter_upwards [hu] with h H
  have := good2_add H (u := fun _ => -u) continuousOn_const
  rwa [← shift_reg, shift_back] at this

/-! ## The potential of the kernel -/

theorem Sc_nz {z : ℂ} (hz : z ∈ Sc Jc) : z ≠ 0 := by
  rcases hz with hz | ⟨x, -, rfl⟩
  · exact p_ne hz
  · exact Complex.exp_ne_zero _

theorem kerD_split {z : ℂ} (hz : z ≠ 0) : ∀ᵐ w : ℂ, kerD w z = kerC w z + kerC w (star z)⁻¹ - Real.log ‖z‖ := by
  filter_upwards [Measure.ae_ne volume (star z)⁻¹] with w hw
  have hs : star z ≠ 0 := star_ne_zero.2 hz
  have h1 : 1 - w * star z = -(star z * (w - (star z)⁻¹)) := by field_simp; ring
  unfold kerD kerC
  rw [h1, norm_neg, norm_mul, norm_star, Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 (sub_ne_zero.2 hw))]
  ring

theorem loc_kerD {z : ℂ} (hz : z ≠ 0) : LocallyIntegrableOn (fun w => kerD w z) (points pWin) := by
  have h := (((loc_kerC z).add (loc_kerC (star z)⁻¹)).sub (locallyIntegrable_const (Real.log ‖z‖))).locallyIntegrableOn (points pWin)
  exact h.congr (ae_restrict_of_ae ((kerD_split hz).mono fun w hw => hw.symm))

theorem pot_kerD (φ : Test pWin) : ContinuousOn (potL kerD φ) (Sc Jc) := by
  have c1 : ContinuousOn (fun z => potL kerC φ (star z)⁻¹) (Sc Jc) :=
    (continuous_potC φ).comp_continuousOn (continuous_star.continuousOn.inv₀ fun z hz => star_ne_zero.2 (Sc_nz hz))
  have c2 : ContinuousOn (fun z : ℂ => Real.log ‖z‖ * ∫ w, φ w) (Sc Jc) :=
    (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (Sc_nz hz)).mul continuousOn_const
  refine (((continuous_potC φ).continuousOn.add c1).sub c2).congr fun z hz => ?_
  show potL kerD φ z = potL kerC φ z + potL kerC φ (star z)⁻¹ - Real.log ‖z‖ * ∫ w, φ w
  unfold potL
  rw [← integral_const_mul, ← integral_add (int_kerC φ z) (int_kerC φ _), ← integral_sub (f := fun w => kerC w z * φ w + kerC w (star z)⁻¹ * φ w)
    ((int_kerC φ z).add (int_kerC φ _)) ((integrable_test φ).const_mul _)]
  refine integral_congr_ae ((kerD_split (Sc_nz hz)).mono fun w hw => ?_)
  simp only [hw]; ring

theorem weylian (hγ : γ ∈ Ioo 0 2) :
    Weylian freeP volume (ML γ) Jc (fun x : ℝ => E x) (Sc Jc) (γ / 2) kerD fun _ _ => 0 where
  gauss := gauss_free
  ker := ⟨kerD, Ker.mono p_le_d ker_kerD, fun _ _ _ _ => rfl⟩
  opT := isOpen_Ioo
  cont := continuous_E.comp Complex.continuous_ofReal
  maps := fun x hx => Or.inr ⟨x, hx, rfl⟩
  sub := subset_union_left
  cg := continuousOn_const
  pot := pot_kerD
  loc := fun z hz => loc_kerD (Sc_nz hz)
  meas := measurable_ML γ
  off := Eventually.of_forall fun h => (ML_props γ h).1
  weyl := (good_free hγ).mono fun h H u hu => (good_add H hu).2
  mean := fun B hB hBm => by rw [mean_free hγ hB hBm]; simp

/-! ## One point -/

/-- The logarithm at the point `exp(ix)`. -/
def insL (γ x : ℝ) (w : ℂ) : ℝ := -γ * Real.log ‖w - E x‖

theorem insL_eq (γ x : ℝ) (w : ℂ) : γ / 2 * kerD w (E x) = insL γ x w := by
  have h1 : E x * star (E x) = 1 := by
    have := Complex.mul_conj (E x)
    rw [Complex.normSq_eq_norm_sq, norm_Er] at this
    simpa using this
  have h2 : ‖1 - w * star (E x)‖ = ‖w - E x‖ := by
    rw [← h1, ← sub_mul, norm_mul, norm_star, norm_Er, mul_one, norm_sub_rev]
  unfold kerD insL
  rw [h2]; ring

theorem one_point (hγ : γ ∈ Ioo 0 2) {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, ∫⁻ x, F (h, x) ∂ML γ h ∂freeP = ∫⁻ x in Jc, ∫⁻ h, F (h + regular pWin (insL γ x), x) ∂freeP := by
  have h := (weylian hγ).camp (m := fun _ => 0) continuousOn_const hF
  have z : regular pWin (fun _ : ℂ => (0 : ℝ)) = 0 := by
    refine MoT.S03S2.fext fun φ => ?_
    rw [MoT.S03S2.reg_apply (MoT.S03S2.loc_cont continuousOn_const)]; simp
  simp only [z, add_zero, zero_add, mul_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, one_mul, insL_eq] at h
  exact h

/-- The bad set as a function of the field and the point. -/
theorem good_ins (hγ : γ ∈ Ioo 0 2) : ∀ᵐ x ∂volume.restrict Jc, ∀ᵐ h ∂freeP, Good2 γ (h + regular pWin (insL γ x)) := by
  let b : PField → ℝ≥0∞ := {h | ¬Good2 γ h}.indicator 1
  have mb : Measurable b := measurable_one.indicator (meas_good2 γ).compl
  have hb : ∀ h, b h = 0 → Good2 γ h := fun h h0 => by
    by_contra hn
    have : b h = 1 := indicator_of_mem (s := {h | ¬Good2 γ h}) hn _
    rw [h0] at this; exact zero_ne_one this
  have h := one_point hγ (F := fun q => b q.1) (mb.comp measurable_fst)
  have l : ∫⁻ h, ∫⁻ _x, b h ∂ML γ h ∂freeP = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [good2_free hγ] with h hh
    have : b h = 0 := indicator_of_notMem (s := {h | ¬Good2 γ h}) (fun hn : ¬_ => hn hh) _
    simp [this]
  rw [l] at h
  have mi : Measurable fun q : ℝ × PField => q.2 + regular pWin (insL γ q.1) := by
    refine MoT.S03S2.meas_add measurable_snd ?_
    refine MoT.S03S2.meas_reg (u := fun (q : ℝ × PField) z => insL γ q.1 z) ?_ fun q => ?_
    · unfold insL
      have : Measurable fun q : (ℝ × PField) × ℂ => E (q.1.1 : ℂ) :=
        continuous_E.measurable.comp (Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst))
      exact (Real.measurable_log.comp (measurable_snd.sub this).norm).const_mul _
    · have := (loc_kerD (z := E q.1) (Complex.exp_ne_zero _)).smul (γ / 2)
      exact this.congr (Eventually.of_forall fun w => insL_eq γ q.1 w)
  have m2 : Measurable fun x => ∫⁻ h, b (h + regular pWin (insL γ x)) ∂freeP := (mb.comp mi).lintegral_prod_right'
  filter_upwards [(lintegral_eq_zero_iff m2).1 h.symm] with x hx
  have m3 : Measurable fun h : PField => b (h + regular pWin (insL γ x)) := mb.comp (Lib.N25_2.measurable_add_fld _)
  filter_upwards [(lintegral_eq_zero_iff m3).1 hx] with h hh using hb _ hh

/-! ## The length of the field with an insertion -/

theorem rest_free (U : Window) (h : Fld U) (hU : U ≤ U) : restrictField U h = h := by
  refine MoT.S03S2.fext fun φ => ?_
  rw [restrict_eval hU]
  congr 1
  exact DFunLike.ext _ _ fun z => asTest_apply hU φ z

theorem E_injr {x y : ℝ} (hx : x ∈ Jc) (hy : y ∈ Jc) (h : E x = E y) : x = y := by
  have := E_inj (z := x) (v := y) (by rw [Complex.ofReal_re]; exact abs_lt.2 hx) (by rw [Complex.ofReal_re]; exact abs_lt.2 hy) h
  exact_mod_cast this

theorem cont_ins (γ x : ℝ) {S : Set ℂ} (h : ∀ w ∈ S, w ≠ E x) : ContinuousOn (insL γ x) S :=
  continuousOn_const.mul ((continuous_id.sub continuous_const).norm.continuousOn.log fun w hw => norm_ne_zero_iff.2 (sub_ne_zero.2 (h w hw)))

theorem p_neE {w : ℂ} (hw : w ∈ points pWin) (x : ℝ) : w ≠ E x := fun h => by
  have := (mem_p.1 hw).2
  rw [h, norm_Er] at this; exact lt_irrefl _ this

theorem ML_ins {x : ℝ} (hx : x ∈ Jc) {h : PField} (H : Good2 γ h) (H' : Good2 γ (h + regular pWin (insL γ x))) :
    ML γ (h + regular pWin (insL γ x)) = (ML γ h).withDensity fun y => ex (γ / 2 * insL γ x (E y)) := by
  let I : Set ℝ := Jc \ {x}
  have hI : IsOpen I := isOpen_Ioo.sdiff isClosed_singleton
  have hIJ : I ⊆ Jc := sdiff_subset
  have cu : ContinuousOn (fun z => insL γ x (E z)) (points (slab 0) ∪ onLine I) := by
    refine (cont_ins γ x (S := Sc I) fun w hw => ?_).comp continuous_E.continuousOn (maps_Sc I)
    rcases hw with hw | ⟨y, hy, rfl⟩
    · exact p_neE hw x
    · exact fun h => hy.2 (E_injr hy.1 hx h)
  have full : ∀ {k : PField}, Good2 γ k → (ML γ k).restrict I = ML γ k := fun {k} K => by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ?_)
    refine measure_mono_null (t := Jcᶜ ∪ {x}) (fun y hy => ?_) (measure_union_null (ML_props γ k).1 (atoms_zero K.2 x))
    by_cases h1 : y ∈ Jc
    · right; by_contra h2; exact hy ⟨h1, h2⟩
    · exact Or.inl h1
  have loc : ∀ {k : PField}, Good2 γ k → QuantumZipper.IsVagueLimitOnR I (edgeSeq γ (slabF γ k)) (edgeLen γ I (slabF γ k)) ∧
      edgeLen γ I (slabF γ k) = ML γ k := fun {k} K => by
    have h1 := S03A4.edge_restrict (le_refl (slab 0)) (flat_sub hI hIJ) hIJ K.1
    rw [rest_free _ _ le_rfl] at h1
    exact ⟨h1.1, h1.2.trans (full K)⟩
  rw [← (loc H').2, slab_add γ h (cont_ins γ x fun w hw => p_neE hw x), (lim_add (flat_sub hI hIJ) (loc H).1 cu).2, (loc H).2]
  rfl

/-! ## Two points -/

theorem ins_weight (_hγ : 0 < γ) {x y : ℝ} (hx : x ∈ Jc) (hy : y ∈ Jc) (h : y ≠ x) :
    ex (γ / 2 * insL γ x (E y)) = ENNReal.ofReal (‖E x - E y‖ ^ (-(γ ^ 2 / 2))) := by
  have h1 : 0 < ‖E x - E y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => h (E_injr hx hy e).symm)
  unfold ex insL
  rw [Real.rpow_def_of_pos h1, norm_sub_rev (E y)]
  congr 2; ring

theorem two_point (hγ : γ ∈ Ioo 0 2) {G : PField × ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, ∫⁻ x, ∫⁻ y, G (h, x, y) ∂ML γ h ∂ML γ h ∂freeP =
      ∫⁻ x in Jc, ∫⁻ y in Jc, ENNReal.ofReal (‖E x - E y‖ ^ (-(γ ^ 2 / 2))) *
        ∫⁻ h, G (h + regular pWin (insL γ x) + regular pWin (insL γ y), x, y) ∂freeP := by
  have mF : Measurable fun q : PField × ℝ => ∫⁻ y, G (q.1, q.2, y) ∂ML γ q.1 :=
    measurable_lint (γ := γ) (measurable_fst (α := PField) (β := ℝ)) (F := fun q => G (q.1.1, q.1.2, q.2))
      (hG.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [one_point hγ mF]
  have mJ : MeasurableSet Jc := measurableSet_Ioo
  refine lintegral_congr_ae ?_
  filter_upwards [good_ins hγ, ae_restrict_mem mJ] with x hg hx
  have cI : Measurable fun y : ℝ => ex (γ / 2 * insL γ x (E y)) := by
    unfold insL
    exact measurable_ex.comp (((Real.measurable_log.comp ((continuous_E.comp Complex.continuous_ofReal).measurable.sub_const _).norm).const_mul _).const_mul _)
  have mGx : ∀ h : PField, Measurable fun y => G (h, x, y) := fun h => hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have mK : Measurable fun q : PField × ℝ => ex (γ / 2 * insL γ x (E q.2)) * G (q.1 + regular pWin (insL γ x), x, q.2) :=
    (cI.comp measurable_snd).mul (hG.comp (((Lib.N25_2.measurable_add_fld _).comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))
  have e1 : ∫⁻ h, ∫⁻ y, G (h + regular pWin (insL γ x), x, y) ∂ML γ (h + regular pWin (insL γ x)) ∂freeP =
      ∫⁻ h, ∫⁻ y, ex (γ / 2 * insL γ x (E y)) * G (h + regular pWin (insL γ x), x, y) ∂ML γ h ∂freeP := by
    refine lintegral_congr_ae ?_
    filter_upwards [good2_free hγ, hg] with h h1 h2
    rw [ML_ins hx h1 h2]
    exact lintegral_withDensity_eq_lintegral_mul _ cI (mGx _)
  refine e1.trans ((one_point hγ mK).trans (lintegral_congr_ae ?_))
  have hne : ∀ᵐ y ∂volume.restrict Jc, y ≠ x := ae_restrict_of_ae (Measure.ae_ne volume x)
  filter_upwards [ae_restrict_mem mJ, hne] with y hy hyx
  rw [lintegral_const_mul' _ _ (ex_ne_top _), ins_weight hγ.1 hx hy hyx]
  congr 1
  refine lintegral_congr fun h => ?_
  rw [add_right_comm]

end CriticalFK.P603
