import CriticalFK.P456GridB
import CriticalFK.P31Main
import MoT.S27F2B

/-! # P456. The jumps of the Cauchy path: one jump taken out (Mecke's formula) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide)
open P31 (JumpSpace cutoffSum cutoff TailGood)

variable {μ : Measure SP}

/-- The jumps of a path as a point measure. -/
def jm (w : SP) : Measure (ℝ≥0 × ℝ) := markMeasure {t | jump w.val t ≠ 0} (jump w.val)

/-- The jump measure `dx / (π x²)`. -/
def nuC : Measure ℝ := P31.levyMeasure (1 / Real.pi) 1 false

instance : SigmaFinite nuC := by unfold nuC; infer_instance

lemma cadlag_step (z : ℝ≥0 × ℝ) : IsCadlag fun t : ℝ≥0 => if z.1 ≤ t then z.2 else 0 := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : z.1 ≤ a
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [ite_eq_left h, ite_eq_left (h.trans (le_of_lt hu))]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 h))] with u hu
      rw [ite_eq_right h, ite_eq_right (not_le.2 hu)]
  · by_cases h : z.1 < a
    · refine ⟨z.2, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u hu
      rw [ite_eq_left (le_of_lt hu)]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [ite_eq_right (not_le.2 (lt_of_lt_of_le hu (not_lt.1 h)))]

/-- The path with one jump more. -/
def add (z : ℝ≥0 × ℝ) (w : SP) : SP := ⟨fun t => w.val t + if z.1 ≤ t then z.2 else 0, w.2.add (cadlag_step z)⟩

lemma meas_add : Measurable fun p : (ℝ≥0 × ℝ) × SP => add p.1 p.2 :=
  meas_path fun t => ((meas_at t).comp measurable_snd).add
    (.ite (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const) (measurable_snd.comp measurable_fst) measurable_const)

/-! ## The path as a function of its jumps -/

lemma meas_cutoffSum (δ : ℝ) (t : ℝ≥0) : Measurable fun ν : Measure JumpSpace => cutoffSum ν δ t := by
  unfold cutoffSum
  have h : ∀ {A : Set JumpSpace} {f : JumpSpace → ℝ≥0∞}, MeasurableSet A → Measurable f →
      Measurable fun ν : Measure JumpSpace => ∫⁻ z in A, f z ∂ν := by
    intro A f hA hf
    simp_rw [← lintegral_indicator hA]
    exact Measure.measurable_lintegral (hf.indicator hA)
  exact (h (measurableSet_Ioc.prod measurableSet_Ioi) (by fun_prop)).ennreal_toReal.sub
    (h (measurableSet_Ioc.prod measurableSet_Iio) (by fun_prop)).ennreal_toReal

/-- The values at the dyadic times, read from the jumps. -/
def rd (ν : Measure JumpSpace) (m : ℕ) : ℝ := limsup (fun n => cutoffSum ν (cutoff n) (dy m)) atTop

lemma meas_rd : Measurable rd := measurable_pi_iff.2 fun m => .limsup fun n => meas_cutoffSum _ _

lemma cutoffSum_dirac {ν : Measure JumpSpace} (h : TailGood ν) {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) {z : JumpSpace} (hz : 0 < z.1) :
    cutoffSum (ν + Measure.dirac z) δ t = cutoffSum ν δ t + if z.1 ≤ t ∧ δ < |z.2| then z.2 else 0 := by
  have h1 : ∀ {A : Set JumpSpace} {f : JumpSpace → ℝ≥0∞}, MeasurableSet A → Measurable f →
      ∫⁻ y in A, f y ∂(ν + Measure.dirac z) = (∫⁻ y in A, f y ∂ν) + if z ∈ A then f z else 0 := by
    intro A f hA hf
    rw [Measure.restrict_add, lintegral_add_measure, ← lintegral_indicator hA f (μ := Measure.dirac z), lintegral_dirac' _ (hf.indicator hA)]
    rfl
  unfold cutoffSum
  rw [h1 (measurableSet_Ioc.prod measurableSet_Ioi) (by fun_prop), h1 (measurableSet_Ioc.prod measurableSet_Iio) (by fun_prop),
    ENNReal.toReal_add (h δ hδ t).1 (by split_ifs <;> simp), ENNReal.toReal_add (h δ hδ t).2 (by split_ifs <;> simp)]
  by_cases ht : z.1 ≤ t
  · rcases lt_trichotomy z.2 0 with hx | hx | hx
    · have e1 : z ∉ Ioc 0 t ×ˢ Ioi δ := fun hm => by have := hm.2; simp only [mem_Ioi] at this; linarith
      have e2 : z ∈ Ioc 0 t ×ˢ Iio (-δ) ↔ δ < |z.2| := by
        rw [abs_of_neg hx]; exact ⟨fun hm => by have := hm.2; simp only [mem_Iio] at this; linarith, fun hm => ⟨⟨hz, ht⟩, by simp only [mem_Iio]; linarith⟩⟩
      simp only [e1, e2, ht, true_and, if_false]
      split_ifs with h3
      · rw [ENNReal.toReal_ofReal (by linarith)]; simp; ring
      · simp
    · have e1 : z ∉ Ioc 0 t ×ˢ Ioi δ := fun hm => by have := hm.2; simp only [mem_Ioi] at this; linarith
      have e2 : z ∉ Ioc 0 t ×ˢ Iio (-δ) := fun hm => by have := hm.2; simp only [mem_Iio] at this; linarith
      simp [e1, e2, hx]
    · have e1 : z ∉ Ioc 0 t ×ˢ Iio (-δ) := fun hm => by have := hm.2; simp only [mem_Iio] at this; linarith
      have e2 : z ∈ Ioc 0 t ×ˢ Ioi δ ↔ δ < |z.2| := by
        rw [abs_of_pos hx]; exact ⟨fun hm => hm.2, fun hm => ⟨⟨hz, ht⟩, hm⟩⟩
      simp only [e1, e2, ht, true_and, if_false]
      split_ifs with h3
      · rw [ENNReal.toReal_ofReal hx.le]; simp; ring
      · simp
  · have e1 : ∀ B : Set ℝ, z ∉ Ioc 0 t ×ˢ B := fun B hm => ht hm.1.2
    simp [e1, ht]

lemma rd_eq {ν : Measure JumpSpace} {w : SP} (h : ∀ t, Tendsto (fun n => cutoffSum ν (cutoff n) t) atTop (𝓝 (w.val t))) :
    rd ν = fun m => w.val (dy m) := funext fun m => (h (dy m)).limsup_eq

lemma rd_add {ν : Measure JumpSpace} (hg : TailGood ν) {w : SP} (h : ∀ t, Tendsto (fun n => cutoffSum ν (cutoff n) t) atTop (𝓝 (w.val t)))
    {z : JumpSpace} (hz : 0 < z.1) : rd (ν + Measure.dirac z) = fun m => (add z w).val (dy m) := by
  refine rd_eq fun t => ?_
  have e : ∀ n, cutoffSum (ν + Measure.dirac z) (cutoff n) t = cutoffSum ν (cutoff n) t + if z.1 ≤ t ∧ cutoff n < |z.2| then z.2 else 0 :=
    fun n => cutoffSum_dirac hg (by unfold cutoff; positivity) t hz
  simp only [e]
  refine (h t).add (tendsto_const_nhds.congr' ?_)
  by_cases h0 : z.2 = 0
  · exact .of_forall fun n => by simp [h0]
  · filter_upwards [P31.cutoff_tendsto.eventually (gt_mem_nhds (abs_pos.2 h0))] with n hn
    simp [hn]

/-- The sigma algebra of the path space is that of the values at dyadic times. -/
lemma comap_dy : (inferInstance : MeasurableSpace SP) ≤ MeasurableSpace.comap (fun (w : SP) (m : ℕ) => w.val (dy m)) inferInstance := by
  intro A hA
  obtain ⟨A', hA', h⟩ := comap_Vr _ (measurable_snd hA : MeasurableSet (Prod.snd ⁻¹' A : Set E))
  refine ⟨(fun v => (((0 : ℝ), (0 : ℝ)), v)) ⁻¹' A', (measurable_const.prodMk measurable_id) hA', ?_⟩
  ext w
  have := Set.ext_iff.1 h (((0 : ℝ), (0 : ℝ)), w)
  exact this

/-- Functions of a path are functions of the values at the dyadic times. -/
lemma factor {X : Type} [MeasurableSpace X] {F : X × SP → ℝ≥0∞} (hF : Measurable F) :
    ∃ F' : X × (ℕ → ℝ) → ℝ≥0∞, Measurable F' ∧ ∀ x w, F (x, w) = F' (x, fun m => w.val (dy m)) := by
  let j : X × SP → X × (ℕ → ℝ) := fun p => (p.1, fun m => p.2.val (dy m))
  have h1 : Measurable[MeasurableSpace.comap j inferInstance] (fun p : X × SP => p.1) := fun A hA => ⟨Prod.fst ⁻¹' A, measurable_fst hA, rfl⟩
  have h2 : Measurable[MeasurableSpace.comap j inferInstance] (fun p : X × SP => p.2) := fun A hA => by
    obtain ⟨A', hA', rfl⟩ := comap_dy A hA
    exact ⟨Prod.snd ⁻¹' A', measurable_snd hA', rfl⟩
  have h3 : Measurable[MeasurableSpace.comap j inferInstance] F := by
    have h4 : Measurable[MeasurableSpace.comap j inferInstance] (fun p : X × SP => (p.1, p.2)) := h1.prodMk h2
    exact hF.comp h4
  obtain ⟨F', hF', e⟩ := h3.exists_eq_measurable_comp
  exact ⟨F', hF', fun x w => congrFun e (x, w)⟩

/-- **Mecke's formula** for the jumps of the Cauchy path. -/
theorem mecke (hμ : IsCauchySide μ) {F : (ℝ≥0 × ℝ) × SP → ℝ≥0∞} (hF : Measurable F) {K : SP → ℝ≥0∞} (hK : Measurable K)
    (h : ∀ᵐ w ∂μ, K w = ∫⁻ z, F (z, w) ∂jm w) :
    ∫⁻ w, K w ∂μ = ∫⁻ z, ∫⁻ w, F (z, add z w) ∂μ ∂leb.prod nuC := by
  obtain ⟨Ω, mΩ, P, N, Y, V, 𝓕, hc⟩ := P31.cauchy_stable_coupling_exists (1 / Real.pi) (by positivity)
  have hP := hc.probability
  have hR := hc.realizations false P31.criticalIndex 0
  set N' : Ω → Measure JumpSpace := fun ω => P31.transportAtoms P31.criticalIndex false (N 0 ω) with hN'
  let Z : Ω → SP := fun ω => ⟨P31.eval (Y false P31.criticalIndex 0 ω), P31.cadlag_eval _⟩
  have hZ : Measurable Z := meas_path fun t => (P31.measurable_eval_path t).comp hR.measurable_path
  have hZl : ∀ t : ℝ≥0, HasLaw (fun ω => (Z ω).val t) (cauchyMeasure 0 t) P := by
    intro t
    have hm : Measurable fun ω => (Z ω).val t := (meas_at t).comp hZ
    have : IsProbabilityMeasure (P.map fun ω => (Z ω).val t) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine ⟨hm.aemeasurable, Measure.ext_of_charFun (funext fun ξ => ?_)⟩
    rw [F04.cauchy_characteristic, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    have h1 := hc.characteristic 0 t ξ
    refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) (h1.trans ?_)
    · change Complex.exp (ξ * ((Z ω).val t) * Complex.I) = Complex.exp (Complex.I * ξ * ((Z ω).val t))
      congr 1; ring
    · congr 2
      have : Real.pi * (1 / Real.pi) * (t : ℝ) * |ξ| = t * |ξ| := by
        rw [mul_one_div_cancel Real.pi_ne_zero, one_mul]
      exact_mod_cast this
  have hlaw : P.map Z = μ := by
    have := hμ.prob
    have e := (MoT.Pf.S27_F1.identDistrib_of_isLevy hR.stable.toIsLevy hμ.levy fun t =>
      ⟨(hZl t).aemeasurable, (hμ.law t).aemeasurable, (hZl t).map_eq.trans (hμ.law t).map_eq.symm⟩).map_eq
    have hv : Measurable fun w : SP => w.val := measurable_subtype_coe
    refine Measure.ext fun A hA => ?_
    obtain ⟨B, hB, rfl⟩ := (show MeasurableSet[MeasurableSpace.comap (fun w : SP => w.val) MeasurableSpace.pi] A from hA)
    rw [← Measure.map_apply hv hB, ← Measure.map_apply hv hB, Measure.map_map hv hZ]
    exact congrArg (· B) e
  have hpo : IsPoisson N' (leb.prod nuC) P := hR.poisson
  have hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => cutoffSum (N' ω) (cutoff n) t) atTop (𝓝 ((Z ω).val t)) := by
    filter_upwards [hR.compensated] with ω hω t
    refine ((hω t).tendsto_at (mem_Iic.2 le_rfl)).congr fun n => ?_
    simp [P31.compensatedSum, P31.cutoffDrift, P31.criticalIndex, hN']
  have hgood : ∀ᵐ ω ∂P, TailGood (N' ω) := P31.tail_good (by positivity) _ _ hR.poisson
  obtain ⟨F', hF', e⟩ := factor hF
  have key := MoT.POIA.mecke hpo hR.measurable_atoms.aemeasurable (F := fun z ν => F' (z, rd ν))
    (hF'.comp (measurable_fst.prodMk (meas_rd.comp measurable_snd)))
  rw [← hlaw, lintegral_map hK hZ]
  have hK' : ∀ᵐ ω ∂P, K (Z ω) = ∫⁻ z, F (z, Z ω) ∂jm (Z ω) := ae_of_ae_map hZ.aemeasurable (hlaw ▸ h)
  refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
  · filter_upwards [hK', hR.atoms, hlim] with ω h1 h2 h3
    rw [h1]
    refine Eq.trans ?_ (congrArg (fun ν => ∫⁻ z, F' (z, rd (N' ω)) ∂ν) h2).symm
    refine lintegral_congr fun z => ?_
    rw [e, rd_eq h3]
  · have h0 : ∀ᵐ z ∂leb.prod nuC, 0 < z.1 := by
      have : (leb.prod nuC) (({0} : Set ℝ≥0) ×ˢ univ) = 0 := by rw [Measure.prod_prod, MoT.Pf.S02_B3.leb_singleton, zero_mul]
      refine (measure_eq_zero_iff_ae_notMem.1 this).mono fun z hz => pos_iff_ne_zero.2 fun h0 => hz ⟨h0, trivial⟩
    filter_upwards [h0] with z hz
    have hm : Measurable fun w : SP => F (z, add z w) := hF.comp (measurable_const.prodMk (meas_add.comp (measurable_const.prodMk measurable_id)))
    rw [lintegral_map hm hZ]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood, hlim] with ω h1 h2
    rw [e, rd_add h1 h2 hz]

end CriticalFK.P456
