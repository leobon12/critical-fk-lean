import CriticalFK.P435Class
import CriticalFK.P291Law
import CriticalFK.P88Read

/-! P435, second cut, part 2: the critical length of ONE ray, read from the field near this ray only (`S41.bank` is zero if the length does
not exist on the other ray), its rules, and the readings `bt s k Θ` of a bead: the points of the ray are sampled by length, and `Θ` sees the
field in the chart in which the sampled point is at distance 1. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open MoT.POIA (nexp nexp_add nexp_le_one measurable_nexp nexp_zero)
open CriticalFK.P291 (CG rf rf_apply sgn sgn_ne)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-! ## Finite measures -/

/-- The measure if it is finite, else 0. -/
def fv {X : Type} [MeasurableSpace X] (μ : Measure X) : Measure X := if μ univ < ⊤ then μ else 0

instance {X : Type} [MeasurableSpace X] (μ : Measure X) : IsFiniteMeasure (fv μ) := ⟨by
  unfold fv; split_ifs with h
  · exact h
  · simp⟩

theorem fv_eq {X : Type} [MeasurableSpace X] {μ : Measure X} (h : μ univ < ⊤) : fv μ = μ := ite_eq_left h

theorem measurable_fv {X T : Type} [MeasurableSpace X] [MeasurableSpace T] {κ : T → Measure X} (h : Measurable κ) : Measurable fun t => fv (κ t) :=
  Measurable.ite (((Measure.measurable_coe MeasurableSet.univ).comp h) measurableSet_Iio) h measurable_const

/-- Integrals against a Borel family of finite measures. -/
theorem measurable_lint {X T : Type} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] [MeasurableSpace T] {κ : T → Measure X} (h : Measurable κ)
    (hf : ∀ t, IsFiniteMeasure (κ t)) {f : T × X → ℝ≥0∞} (mf : Measurable f) : Measurable fun t => ∫⁻ x, f (t, x) ∂κ t := by
  have h1 := P88.measurable_map_family h hf (φ := fun t x => f (t, x)) mf
  have h2 := (Measure.measurable_lintegral measurable_id).comp h1
  refine (congrArg Measurable (funext fun t => ?_)).mp h2
  exact lintegral_map measurable_id (mf.comp measurable_prodMk_left)

/-! ## The length of a ray -/

theorem meas_ray (s : Side) : MeasurableSet s.ray := measurableSet_lt measurable_const (measurable_const_mul _)
theorem open_ray (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
theorem ray_ne (s : Side) : s.ray ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 => by
  rw [mem_singleton_iff.1 h0] at hx
  have : 0 < s.sign * 0 := hx
  simp at this
theorem flat_ray (s : Side) : FlatEdge hWin s.ray := P88.flat_half (open_ray s)

/-- The critical length of the ray `s`, as a measure on the distances. -/
def el (s : Side) (g : HField) : Measure ℝ := fv ((P291.unit • S04.boundaryCritical hWin s.ray g).map (rf s))

instance (s : Side) (g : HField) : IsFiniteMeasure (el s g) := by unfold el; infer_instance

theorem measurable_el (s : Side) : Measurable (el s) :=
  measurable_fv ((Measure.measurable_map _ (rf s).measurable).comp (P88.measurable_smul_measure (P88.measurable_boundaryCritical (flat_ray s)) _))

/-- The ray `s` has a critical length, which is finite, without atoms, and positive on every interval. -/
structure Ry (s : Side) (g : HField) : Prop where
  cg : CG s.ray g
  fin : S04.boundaryCritical hWin s.ray g univ < ⊤
  atom : ∀ x, S04.boundaryCritical hWin s.ray g {x} = 0
  full : ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ s.ray → 0 < S04.boundaryCritical hWin s.ray g O

variable {s : Side} {g : HField}

theorem unit_top : P291.unit ≠ ⊤ := ENNReal.ofReal_ne_top

theorem image_rf (s : Side) (B : Set ℝ) : (rf s) '' B = (rf s) ⁻¹' B :=
  congrFun (Set.image_eq_preimage_of_inverse (sgn s) (sgn s)) B

theorem el_apply (h : S04.boundaryCritical hWin s.ray g univ < ⊤) (B : Set ℝ) :
    el s g B = P291.unit * S04.boundaryCritical hWin s.ray g ((rf s) '' B) := by
  unfold el
  rw [fv_eq, (rf s).measurableEmbedding.map_apply, image_rf, Measure.smul_apply, smul_eq_mul]
  rw [(rf s).measurableEmbedding.map_apply, preimage_univ, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

theorem crit_off (s : Side) (g : HField) : S04.boundaryCritical hWin s.ray g s.rayᶜ = 0 := (P88.critical_fin (U := hWin) s.ray g).1

theorem el_off (s : Side) (g : HField) : el s g (Ioi 0)ᶜ = 0 := by
  by_cases h : S04.boundaryCritical hWin s.ray g univ < ⊤
  · rw [el_apply h, image_rf]
    have e : (rf s) ⁻¹' (Ioi (0 : ℝ))ᶜ = s.rayᶜ := rfl
    rw [e, crit_off, mul_zero]
  · unfold el fv
    rw [ite_eq_right]
    · rfl
    · rw [(rf s).measurableEmbedding.map_apply, preimage_univ, Measure.smul_apply, smul_eq_mul]
      intro h'
      refine h (lt_top_iff_ne_top.2 fun e => ?_)
      rw [e, ENNReal.mul_top P291.unit_ne] at h'
      exact lt_irrefl _ h'

theorem el_pos (s : Side) (g : HField) : ∀ᵐ x ∂el s g, 0 < x := mem_ae_iff.2 (el_off s g)

theorem Ry.atom' (H : Ry s g) (x : ℝ) : el s g {x} = 0 := by rw [el_apply H.fin, image_singleton, H.atom, mul_zero]

theorem Ry.noAtoms (H : Ry s g) : NullSingletonClass (el s g) := ⟨H.atom'⟩

theorem Ry.full' (H : Ry s g) {O : Set ℝ} (h1 : IsOpen O) (h2 : O.Nonempty) (h3 : O ⊆ Ioi 0) : 0 < el s g O := by
  rw [el_apply H.fin]
  refine ENNReal.mul_pos P291.unit_ne (H.full _ ((rf s).isOpenMap O h1) (h2.image _) ?_).ne'
  rintro _ ⟨x, hx, rfl⟩
  show 0 < s.sign * (s.sign * x)
  rw [sgn]; exact h3 hx

/-- The rule for charts which carry the ray into an edge `J`. -/
theorem el_chart {J : Set ℝ} (hJ : FlatEdge hWin J) {h : HField} (H : CG J h) {ψ : ℂ → ℂ} {q : ℝ → ℝ} (hψ : MoT.Anc.EdgeChart ψ hWin hWin s.ray J q)
    (hf : S04.boundaryCritical hWin J h (q '' s.ray) < ⊤) : CG s.ray (chg 2 hWin ψ h) ∧
    S04.boundaryCritical hWin s.ray (chg 2 hWin ψ h) univ < ⊤ ∧
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → el s (chg 2 hWin ψ h) B = P291.unit * S04.boundaryCritical hWin J h (q '' ((rf s) '' B)) := by
  obtain ⟨h1, h2⟩ := P291.cg_chart hJ H hψ
  have h3 : S04.boundaryCritical hWin s.ray (chg 2 hWin ψ h) univ < ⊤ := by
    have := measure_inter_conull (s := univ) (crit_off s (chg 2 hWin ψ h))
    rw [univ_inter] at this
    rw [← this, h2 _ subset_rfl (meas_ray s)]; exact hf
  refine ⟨h1, h3, fun B hB mB => ?_⟩
  rw [el_apply h3, h2 _ ?_ ((rf s).measurableEmbedding.measurableSet_image.2 mB)]
  rintro _ ⟨x, hx, rfl⟩
  show 0 < s.sign * (s.sign * x)
  rw [sgn]; exact hB hx

theorem dil_ray (s : Side) {a : ℝ} (ha : 0 < a) : EdgeChart (mulChart a) hWin hWin s.ray s.ray fun x => a * x := by
  obtain ⟨h1, -, h3⟩ := S08L.dil_edge ha
  refine ⟨h1, flat_ray s, fun x hx => ⟨?_, (h3 x (ray_ne s hx)).2⟩⟩
  show 0 < s.sign * (a * x)
  have : 0 < s.sign * x := hx
  nlinarith [mul_pos ha this]

theorem dil_image (s : Side) (a : ℝ) (B : Set ℝ) : (fun x => a * x) '' ((rf s) '' B) = (rf s) '' ((fun x => a * x) '' B) := by
  rw [image_image, image_image]
  refine image_congr fun x _ => ?_
  show a * (s.sign * x) = s.sign * (a * x); ring

/-- **The rule of dilations.** -/
theorem Ry.dil (H : Ry s g) {a : ℝ} (ha : 0 < a) : Ry s (dl a g) ∧ el s (dl a g) = (el s g).map fun x => a⁻¹ * x := by
  have hr : (fun x => a * x) '' s.ray ⊆ s.ray := by rintro _ ⟨x, hx, rfl⟩; exact ((dil_ray s ha).2.2 x hx).1
  obtain ⟨h1, h2⟩ := P291.cg_chart (flat_ray s) H.cg (dil_ray s ha)
  obtain ⟨-, h3, h4⟩ := el_chart (s := s) (flat_ray s) H.cg (dil_ray s ha) ((measure_mono (subset_univ _)).trans_lt H.fin)
  refine ⟨⟨h1, h3, fun x => ?_, fun O hO hn h0 => ?_⟩, ?_⟩
  · by_cases hx : x ∈ s.ray
    · rw [h2 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact H.atom _
    · exact measure_mono_null (singleton_subset_iff.2 hx) (crit_off s _)
  · rw [h2 _ h0 hO.measurableSet]
    exact H.full _ ((Homeomorph.mulLeft₀ a ha.ne').isOpenMap O hO) (hn.image _) ((image_mono h0).trans hr)
  · refine Measure.ext fun B mB => ?_
    have m1 : Measurable fun x : ℝ => a⁻¹ * x := measurable_const_mul _
    have key : ∀ μ : Measure ℝ, μ (Ioi 0)ᶜ = 0 → μ B = μ (B ∩ Ioi 0) := fun μ hμ => (measure_inter_conull hμ).symm
    have h5 : ((el s g).map fun x => a⁻¹ * x) (Ioi 0)ᶜ = 0 := by
      rw [Measure.map_apply m1 measurableSet_Ioi.compl]
      have e : (fun x => a⁻¹ * x) ⁻¹' (Ioi (0 : ℝ))ᶜ ⊆ (Ioi 0)ᶜ := fun x hx h => hx (mul_pos (inv_pos.2 ha) h)
      exact measure_mono_null e (el_off s g)
    rw [key _ (el_off s _), key _ h5, h4 _ inter_subset_right (mB.inter measurableSet_Ioi), dil_image s a,
      Measure.map_apply m1 (mB.inter measurableSet_Ioi), el_apply H.fin]
    have e : (fun x => a * x) '' (B ∩ Ioi 0) = (fun x => a⁻¹ * x) ⁻¹' (B ∩ Ioi 0) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; show a⁻¹ * (a * y) ∈ B ∩ Ioi 0; rwa [inv_mul_cancel_left₀ ha.ne']
      · intro hx; exact ⟨a⁻¹ * x, hx, mul_inv_cancel_left₀ ha.ne' x⟩
    rw [e]

/-! ## The readings -/

/-- Length up to the distance `y`. -/
def eu (s : Side) (y : ℝ) (g : HField) : ℝ≥0∞ := el s g (Iio y)

/-- Total length. -/
def et (s : Side) (g : HField) : ℝ≥0∞ := el s g univ

theorem measurable_et (s : Side) : Measurable (et s) := (Measure.measurable_coe MeasurableSet.univ).comp (measurable_el s)

theorem measurable_eu (s : Side) : Measurable fun q : HField × ℝ => eu s q.2 q.1 := by
  have m1 : MeasurableSet {q : (HField × ℝ) × ℝ | q.2 < q.1.2} := measurableSet_lt measurable_snd measurable_fst.snd
  have h := measurable_lint (T := HField × ℝ) (κ := fun q => el s q.1) ((measurable_el s).comp measurable_fst) (fun _ => inferInstance)
    (f := {q : (HField × ℝ) × ℝ | q.2 < q.1.2}.indicator 1) (measurable_one.indicator m1)
  refine (congrArg Measurable (funext fun q => ?_)).mp h
  have e : (fun x : ℝ => ({q : (HField × ℝ) × ℝ | q.2 < q.1.2}.indicator 1 (q, x) : ℝ≥0∞)) = (Iio q.2).indicator 1 := by
    funext x; simp only [indicator]; rfl
  rw [e, lintegral_indicator_one measurableSet_Iio]; rfl

/-- **The reading of a bead**: the points of the ray `s` sampled by length, weighted with the length before them; `Θ` sees the field in the chart
in which the point is at distance 1. -/
def bt (s : Side) (k : ℕ) (Θ : HField → ℝ≥0∞) (g : HField) : ℝ≥0∞ := ∫⁻ y, nexp (k * eu s y g) * Θ (dp y g) ∂el s g

variable {Θ : HField → ℝ≥0∞}

theorem measurable_btF (s : Side) (k : ℕ) (hΘ : Measurable Θ) :
    Measurable fun q : HField × ℝ => nexp (k * eu s q.2 q.1) * Θ (dp q.2 q.1) := by
  have h1 : Measurable fun q : HField × ℝ => (k : ℝ≥0∞) * eu s q.2 q.1 := (measurable_eu s).const_mul _
  have h2 : Measurable fun q : HField × ℝ => Θ (dp q.2 q.1) := hΘ.comp measurable_dp
  exact (measurable_nexp.comp h1).mul h2

theorem measurable_bt (s : Side) (k : ℕ) (hΘ : Measurable Θ) : Measurable (bt s k Θ) :=
  measurable_lint (κ := el s) (measurable_el s) (fun _ => inferInstance) (measurable_btF s k hΘ)

theorem Ry.eu_dil (H : Ry s g) {a : ℝ} (ha : 0 < a) (y : ℝ) : eu s y (dl a g) = eu s (a * y) g := by
  unfold eu
  rw [(H.dil ha).2, Measure.map_apply (measurable_const_mul _) measurableSet_Iio]
  congr 1; ext x
  show a⁻¹ * x < y ↔ x < a * y
  rw [inv_mul_lt_iff₀ ha]

theorem Ry.et_dil (H : Ry s g) {a : ℝ} (ha : 0 < a) : et s (dl a g) = et s g := by
  unfold et; rw [(H.dil ha).2, Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, preimage_univ]

theorem Ry.bt_dil (H : Ry s g) (k : ℕ) (hΘ : Measurable Θ) {a : ℝ} (ha : 0 < a) : bt s k Θ (dl a g) = bt s k Θ g := by
  have m : Measurable fun y => nexp (k * eu s y (dl a g)) * Θ (dp y (dl a g)) := 
    Measurable.comp (g := fun q : HField × ℝ => nexp (k * eu s q.2 q.1) * Θ (dp q.2 q.1)) (f := fun y => (dl a g, y))
      (measurable_btF s k hΘ) measurable_prodMk_left
  unfold bt
  rw [(H.dil ha).2, lintegral_map m (measurable_const_mul _)]
  refine lintegral_congr_ae ((el_pos s g).mono fun x hx => ?_)
  have hx' : 0 < a⁻¹ * x := mul_pos (inv_pos.2 ha) hx
  show nexp (k * eu s (a⁻¹ * x) (dl a g)) * Θ (dp (a⁻¹ * x) (dl a g)) = nexp (k * eu s x g) * Θ (dp x g)
  rw [H.eu_dil ha, dp_eq hx', dp_eq hx, dl_dl ha hx', mul_inv_cancel_left₀ ha.ne']

theorem Ry.cls_bt (H : Ry s g) (k : ℕ) (hΘ : Measurable Θ) : cls (bt s k Θ) (Bead.of 2 g) = bt s k Θ g := cls_of fun _ ha => H.bt_dil k hΘ ha
theorem Ry.cls_et (H : Ry s g) : cls (et s) (Bead.of 2 g) = et s g := cls_of fun _ ha => H.et_dil ha

/-! ## Fields with a length on both rays -/

theorem crit_ray {h : HField} (H : P291.Nice h) (s : Side) : S04.boundaryCritical hWin s.ray h = (P291.cr h).restrict s.ray :=
  P291.crit_local H.cg (open_ray s) (ray_ne s)

theorem cg_ray {h : HField} (H : CG {0}ᶜ h) (s : Side) : CG s.ray h := by
  have := (P291.cg_chart (P291.flat) H (ψ := mulChart ((1 : ℝ) : ℂ)) (V := hWin) (I := s.ray) (g := fun x => 1 * x)
    ⟨conf_mul_half one_pos, flat_ray s, fun x hx => (S08L.dil_edge one_pos).2.2 x (ray_ne s hx)⟩).1
  rwa [show chg 2 hWin (mulChart ((1 : ℝ) : ℂ)) h = h from dl_one h] at this

theorem ry_of_nice {h : HField} (H : P291.Nice h) (hf : S41.len 2 s h < ⊤) : Ry s h ∧ el s h = S41.bank 2 h s := by
  have hf' : S04.boundaryCritical hWin s.ray h univ < ⊤ := by
    rw [crit_ray H, Measure.restrict_apply_univ]
    unfold S41.len at hf
    rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul] at hf
    refine lt_top_iff_ne_top.2 fun e => ?_
    rw [e, ENNReal.mul_top P291.unit_ne] at hf
    exact lt_irrefl _ hf
  refine ⟨⟨cg_ray H.cg s, hf', fun x => ?_, fun O hO hn h0 => ?_⟩, ?_⟩
  · rw [crit_ray H]; exact le_zero_iff.1 ((Measure.restrict_apply_le _ _).trans (H.atom x).le)
  · rw [crit_ray H, Measure.restrict_apply hO.measurableSet, inter_eq_left.2 h0]
    exact H.full O hO hn (h0.trans (ray_ne s))
  · refine Measure.ext fun B mB => ?_
    rw [el_apply hf', P291.bank_eq, Measure.smul_apply, smul_eq_mul, crit_ray H, (rf s).measurableEmbedding.map_apply, image_rf]

end CriticalFK.P435
