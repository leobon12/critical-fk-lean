import CriticalFK.P1413Null
import CriticalFK.P1433Sample
import CriticalFK.P355
import CriticalFK.P54CylinderGood

/-! P705: two dilated sets never have the same critical area, when the first one contains a disk which the second one
does not meet. A bump of the field in the disk makes the first area strictly larger and does not change the second one:
at most one amplitude gives a tie. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open S01 MoT.S03S2

/-- The set of all w with w / z in A. -/
def dil (z : ℂ) (A : Set ℂ) : Set ℂ := {w | z⁻¹ * w ∈ A}

/-- A larger density on a part of A of positive measure, none on B: a tie cannot survive. -/
theorem no_tie {μ : Measure ℂ} [IsFiniteMeasure μ] {g : ℂ → ℝ≥0∞} {A B D : Set ℂ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D) {q : ℝ≥0∞} (hq : 1 < q)
    (h1 : ∀ z, 1 ≤ g z) (hgD : ∀ z ∈ D, g z = q) (hgB : ∀ z ∈ B, g z = 1) (hDA : D ⊆ A) (hp : μ D ≠ 0)
    (e1 : μ A = μ B) (e2 : μ.withDensity g A = μ.withDensity g B) : False := by
  have hb : μ.withDensity g B = μ B := by
    rw [withDensity_apply _ hB, setLIntegral_congr_fun hB hgB, setLIntegral_one]
  have hlt : μ A < μ.withDensity g A := by
    have s1 : μ A = μ (A \ D) + μ D := (measure_sdiff_add_inter A hD).symm.trans (by rw [inter_eq_right.2 hDA])
    have s2 : μ.withDensity g A = μ.withDensity g (A \ D) + μ.withDensity g D :=
      (measure_sdiff_add_inter A hD).symm.trans (by rw [inter_eq_right.2 hDA])
    have g1 : μ (A \ D) ≤ μ.withDensity g (A \ D) := by
      rw [withDensity_apply _ (hA.diff hD), ← setLIntegral_one]
      exact lintegral_mono fun z => h1 z
    have g2 : μ D < μ.withDensity g D := by
      rw [withDensity_apply _ hD, setLIntegral_congr_fun hD hgD, setLIntegral_const]
      conv_lhs => rw [← one_mul (μ D)]
      exact ENNReal.mul_lt_mul_left hp (measure_ne_top μ D) hq
    rw [s1, s2]
    exact ENNReal.add_lt_add_of_le_of_lt (measure_ne_top μ _) g1 g2
  rw [e2, hb, ← e1] at hlt
  exact lt_irrefl _ hlt

/-- The critical area of a cylinder field. -/
def cylArea (h : CylinderField) : Measure ℂ := criticalChaos (chargedCylinder 2 h)
/-- The same, divided by its total. -/
def unitArea (h : CylinderField) : Measure ℂ := (cylArea h univ)⁻¹ • cylArea h

theorem measurable_cylArea : Measurable cylArea :=
  (P47.measurable_criticalChaos deletedPlane).comp (P47.measurable_chargedCylinder 2)

theorem unitArea_le (h : CylinderField) : unitArea h univ ≤ 1 := by
  rw [unitArea, Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_le_one _

theorem measurable_unitArea : Measurable unitArea :=
  Measure.measurable_of_measurable_coe _ fun A hA => by
    simp only [unitArea, Measure.smul_apply, smul_eq_mul]
    exact (((Measure.measurable_coe MeasurableSet.univ).comp measurable_cylArea).inv).mul
      ((Measure.measurable_coe hA).comp measurable_cylArea)

def areaKernel : Kernel CylinderField ℂ := ⟨unitArea, measurable_unitArea⟩
instance : IsFiniteKernel areaKernel := ⟨1, ENNReal.one_lt_top, unitArea_le⟩

/-- The points z at which the two dilated sets have the same area. -/
def tieSet (A B : Set ℂ) (h : CylinderField) : Set ℂ := {z | z ≠ 0 ∧ unitArea h (dil z A) = unitArea h (dil z B)}

theorem measurable_dil_of {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel Ω ℂ) [IsFiniteKernel κ] {A : Set ℂ}
    (hA : MeasurableSet A) : Measurable fun p : Ω × ℂ => κ p.1 (dil p.2 A) := by
  have hs : MeasurableSet {q : (Ω × ℂ) × ℂ | q.1.2⁻¹ * q.2 ∈ A} :=
    (measurable_fst.snd.inv.mul measurable_snd) hA
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) hs

theorem measurable_dil {A : Set ℂ} (hA : MeasurableSet A) :
    Measurable fun p : CylinderField × ℂ => unitArea p.1 (dil p.2 A) := measurable_dil_of areaKernel hA

theorem measurableSet_tie {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {p : CylinderField × ℂ | p.2 ∈ tieSet A B p.1} :=
  ((measurable_snd (measurableSet_singleton 0)).compl).inter (measurableSet_eq_fun (measurable_dil hA) (measurable_dil hB))

/-- The field has regular areas, its critical area charges all open sets, and its total is finite. -/
def Fine (h : CylinderField) : Prop :=
  (∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) (chargedCylinder 2 h)) ∧
    (∀ U ∈ TopologicalSpace.countableBasis ℂ, U.Nonempty → cylArea h U ≠ 0) ∧ cylArea h univ ≠ ⊤

/-- Almost every field is `Fine`, tested on Borel sets (`Fine` itself is not known to be Borel). -/
def MostlyFine (Q : Measure CylinderField) : Prop :=
  ∀ S : Set CylinderField, MeasurableSet S → (∀ h, Fine h → h ∈ S) → ∀ᵐ h ∂Q, h ∈ S

theorem Fine.pos {h : CylinderField} (H : Fine h) {V : Set ℂ} (hV : IsOpen V) (hn : V.Nonempty) : cylArea h V ≠ 0 := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨U, hU, hxU, hUV⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hx hV
  exact fun h0 => H.2.1 U hU ⟨x, hxU⟩ (measure_mono_null hUV h0)

theorem Fine.total {h : CylinderField} (H : Fine h) : cylArea h univ ≠ 0 := H.pos isOpen_univ univ_nonempty

theorem Fine.limit {h : CylinderField} (H : Fine h) :
    ChaosSequenceLimit chaosSubsequence (chargedCylinder 2 h) (cylArea h) :=
  P53.criticalChaos_limit_of_ne_zero fun h0 => H.total (by rw [cylArea, h0]; rfl)

theorem charged_add (f : ℂ → ℝ) (h : CylinderField) :
    chargedCylinder 2 (S16.addCylinder f h) = chargedCylinder 2 h + regular deletedPlane f := by
  unfold chargedCylinder S16.addCylinder; abel

theorem cylArea_add {h : CylinderField} (H : Fine h) {f : ℂ → ℝ} (hf : Continuous f) :
    cylArea (S16.addCylinder f h) = (cylArea h).withDensity fun z => ENNReal.ofReal (Real.exp (2 * f z)) := by
  rw [cylArea, charged_add]; exact P53.criticalChaos_eq (P47.sequenceLimit_add H.limit H.1 hf.continuousOn)

theorem fine_add {h : CylinderField} (H : Fine h) {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ z, f z ≤ C) : Fine (S16.addCylinder f h) := by
  have hm : Measurable fun z => ENNReal.ofReal (Real.exp (2 * f z)) := by have := hf.measurable; fun_prop
  refine ⟨fun n => ?_, fun U hU hn => ?_, ?_⟩
  · rw [charged_add]
    exact (MoT.S03A2M.area_add (P53.nearParameter_mem _) (H.1 n) hf.continuousOn).1
  · rw [cylArea_add H hf]
    exact fun h0 => H.2.1 U hU hn (withDensity_absolutelyContinuous' hm.aemeasurable
      (ae_of_all _ fun z => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') h0)
  · rw [cylArea_add H hf, withDensity_apply _ MeasurableSet.univ]
    refine ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (by linarith [hC z] : 2 * f z ≤ 2 * C))).trans_lt ?_).ne
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 H.2.2)

theorem tie_iff {h : CylinderField} (H : Fine h) {A B : Set ℂ} :
    unitArea h A = unitArea h B ↔ cylArea h A = cylArea h B := by
  simp only [unitArea, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 H.2.2) (ENNReal.inv_ne_top.2 H.total)

theorem unitArea_ac {h : CylinderField} (H : Fine h) {f : ℂ → ℝ} (hf : Continuous f) :
    unitArea (S16.addCylinder f h) ≪ unitArea h := by
  refine Measure.AbsolutelyContinuous.smul_left ?_ _
  rw [cylArea_add H hf]
  refine (withDensity_absolutelyContinuous _ _).trans fun s hs => ?_
  rw [unitArea, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hs
  exact hs.resolve_left (ENNReal.inv_ne_zero.2 H.2.2)

theorem hill_shift (c : ℂ) {r : ℝ} (hr : 0 < r) (a b : ℝ) (h : CylinderField) :
    S16.addCylinder (P1413.hill c hr (b - a)) (S16.addCylinder (P1413.hill c hr a) h) =
      S16.addCylinder (P1413.hill c hr b) h := P1413.hill_add deletedPlane c hr a b h

theorem hill_nonneg (c : ℂ) {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : 0 ≤ P1413.hill c hr a z :=
  mul_nonneg ha (ContDiffBump.nonneg _)

theorem hill_le (c : ℂ) {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : P1413.hill c hr a z ≤ a :=
  mul_le_of_le_one_right ha (ContDiffBump.le_one _)

/-- Two amplitudes cannot both give a tie at the same point. -/
theorem tie_exclusive {h : CylinderField} (H : Fine h) {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hcA : Metric.closedBall c (3 * r) ⊆ A) (hcB : Disjoint (Metric.closedBall c (3 * r)) B)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h1 : unitArea (S16.addCylinder (P1413.hill c hr a) h) A = unitArea (S16.addCylinder (P1413.hill c hr a) h) B)
    (h2 : unitArea (S16.addCylinder (P1413.hill c hr b) h) A = unitArea (S16.addCylinder (P1413.hill c hr b) h) B) :
    False := by
  have cf : ∀ t, Continuous (P1413.hill c hr t) := fun t => (P1413.hill_smooth c hr t).continuous
  have Ha := fine_add H (cf a) (hill_le c hr ha)
  have Hb := fine_add H (cf b) (hill_le c hr (ha.trans hab.le))
  rw [tie_iff Ha] at h1
  rw [tie_iff Hb, ← hill_shift c hr a b, cylArea_add Ha (cf _)] at h2
  have : IsFiniteMeasure (cylArea (S16.addCylinder (P1413.hill c hr a) h)) := ⟨lt_top_iff_ne_top.2 Ha.2.2⟩
  have hs : Metric.ball c r ⊆ Metric.closedBall c (3 * r) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have h0 : 0 < b - a := sub_pos.2 hab
  refine no_tie (D := Metric.ball c r) (q := ENNReal.ofReal (Real.exp (2 * (b - a))))
    hA hB measurableSet_ball ?_ (fun z => ?_) (fun z hz => ?_)
    (fun z hz => ?_) (hs.trans hcA) ?_ h1 h2
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (Real.one_lt_exp_iff.2 (by linarith))
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg zero_le_two (hill_nonneg c hr h0.le z)))
  · have hz' : z ∈ Metric.closedBall c (2 * r) :=
      Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz)
    simp only [P1413.hill_in c hr _ hz']
  · have hz' : z ∉ Metric.closedBall c (3 * r) := fun h => hcB.le_bot ⟨h, hz⟩
    simp only [P1413.hill_out c hr _ hz', mul_zero, Real.exp_zero, ENNReal.ofReal_one]
  · exact Ha.pos Metric.isOpen_ball ⟨c, Metric.mem_ball_self hr⟩

theorem ac_undo {Q : Measure CylinderField} {f : ℂ → ℝ} (hf : MemLp f 2 volume)
    (h : Q.map (S16.addCylinder fun z => -f z) ≪ Q) : Q ≪ Q.map (S16.addCylinder f) := by
  have e := h.map (P355.measurable_shift f)
  rw [Measure.map_map (P355.measurable_shift f) (P355.measurable_shift _)] at e
  have hid : S16.addCylinder f ∘ S16.addCylinder (fun z => -f z) = id := funext fun k => P355.add_neg_shift hf k
  rwa [hid, Measure.map_id] at e

/-- Near one point z₀ the tie has probability zero. -/
theorem tie_local {height position : Measure ℝ} [IsProbabilityMeasure height] [IsProbabilityMeasure position]
    (hh : S14.SameFieldClass height volume) (hp : S14.SameFieldClass position volume)
    (HF : MostlyFine (S16.maximumSampler height position)) {A B Z : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hZ : MeasurableSet Z) {c : ℂ} {r : ℝ} (hr : 0 < r) (hcA : ∀ z ∈ Z, Metric.closedBall c (3 * r) ⊆ dil z A)
    (hcB : ∀ z ∈ Z, Disjoint (Metric.closedBall c (3 * r)) (dil z B)) (hc4 : Metric.closedBall c (4 * r) ⊆ points deletedPlane) :
    ∀ᵐ h ∂S16.maximumSampler height position, unitArea h (Z ∩ tieSet A B h) = 0 := by
  set Q := S16.maximumSampler height position
  have mT := measurableSet_tie hA hB
  have md : ∀ (z : ℂ) {S : Set ℂ}, MeasurableSet S → MeasurableSet (dil z S) := fun z S hS =>
    (measurable_const.mul measurable_id : Measurable fun w : ℂ => z⁻¹ * w) hS
  let T : ℝ → CylinderField → CylinderField := fun a => S16.addCylinder (P1413.hill c hr a)
  have mS : ∀ a, Measurable (T a) := fun a => P355.measurable_shift _
  let N : ℝ≥0 → Set (CylinderField × ℂ) := fun a => {p | p.2 ∈ Z ∧ p.2 ∈ tieSet A B (T a p.1)}
  have mN : ∀ a, MeasurableSet (N a) := fun a =>
    (measurable_snd hZ).inter ((((mS a).comp measurable_fst).prodMk measurable_snd) mT)
  have hlt : ∀ a b, a < b → AEDisjoint (Q ⊗ₘ areaKernel) (N a) (N b) := by
    intro a b hab
    rw [AEDisjoint, Measure.compProd_apply ((mN a).inter (mN b)), lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left ((mN a).inter (mN b)))]
    refine HF _ ((Kernel.measurable_kernel_prodMk_left ((mN a).inter (mN b))) (measurableSet_singleton 0)) fun h H => ?_
    change unitArea h _ = 0
    convert measure_empty (μ := unitArea h)
    refine eq_empty_of_forall_notMem fun z hz => ?_
    exact tie_exclusive H (md z hA) (md z hB) hr (hcA z hz.1.1) (hcB z hz.1.1) a.2 (by exact_mod_cast hab)
      hz.1.2.2 hz.2.2.2
  have hdis : Pairwise (Function.onFun (AEDisjoint (Q ⊗ₘ areaKernel)) N) := fun a b hab => by
    rcases hab.lt_or_gt with h | h
    · exact hlt a b h
    · exact (hlt b a h).symm
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := Q ⊗ₘ areaKernel)
    (fun a => (mN a).nullMeasurableSet) hdis
  obtain ⟨a, ha⟩ : ∃ a, (Q ⊗ₘ areaKernel) (N a) = 0 := by
    by_contra h
    push Not at h
    have hu : (univ : Set ℝ≥0).Countable := by
      convert hcount
      exact (eq_univ_of_forall fun a => pos_iff_ne_zero.2 (h a)).symm
    have h3 := hu.image ((↑) : ℝ≥0 → ℝ)
    refine Cardinal.not_countable_real (((h3.union (h3.image Neg.neg)).mono fun x _ => ?_))
    rcases le_total 0 x with hx | hx
    · exact Or.inl ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    · exact Or.inr ⟨-x, ⟨⟨-x, neg_nonneg.2 hx⟩, mem_univ _, rfl⟩, neg_neg x⟩
  rw [Measure.compProd_apply (mN a), lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (mN a))] at ha
  have mF : MeasurableSet {k : CylinderField | unitArea k (Z ∩ tieSet A B k) = 0} :=
    (Kernel.measurable_kernel_prodMk_left (κ := areaKernel) ((measurable_snd hZ).inter mT)) (measurableSet_singleton 0)
  have h2 : ∀ᵐ k ∂Q.map (T a), unitArea k (Z ∩ tieSet A B k) = 0 := by
    refine (ae_map_iff (mS a).aemeasurable mF).2 ?_
    have m1 : MeasurableSet {h : CylinderField | areaKernel h (Prod.mk h ⁻¹' N a) = 0} :=
      (Kernel.measurable_kernel_prodMk_left (mN a)) (measurableSet_singleton 0)
    filter_upwards [ha, HF ({h | areaKernel h (Prod.mk h ⁻¹' N a) = 0}ᶜ ∪ T a ⁻¹' _) (m1.compl.union ((mS a) mF))
      fun h H => or_iff_not_imp_left.2 fun h1 =>
        unitArea_ac H (P1413.hill_smooth c hr a).continuous (not_not.1 h1)] with h h1 h3
    exact h3.resolve_left fun h4 => h4 h1
  have hd := P1413.dirichlet_of_smooth (P1413.hill_support (V := MoT.Anc.ballW c (4 * r)) hr (a : ℝ)
    (Metric.closedBall_subset_ball (by linarith)))
  have hcl : closure (points (MoT.Anc.ballW c (4 * r))) = Metric.closedBall c (4 * r) := closure_ball c (by positivity)
  have hs := P355.max_shift hh hp (by rw [hcl]; exact isCompact_closedBall _ _) (by rw [hcl]; exact hc4)
    (P355.dirichlet_neg hd)
  exact (ac_undo hd.2.1 hs).ae_le h2

/-- **No ties**: the areas of z A and z B are different for almost every point z of the area, for almost every field,
as soon as some open set lies in A and off B. -/
theorem tie_all {height position : Measure ℝ} [IsProbabilityMeasure height] [IsProbabilityMeasure position]
    (hh : S14.SameFieldClass height volume) (hp : S14.SameFieldClass position volume)
    (HF : MostlyFine (S16.maximumSampler height position)) {A B O : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hO : IsOpen O) (hne : O.Nonempty) (hOA : O ⊆ A) (hOB : Disjoint O B) :
    ∀ᵐ h ∂S16.maximumSampler height position, unitArea h (tieSet A B h) = 0 := by
  obtain ⟨c, hcO, hc⟩ : ∃ c ∈ O, c ≠ 0 := by
    obtain ⟨c, h1, h2⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty O hO hne
    exact ⟨c, h1, h2⟩
  have near : ∀ z₀ : ℂ, z₀ ≠ 0 → ∃ δ > 0, ∃ r > 0, Metric.closedBall (z₀ * c) (4 * r) ⊆ points deletedPlane ∧
      ∀ z ∈ Metric.ball z₀ δ, Metric.closedBall (z₀ * c) (3 * r) ⊆ dil z O := by
    intro z₀ hz
    have h0 : ContinuousAt (fun p : ℂ × ℂ => p.1⁻¹ * p.2) (z₀, z₀ * c) :=
      (continuousAt_fst.inv₀ hz).mul continuousAt_snd
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z₀, z₀ * c), p.1⁻¹ * p.2 ∈ O ∧ p.2 ≠ 0 := by
      refine (h0.eventually (hO.mem_nhds ?_)).and (continuousAt_snd.eventually_ne (mul_ne_zero hz hc))
      change z₀⁻¹ * (z₀ * c) ∈ O
      rwa [inv_mul_cancel_left₀ hz]
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨ε, hε, ε / 8, by positivity, fun w hw => ?_, fun z hz w hw => ?_⟩
    · refine (P50.mem_deleted w).2 (h2 (z₀, w) ?_).2
      rw [← ball_prod_same]
      exact ⟨Metric.mem_ball_self hε, Metric.closedBall_subset_ball (by linarith) hw⟩
    · refine (h2 (z, w) ?_).1
      rw [← ball_prod_same]
      exact ⟨hz, Metric.closedBall_subset_ball (by linarith) hw⟩
  choose! δ hδ r hr h1 h2 using near
  obtain ⟨t, ht, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := ({0} : Set ℂ)ᶜ)
    (f := fun z => Metric.ball z (δ z)) fun z hz => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (hδ z hz))
  have hall : ∀ᵐ h ∂S16.maximumSampler height position, ∀ z ∈ t, unitArea h (Metric.ball z (δ z) ∩ tieSet A B h) = 0 :=
    (ae_ball_iff htc).2 fun z hz => tie_local hh hp HF hA hB measurableSet_ball (hr z (ht hz))
      (fun w hw => (h2 z (ht hz) w hw).trans fun _ h => hOA h)
      (fun w hw => (hOB.preimage fun u : ℂ => w⁻¹ * u).mono_left (h2 z (ht hz) w hw)) (h1 z (ht hz))
  filter_upwards [hall] with h h3
  refine measure_mono_null (fun z hz => ?_) ((measure_biUnion_null_iff htc).2 h3)
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcov hz.1)
  exact mem_iUnion₂.2 ⟨i, hi, hzi, hz⟩

end CriticalFK.P705
