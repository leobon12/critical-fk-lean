import CriticalFK.P88Pull
import MoT.S03J2B

/-! P88, part A: L4.5 on a common open neighbourhood. An open conformal chart is a
collar with an empty edge; its inverse is jointly measurable in the sample point. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

variable {U V : Window} {I J : Set ℝ}

theorem flat_empty (U : Window) : FlatEdge U ∅ := ⟨isOpen_empty, fun x hx => absurd hx (notMem_empty x)⟩

theorem edge_empty (U : Window) (μ : Measure (Fld U)) : LocGFFEdge U ∅ μ :=
  MoT.S03S2.locGFFEdge_of fun x hx => absurd hx (notMem_empty x)

theorem source_hasDeriv {f : ℂ → ℂ} (hf : Conf f V U) {w : ℂ} (hw : w ∈ f '' points V) :
    DifferentiableAt ℂ (sourceInverse V f) w :=
  (SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hf.diff hf.inj (fun _ hz => sourceInverse_left hf hz) hw).differentiableAt

/-- An open conformal chart as a collar without an edge. -/
def openCollar {f : ℂ → ℂ} (hf : Conf f V U) : Collar U V ∅ ∅ where
  map := f
  inv := sourceInverse V f
  edge := fun _ => 0
  extension := points V
  extension_open := V.isOpen
  extension_contains := by simp [onLine]
  analytic := hf.diff.analyticOnNhd V.isOpen
  injective := hf.inj
  inverse := fun _ hz => sourceInverse_left hf hz
  inverse_analytic := DifferentiableOn.analyticOnNhd
    (fun _ hw => (source_hasDeriv hf hw).differentiableWithinAt)
    (SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hf.diff hf.inj)
  edge_chart := ⟨hf, flat_empty V, fun x hx => absurd hx (notMem_empty x)⟩
  edge_values := fun x hx => absurd hx (notMem_empty x)
  edge_derivative := fun x hx => absurd hx (notMem_empty x)

/-- The bulk measure in a collar chart is the measure of the image. -/
theorem bulkPull_apply (c : Collar U V I J) (μ : Measure ℂ) {B : Set ℂ} (hB : MeasurableSet B)
    (hBV : B ⊆ points V) : bulkPull c μ B = μ (c.map '' B) := by
  have hc : Conf c.map V U := c.edge_chart.1
  have hsub : points V ⊆ c.extension := subset_union_left.trans c.extension_contains
  have hE : MeasurableSet (c.map '' points V) :=
    (SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hc.diff hc.inj).measurableSet
  have hm : AEMeasurable c.inv (μ.restrict (c.map '' points V)) :=
    (c.inverse_analytic.continuousOn.mono (image_mono hsub)).aemeasurable hE
  have hi : ∀ z ∈ points V, c.inv (c.map z) = z := fun z hz => c.inverse z (hsub hz)
  unfold bulkPull
  rw [Measure.restrict_apply hB, inter_eq_self_of_subset_left hBV, Measure.map_apply_of_aemeasurable hm hB,
    Measure.restrict_apply' hE]
  congr 1
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    rw [mem_preimage, hi x hx] at h1
    exact ⟨x, h1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, x, hBV hx, rfl⟩
    rw [mem_preimage, hi x (hBV hx)]
    exact hx

/-! ### Joint measurability of the inverse -/

variable {Ω : Type} [MeasurableSpace Ω]

theorem image_compact_iff {f : ℂ → ℂ} {K D : Set ℂ} (hK : IsCompact K) (hD : D ⊆ K) (hKD : K ⊆ closure D)
    (hf : ContinuousOn f K) (w : ℂ) : w ∈ f '' K ↔ ∀ n : ℕ, ∃ z ∈ D, dist w (f z) < 1 / ((n:ℝ) + 1) := by
  have h1 : f '' K = closure (f '' D) := by
    refine Subset.antisymm ?_ ((hK.image_of_continuousOn hf).isClosed.closure_subset_iff.2 (image_mono hD))
    rintro _ ⟨z, hz, rfl⟩
    exact ((hf z hz).mono hD).mem_closure_image (hKD hz)
  rw [h1, Metric.mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := h _ (Nat.one_div_pos_of_nat (n := n))
    exact ⟨z, hz, h2⟩
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨z, hz, h2⟩ := h n
    exact ⟨_, ⟨z, hz, rfl⟩, h2.trans hn⟩

theorem meas_image_compact {f : Ω → ℂ → ℂ} (hc : ∀ ω, Conf (f ω) V U) (hm : ∀ z, Measurable fun ω => f ω z)
    {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V) :
    MeasurableSet {p : Ω × ℂ | p.2 ∈ f p.1 '' K} := by
  obtain ⟨D, hD, hDc, hKD⟩ := TopologicalSpace.IsSeparable.of_separableSpace K |>.exists_countable_dense_subset
  have e : {p : Ω × ℂ | p.2 ∈ f p.1 '' K} =
      ⋂ n : ℕ, ⋃ z ∈ D, {p : Ω × ℂ | dist p.2 (f p.1 z) < 1 / ((n:ℝ) + 1)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    exact image_compact_iff hK hD hKD ((hc p.1).diff.continuousOn.mono hKV) p.2
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc fun z _ =>
    measurableSet_lt (measurable_snd.dist ((hm z).comp measurable_fst)) measurable_const

theorem meas_image_open {f : Ω → ℂ → ℂ} (hc : ∀ ω, Conf (f ω) V U) (hm : ∀ z, Measurable fun ω => f ω z)
    {W : Set ℂ} (hW : IsOpen W) (hWV : W ⊆ points V) :
    MeasurableSet {p : Ω × ℂ | p.2 ∈ f p.1 '' W} := by
  obtain ⟨K, hK', hKW'⟩ := MoT.S03J2.exists_cpt ⟨W, hW⟩
  have hK : ∀ n, IsCompact (K n) := fun n => (hK' n).1
  have hKW : ⋃ n, K n = W := hKW'
  have e : {p : Ω × ℂ | p.2 ∈ f p.1 '' W} = ⋃ n, {p : Ω × ℂ | p.2 ∈ f p.1 '' K n} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion]
    rw [← hKW, image_iUnion, mem_iUnion]
  rw [e]
  exact MeasurableSet.iUnion fun n => meas_image_compact hc hm (hK n)
    ((subset_iUnion K n).trans (hKW.le.trans hWV))

theorem measurable_sourceInverse {f : Ω → ℂ → ℂ} (hc : ∀ ω, Conf (f ω) V U)
    (hm : ∀ z, Measurable fun ω => f ω z) : Measurable fun p : Ω × ℂ => sourceInverse V (f p.1) p.2 := by
  refine measurable_of_isOpen fun W hW => ?_
  have h1 := meas_image_open hc hm (hW.inter V.isOpen) inter_subset_right
  have h2 := meas_image_open hc hm V.isOpen subset_rfl
  have e : (fun p : Ω × ℂ => sourceInverse V (f p.1) p.2) ⁻¹' W =
      {p : Ω × ℂ | p.2 ∈ f p.1 '' (W ∩ points V)} ∪ ({p : Ω × ℂ | p.2 ∈ f p.1 '' points V}ᶜ ∩ {_p | (0:ℂ) ∈ W}) := by
    ext p
    simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    by_cases hp : p.2 ∈ f p.1 '' points V
    · obtain ⟨z, hz, hzp⟩ := hp
      rw [← hzp, sourceInverse_left (hc p.1) hz]
      constructor
      · exact fun h => Or.inl ⟨z, ⟨h, hz⟩, rfl⟩
      · rintro (⟨y, ⟨hy, hyV⟩, e⟩ | ⟨h, -⟩)
        · rwa [← (hc p.1).inj hyV hz e]
        · exact absurd ⟨z, hz, rfl⟩ h
    · have h0 : sourceInverse V (f p.1) p.2 = 0 := by
        unfold sourceInverse
        exact dite_eq_right fun h => hp h
      rw [h0]
      constructor
      · exact fun h => Or.inr ⟨hp, h⟩
      · rintro (h | h)
        · exact absurd (image_mono inter_subset_right h) hp
        · exact h.2
  rw [e]
  exact h1.union (h2.compl.inter (MeasurableSet.const _))

/-- **L4.5, the common open neighbourhood**, below criticality and at criticality. -/
theorem L4_5_bulk_of (h : CriticalFK.S04.U4_3_critical_covariance) : CriticalFK.S04.L4_5_bulk := by
  intro Ω _ P hP U V H K f hH hK hf hc hLH hLK
  refine ⟨fun γ hγ hpull => ?_, fun A B hA hB hpull => ?_⟩
  · have hγ' : γ ∈ Ioo (0:ℝ) 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
    filter_upwards [ae_of_ae_map hH.aemeasurable (MoT.Sk03.A2a_of hγ' hLH), hpull] with ω hg hp E hE hEV
    rw [P11.pullAdd_of_relation (hc ω) ((hc ω).corr_cont γ) hp]
    exact congrArg (· / _) ((MoT.S03A4.area_chart hγ' hg.1 (hc ω)).2 E hEV hE)
  · have hm : ∀ z, Measurable fun ω => f ω z := fun z => by
      have := (hf 0).comp (measurable_prodMk_right (y := z) (α := Ω))
      simpa only [iteratedDeriv_zero, Function.comp_def] using this
    have hcol : MeasurableCollar fun ω => openCollar (hc ω) :=
      ⟨hf, measurable_sourceInverse hc hm, measurable_const⟩
    have h1 := (h Ω _ P hP U V ∅ ∅ H K (fun ω => openCollar (hc ω)) (flat_empty U) hH hK hcol
      (edge_empty _ _) (edge_empty _ _) hpull).2 A B hLH hLK hA hB
    filter_upwards [h1] with ω hω E hE hEV
    rw [hω, bulkPull_apply _ _ hE hEV]
    rfl

end CriticalFK.P88
