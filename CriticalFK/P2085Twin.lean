import CriticalFK.P2085Add
import CriticalFK.P1990Rim
import CriticalFK.P231Relative

/-! P2085, part 2: **the lengths on one rim**, read by two charts q, q' of a caller D and of the same caller before the similarity (`twin_rim`). The smooth change f of the real field is defined on the whole
plane and constant near ∞, so it is a continuous function on the sphere, and `length_add` applies in every window off the balls. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2085
open S11 S04 P223 P1990 P701 P1998
open P1897 (bk af mvC mvC_pulls mvC_fits mvC_embed)

variable {z a : ℂ} {q q' : QuantumChart} {D : Window}

/-- The length on the rim, as a measure on the sphere. -/
def lng (q : QuantumChart) : Measure Sph := (q.disk.2.2 : Measure ℂ).map q.embed

theorem aff_same (ha : a ≠ 0) : affineSphere z a = ⇑(P1917.aff z a ha) := aff_eq ha

theorem weyl_sphere {U : Window} {c : ℝ} {f : ℂ → ℝ} (hf : I01.IsWeylChange U c f) : ∃ G : Sph → ℝ, Continuous G ∧ ∀ w : ℂ, G (pt w) = f w := by
  obtain ⟨h1, ⟨C, hC⟩, -⟩ := hf
  refine ⟨fun x => x.elim C f, (OnePoint.continuous_iff _).2 ⟨?_, h1.continuous⟩, fun w => rfl⟩
  refine tendsto_const_nhds.congr' ?_
  have h2 : (tsupport fun z => f z - C)ᶜ ∈ coclosedCompact ℂ := hasBasis_coclosedCompact.mem_of_mem ⟨isClosed_tsupport _, hC⟩
  filter_upwards [h2] with w hw
  exact (sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun z => f z - C) hw)).symm

/-! ### One good chart -/

theorem lng_atom (h : Fits q D) (g : GoodDisk q.disk) (p : Sph) : lng q {p} = 0 := by
  obtain ⟨s, hs, c1, c2, c3, c4⟩ := g.circle
  rw [lng, Measure.map_apply q.continuous_embed.measurable (measurableSet_singleton _)]
  have h1 : (q.embed ⁻¹' {p} ∩ boundaryCircle).Subsingleton := fun x hx y hy => by
    have k : ∀ {w}, w ∈ boundaryCircle → w ∈ cB := fun {w} hw => mem_cB.2 (le_of_eq (by simpa [boundaryCircle] using hw))
    exact h.2 (k hx.2) (k hy.2) (hx.1.trans hy.1.symm)
  have h2 : (q.disk.2.2 : Measure ℂ) (q.embed ⁻¹' {p} ∩ boundaryCircle) = 0 := by
    rcases h1.eq_empty_or_singleton with e | ⟨w, e⟩
    · rw [e, measure_empty]
    · rw [e]; exact c3 w
  refine measure_mono_null (fun w hw => ?_) (measure_union_null h2 c1)
  by_cases hb : w ∈ boundaryCircle
  exacts [Or.inl ⟨hw, hb⟩, Or.inr hb]

theorem lng_ne (g : GoodDisk q.disk) : lng q ≠ 0 := by
  obtain ⟨s, hs, c1, c2, c3, c4⟩ := g.circle
  refine Measure.measure_univ_ne_zero.1 ?_
  rw [lng, Measure.map_apply q.continuous_embed.measurable .univ, preimage_univ, c2]
  exact (ENNReal.ofReal_pos.2 hs).ne'

/-- The length lives on the image of the circle. -/
theorem lng_circle (g : GoodDisk q.disk) {G : Set Sph} (hG : MeasurableSet G) (h : lng q G ≠ 0) : ∃ w, ‖w‖ = 1 ∧ q.embed w ∈ G := by
  obtain ⟨s, hs, c1, c2, c3, c4⟩ := g.circle
  by_contra hn
  push Not at hn
  rw [lng, Measure.map_apply q.continuous_embed.measurable hG] at h
  have hs : q.embed ⁻¹' G ⊆ boundaryCircleᶜ := fun w hw hb => hn w hb hw
  exact h (measure_mono_null hs c1)

theorem lng_open (g : GoodDisk q.disk) {G : Set Sph} (hG : IsOpen G) {w : ℂ} (hw : ‖w‖ = 1) (h : q.embed w ∈ G) : lng q G ≠ 0 := by
  obtain ⟨s, hs, c1, c2, c3, c4⟩ := g.circle
  rw [lng, Measure.map_apply q.continuous_embed.measurable hG.measurableSet]
  exact (c4 _ (hG.preimage q.continuous_embed) ⟨w, h, by simpa [boundaryCircle] using hw⟩).ne'

/-- The rim lies in the closure of the caller. -/
theorem lng_closure (h : Fits q D) (g : GoodDisk q.disk) {K : Set Sph} (hK : IsClosed K) (hD : onSphere D ⊆ K) {A : Set Sph} (hA : MeasurableSet A) (hKA : K ⊆ A) : lng q Aᶜ = 0 := by
  by_contra h0
  obtain ⟨w, hw, h1⟩ := lng_circle g hA.compl h0
  refine h1 (hKA (closure_minimal hD hK ?_))
  rw [← P231.closed_image h]
  exact mem_image_of_mem _ (mem_cB.2 hw.le)

/-- Two charts of one caller: the circles have the same image. -/
theorem circle_same (h : Fits q D) (h' : Fits q' D) {w : ℂ} (hw : ‖w‖ = 1) : ∃ v, ‖v‖ = 1 ∧ q'.embed v = q.embed w := by
  have hb : w ∈ cB := mem_cB.2 hw.le
  have k := P231.trans_spec h h' hb
  refine ⟨transit q q' w, le_antisymm (mem_cB.1 k.1) (not_lt.1 fun hl => ?_), k.2⟩
  have k2 := P231.trans_maps h' h (mem_D.2 hl)
  rw [P231.trans_back h h' hb] at k2
  exact absurd (mem_D.1 k2) (by rw [hw]; exact lt_irrefl _)

/-! ### Two charts and a similarity -/

theorem lng_moved (ha : a ≠ 0) (q : QuantumChart) : (lng (mvC z ha q.disk q)).map (affineSphere z a) = lng q := by
  unfold lng
  rw [Measure.map_map (aff_measurable ha) (mvC z ha q.disk q).continuous_embed.measurable]
  congr 1
  funext w
  show affineSphere z a ((mvC z ha q.disk q).embed w) = _
  rw [mvC_embed, aff_same ha]; exact (P1917.aff z a ha).apply_symm_apply _

/-- **The lengths on the rims of mates.** -/
theorem twin_rim {t : ℝ} (ht : 0 < t) (ha : a ≠ 0) {U : Window} {S : Finset ℂ} {ρ : ℝ} (hS : ∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ))
    (h : Fits q D) (h' : Fits q' (bk z a D)) {F : Fields} {L' : PlaneField} {f : ℂ → ℝ}
    (p : q.Pulls 2 F.1 (S05.unitField 2 q.disk)) (p' : q'.Pulls 2 L' (S05.unitField 2 q'.disk)) (hf : I01.IsWeylChange U (-Real.log t) f)
    (hL : ∀ W : Window, (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (W : Set ℂ)) → restrictField W L' = restrictField W ((I01.zoomFields z a 0 F).1 + regular ⊤ f))
    (g : GoodDisk q.disk) (g' : GoodDisk q'.disk) : TwinRim t z a U S ρ (lng q) (lng q') := by
  obtain ⟨G, hG, hGf⟩ := weyl_sphere hf
  let q₀ := mvC z ha q.disk q
  have h₀ : Fits q₀ (bk z a D) := mvC_fits z ha q.disk h
  have hQ : MoT.Q 2 = 2 := by unfold MoT.Q QuantumZipper.Qc; norm_num
  have p₀ : q₀.Pulls 2 (I01.zoomFields z a 0 F).1 (S05.unitField 2 q₀.disk) := by
    have k := mvC_pulls z ha q.disk h 2 0 (by rw [hQ]; exact p)
    rw [hQ, P1897.shift_nil (S05.unitField 2 q.disk)] at k
    exact k
  have eG : (fun w : ℂ => G (pt w)) = f := funext hGf
  let m₀ := lng q₀
  let δ : Sph → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (G x))
  have mδ : Measurable δ := (Real.continuous_exp.comp hG).measurable.ennreal_ofReal
  have key : ∀ W : Window, (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (W : Set ℂ)) → (lng q').restrict (onSphere W) = (m₀.withDensity δ).restrict (onSphere W) := fun W hW =>
    length_add hG h₀ h' p₀ p' (by rw [eG]; exact hL W hW) g g'
  have mA := aff_measurable (z := z) ha
  have hm : m₀.map (affineSphere z a) = lng q := lng_moved ha q
  have cut : ∀ (W : Window) (N : Set Sph), affineSphere z a ⁻¹' (N ∩ onSphere (seen z a W)) = affineSphere z a ⁻¹' N ∩ onSphere W := fun W N => by
    ext x; exact and_congr Iff.rfl (aff_mem ha W x)
  refine ⟨lng_ne g, lng_ne g', lng_atom h g, fun O hO h0 => ?_, fun W hW => ?_, ?_⟩
  · obtain ⟨w, hw, h1⟩ := lng_circle g hO.measurableSet h0
    obtain ⟨v, hv, e⟩ := circle_same h₀ h' hw
    have hc : Continuous (affineSphere z a) := by rw [aff_same ha]; exact (P1917.aff z a ha).continuous
    refine lng_open g' (hO.preimage hc) hv ?_
    show affineSphere z a (q'.embed v) ∈ O
    rw [e, show q₀.embed w = _ from mvC_embed z ha q.disk q w, aff_same ha, Homeomorph.apply_symm_apply]
    exact h1
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply mA hN] at h0
    have h1 : (m₀.withDensity δ) (affineSphere z a ⁻¹' N ∩ onSphere W) = 0 := by
      rw [← Measure.restrict_apply (mA hN), ← key W hW]
      exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self h0
    have h2 := withDensity_absolutelyContinuous' (μ := m₀) mδ.aemeasurable (Eventually.of_forall fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos (G x))).ne') h1
    rw [Measure.restrict_apply hN, ← hm, Measure.map_apply mA (hN.inter (meas_onSphere _)), cut]
    exact h2
  · ext N hN
    have mN : MeasurableSet (affineSphere z a ⁻¹' N ∩ onSphere U) := (mA hN).inter (meas_onSphere U)
    rw [Measure.restrict_apply hN, Measure.map_apply mA (hN.inter (meas_onSphere _)), cut, ← Measure.restrict_apply (mA hN), key U hS, Measure.restrict_apply (mA hN),
      withDensity_apply _ mN, Measure.smul_apply, Measure.restrict_apply hN, ← hm, Measure.map_apply mA (hN.inter (meas_onSphere _)), cut, smul_eq_mul, ← setLIntegral_const]
    refine setLIntegral_congr_fun mN fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := hx.2
    show ENNReal.ofReal (Real.exp (G (pt w))) = _
    rw [hGf, hf.2.2 w hw, Real.exp_neg, Real.exp_log ht, ENNReal.ofReal_inv_of_pos ht]

end CriticalFK.P2085
