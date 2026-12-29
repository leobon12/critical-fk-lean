import CriticalFK.P541Rect
import CriticalFK.P703Conf
import CriticalFK.P517Matrix
import Mathlib.Order.Filter.CountableSeparatingOn

/-! P517: the trivial rotating germ makes the directional readings symmetric under a quarter turn, at almost every
point of the plane for almost every sample. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P517

theorem germ_le {Ω : Type} [m : MeasurableSpace Ω] {R : Ω → ℕ → ℕ → Fin 4 → ℝ≥0∞} (hR : Measurable R) :
    S16.rectangleGerm R ≤ m := by
  refine iInf_le_of_le 0 (Measurable.comap_le ?_)
  refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun N => measurable_pi_iff.2 fun i => ?_
  by_cases h : (N + 2) * (0 + 1) ≤ k + 1
  · simp only [ite_eq_left h]
    exact (measurable_pi_apply i).comp ((measurable_pi_apply N).comp ((measurable_pi_apply k).comp hR))
  · simp only [ite_eq_right h]
    exact measurable_const

theorem tensor_measurable {Ω : Type} [MeasurableSpace Ω] {R : Ω → ℕ → ℕ → Fin 4 → ℝ≥0∞} (hR : Measurable R) :
    Measurable fun ω => S16.tensorReader (R ω) :=
  (P30.reader_measurable Ω R).mono (germ_le hR) le_rfl

theorem tensor_const {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℕ → ℕ → Fin 4 → ℝ≥0∞} (h : S16.TrivialRotatingGerm P R) (a b : Fin 2) :
    ∃ c : ℝ, ∀ᵐ ω ∂P, S16.tensorReader (R ω) a b = c := by
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have hE : @MeasurableSet Ω (S16.rectangleGerm R) {ω | S16.tensorReader (R ω) a b ∈ U} := by
    have h1 : MeasurableSet {A : Matrix (Fin 2) (Fin 2) ℝ | A a b ∈ U} :=
      ((measurable_pi_apply b).comp (measurable_pi_apply a)) hU
    exact P30.reader_measurable Ω R h1
  have hE' := germ_le h.1 _ hE
  rcases h.2.1 _ hE with h0 | h1
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h0)
  · exact Or.inl ((mem_ae_iff_prob_eq_one hE').2 h1)

/-- The quarter-turn symmetry of the four directional readings. -/
theorem germ_symmetric {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℕ → ℕ → Fin 4 → ℝ≥0∞} (h : S16.TrivialRotatingGerm P R) :
    ∀ᵐ ω ∂P, S16.tensorReader (R ω) 0 0 = S16.tensorReader (R ω) 1 1 ∧ S16.tensorReader (R ω) 0 1 = 0 := by
  obtain ⟨a, ha⟩ := tensor_const h 0 0
  obtain ⟨b, hb⟩ := tensor_const h 0 1
  obtain ⟨-, -, rot, hrot, hac, -, hR⟩ := h
  have ha' := ae_of_ae_map hrot.aemeasurable (hac.ae_le ha)
  have hb' := ae_of_ae_map hrot.aemeasurable (hac.ae_le hb)
  filter_upwards [ha, hb, ha', hb', hR] with ω h1 h2 h3 h4 h5
  have hq : ∀ i, S16.directionalReader (R (rot ω)) i = S16.directionalReader (R ω) (S16.quarterAxis i) := fun i => by
    simp only [S16.directionalReader, h5]
  have e0 : S16.tensorReader (R (rot ω)) 0 0 = S16.tensorReader (R ω) 1 1 := hq 0
  have e1 : S16.tensorReader (R (rot ω)) 0 1 = -S16.tensorReader (R ω) 0 1 := by
    change (S16.directionalReader (R (rot ω)) 2 - S16.directionalReader (R (rot ω)) 3) / 2 =
      -((S16.directionalReader (R ω) 2 - S16.directionalReader (R ω) 3) / 2)
    rw [hq 2, hq 3]
    change (S16.directionalReader (R ω) 3 - S16.directionalReader (R ω) 2) / 2 = _
    ring
  exact ⟨by rw [h1, ← h3, e0], by linarith⟩

theorem directional_symmetric {R : ℕ → ℕ → Fin 4 → ℝ≥0∞}
    (h : S16.tensorReader R 0 0 = S16.tensorReader R 1 1 ∧ S16.tensorReader R 0 1 = 0) (i : Fin 4) :
    S16.directionalReader R i = S16.directionalReader R (S16.quarterAxis i) := by
  have h1 : S16.directionalReader R 0 = S16.directionalReader R 1 := h.1
  have h2 : (S16.directionalReader R 2 - S16.directionalReader R 3) / 2 = 0 := h.2
  have h3 : S16.directionalReader R 2 = S16.directionalReader R 3 := by linarith
  fin_cases i
  · exact h1
  · exact h1.symm
  · exact h3
  · exact h3.symm

/-- The rectangle readings are continuous in the map and in the centre. -/
theorem tendsto_center {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (hfg : TendstoUniformly (fun n => f n) g atTop) {x : ℕ → ℂ} {x₀ : ℂ} (hx : Tendsto x atTop (𝓝 x₀))
    {v : ℂ} (hv : v ≠ 0) {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    Tendsto (fun n => S16.imageEL (f n) (S16.rectangleFamily (x n) r L v)) atTop
      (𝓝 (S16.imageEL g (S16.rectangleFamily x₀ r L v))) := by
  obtain ⟨p, hp⟩ := P703.exists_off g x₀ r L v
  simp only [P703.imageEL_pic _ hL]
  refine P703.tendsto_through _ _ (fun n => P703.pic_injective _ hL hr hv (x n))
    (P703.pic_injective _ hL hr hv x₀) hp ?_
  have h1 : Tendsto (fun n => (⟨f n, (f n).continuous⟩ : C(ST2.Sphere, ST2.Sphere))) atTop
      (𝓝 ⟨g, g.continuous⟩) := ContinuousMap.tendsto_iff_tendstoUniformly.2 hfg
  have h2 : Continuous fun q : ℂ => (⟨fun s => pt (q + (r : ℂ) * P30.zeta L v s),
      OnePoint.continuous_coe.comp (by fun_prop)⟩ : C(S15.Square, ST2.Sphere)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    refine OnePoint.continuous_coe.comp ?_
    fun_prop
  exact (ContinuousMap.continuous_comp'.tendsto (_, _)).comp (((h2.tendsto x₀).comp hx).prodMk_nhds h1)

/-- The reading of a rectangle is a Borel function of the sample and the centre together. -/
theorem measurable_reading {Ω : Type} [MeasurableSpace Ω] {F : Ω → ST2.Sphere ≃ₜ ST2.Sphere}
    (hF : @Measurable Ω C(ST2.Sphere, ST2.Sphere) inferInstance (borel _) fun ω => ⟨F ω, (F ω).continuous⟩)
    {r L : ℝ} (hr : 0 < r) (hL : 0 < L) {v : ℂ} (hv : v ≠ 0) :
    Measurable fun p : Ω × ℂ => S16.imageEL (F p.1) (S16.rectangleFamily p.2 r L v) := by
  let _ : MeasurableSpace C(ST2.Sphere, ST2.Sphere) := borel _
  have _ : BorelSpace C(ST2.Sphere, ST2.Sphere) := ⟨rfl⟩
  let H : Set C(ST2.Sphere, ST2.Sphere) := {a | ∃ h : ST2.Sphere ≃ₜ ST2.Sphere, a = ⟨h, h.continuous⟩}
  let R : H × ℂ → ℝ≥0∞ := fun a => S16.imageEL a.1.2.choose (S16.rectangleFamily a.2 r L v)
  have hR : Continuous R := by
    rw [continuous_iff_seqContinuous]
    intro a b hab
    refine tendsto_center ?_ ((continuous_snd.tendsto b).comp hab) hv hr hL
    have h1 := ((continuous_subtype_val.comp continuous_fst).tendsto b).comp hab
    have h2 : Tendsto (fun n => (⟨(a n).1.2.choose, (a n).1.2.choose.continuous⟩ : C(ST2.Sphere, ST2.Sphere)))
        atTop (𝓝 ⟨b.1.2.choose, b.1.2.choose.continuous⟩) := by
      rw [← b.1.2.choose_spec]
      exact h1.congr fun n => (a n).1.2.choose_spec
    exact ContinuousMap.tendsto_iff_tendstoUniformly.1 h2
  have hFm : Measurable fun ω => (⟨⟨F ω, (F ω).continuous⟩, F ω, rfl⟩ : H) := hF.subtype_mk
  convert hR.measurable.comp ((hFm.comp measurable_fst).prodMk (measurable_snd (α := Ω) (β := ℂ))) using 1
  funext p
  have h3 : (⟨⟨F p.1, (F p.1).continuous⟩, F p.1, rfl⟩ : H).2.choose = F p.1 := by
    have := (⟨⟨F p.1, (F p.1).continuous⟩, F p.1, rfl⟩ : H).2.choose_spec
    ext q
    exact (DFunLike.congr_fun this q).symm
  change _ = S16.imageEL _ _
  rw [h3]

/-- Fubini: the null sets per point become one null set of samples. -/
theorem readings_symmetric {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℕ → ST2.Sphere ≃ₜ ST2.Sphere}
    (hf : ∀ n, @Measurable Ω C(ST2.Sphere, ST2.Sphere) inferInstance (borel _)
      fun ω => ⟨f ω n, (f ω n).continuous⟩)
    (h : ∀ᵐ x ∂(volume : Measure ℂ), S16.TrivialRotatingGerm P (fun ω => S16.rectangleProfile (f ω) x)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure ℂ), ∀ i, S16.directionalReader (S16.rectangleProfile (f ω) x) i =
      S16.directionalReader (S16.rectangleProfile (f ω) x) (S16.quarterAxis i) := by
  have hR : Measurable fun p : Ω × ℂ => S16.rectangleProfile (f p.1) p.2 := by
    refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun N => measurable_pi_iff.2 fun i => ?_
    exact Measurable.limsup fun n => measurable_reading (hf n) (by positivity) (by positivity) (P541.axis_ne i)
  have hT := tensor_measurable hR
  have e (a b : Fin 2) : Measurable fun p : Ω × ℂ => S16.tensorReader (S16.rectangleProfile (f p.1) p.2) a b :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hT)
  have hm : MeasurableSet {p : Ω × ℂ | S16.tensorReader (S16.rectangleProfile (f p.1) p.2) 0 0 =
      S16.tensorReader (S16.rectangleProfile (f p.1) p.2) 1 1 ∧
        S16.tensorReader (S16.rectangleProfile (f p.1) p.2) 0 1 = 0} :=
    (measurableSet_eq_fun (e 0 0) (e 1 1)).inter (measurableSet_eq_fun (e 0 1) measurable_const)
  have h1 := (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure ℂ))
    (p := fun ω x => S16.tensorReader (S16.rectangleProfile (f ω) x) 0 0 =
      S16.tensorReader (S16.rectangleProfile (f ω) x) 1 1 ∧
        S16.tensorReader (S16.rectangleProfile (f ω) x) 0 1 = 0) hm).2
    (h.mono fun x hx => germ_symmetric hx)
  exact h1.mono fun ω hω => hω.mono fun x hx => directional_symmetric hx

end CriticalFK.P517
