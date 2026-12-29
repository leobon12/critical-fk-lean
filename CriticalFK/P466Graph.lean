import CriticalFK.P466Mean

/-!
# A path read in a fixed chart is the graph path of the field in this chart

`Fbd`: under the measure `κ` (the conditional law given the past) the path `γ` from the (random) time `T` on lies in the closure of `F(ℍ)`, `Z` is its
lift, and at each rational time `t` after `T` the field `h` has, given the past of the path and a mean `g`, a Gaussian law in `F(ℍ)` off the path;
the kernels `K t` average over the past of the path, and give in the chart, off the hull, the Gaussian law with the force mean of the lift. `Fbd.graph`: then the lift is the graph path of the field in the chart.
The clauses of `IGBlueprint.Lib.N29_8Fin.Fib` are checked; the pattern is `IGBlueprint.Lib.N29_8FibGraph`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace CriticalFK.P466
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Fib IGBlueprint.Lib.N21_2Fin
local notation "QH" => QuantumZipper.H

/-- The path stopped at `t`, at the rational times. -/
def xs {Ω : Type} (γ : Ω → ℝ≥0 → ℂ) (t : ℚ) (ω : Ω) : ℚ → ℂ := fun s => γ ω ((min s t : ℚ) : ℝ).toNNReal

/-- The field in a chart. -/
def fl (F : ℂ → ℂ) (h : HField) : HField := pullAdd hWin F (fun _ => 0) h

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

structure Fbd (κ : Measure Ω) (F : ℂ → ℂ) (T : Ω → ℝ≥0) (γ : Ω → ℝ≥0 → ℂ) (h : Ω → HField) (Z : Ω → ℝ → ℂ) (g : ℚ → Ω → HField)
    (K : ℚ → Ω → Measure Ω) (q : ℝ) (w : Word) : Prop where
  prob : IsProbabilityMeasure κ
  hd : DifferentiableOn ℂ F QH
  hi : InjOn F QH
  hm : MapsTo F QH QH
  hb : ∀ x : ℝ, F x ∉ F '' QH
  γm : ∀ s, Measurable fun ω => γ ω s
  gm : ∀ t, Measurable (g t)
  run : ∀ᵐ ω ∂κ, Run (Ioi (T ω : ℝ)) (Z ω)
  cont : ∀ᵐ ω ∂κ, Continuous (γ ω)
  old : ∀ᵐ ω ∂κ, ∀ s ≤ T ω, γ ω s ∉ F '' QH
  val : ∀ᵐ ω ∂κ, ∀ s : ℝ, (T ω : ℝ) < s → F (Z ω s) = γ ω s.toNNReal
  law : ∀ t : ℚ, ∀ ψ : HTest, tsupport ψ ⊆ F '' QH →
    condExp (observed fun ω => (xs γ t ω, g t ω)) κ (fun ω => cis (h ω ψ)) =ᵐ[κ] fun ω =>
      charGaussian (g t ω ψ) (greenCov (F '' QH \ γ ω '' Icc 0 (t : ℝ).toNNReal) ψ ψ)
  harm : ∀ t : ℚ, ∀ᵐ ω ∂κ, HarmonicDist (g t ω) (F '' QH \ γ ω '' Icc 0 (t : ℝ).toNNReal)
  tow : ∀ t : ℚ, ∀ C, MeasurableSet[observed (xs γ t)] C → ∀ ψ : HTest,
    ∫ ω in C, cis (h ω ψ) ∂κ = ∫ ω in C, (∫ ω', cis (h ω' ψ) ∂K t ω) ∂κ
  ker : ∀ t : ℚ, ∀ᵐ ω ∂κ, (T ω : ℝ) < t → Z ω t ∈ QH → ∀ W, (runPath (Ioi (T ω : ℝ)) (Z ω)).driven W → ∀ φ : HTest,
    (runPath (Ioi (T ω : ℝ)) (Z ω)).survives φ (ck (Ioi (T ω : ℝ)) (Z ω) t).toNNReal →
      ∫ ω', cis (fl F (h ω') φ) ∂K t ω =
        chr (runPath (Ioi (T ω : ℝ)) (Z ω)) q w (bR q w) W φ (ck (Ioi (T ω : ℝ)) (Z ω) t).toNNReal

theorem xs_meas {γ : Ω → ℝ≥0 → ℂ} (h : ∀ s, Measurable fun ω => γ ω s) (t : ℚ) : Measurable (xs γ t) :=
  measurable_pi_iff.2 fun _ => h _

/-- The vertical line, from the time `T` on. -/
theorem run_line (T : ℝ) : Run (Ioi T) fun t => ((t - T : ℝ) : ℂ) * Complex.I where
  op := isOpen_Ioi
  ne := ⟨T + 1, by simp⟩
  conn := ordConnected_Ioi
  cont := by fun_prop
  inj s _ t _ h := by
    have := mul_right_cancel₀ Complex.I_ne_zero h
    have : s - T = t - T := by exact_mod_cast this
    linarith
  start ε hε := ⟨T + ε / 2, by simp [hε], fun t ht hs => by
    have h1 : 0 < t - T := sub_pos.2 ht
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]; linarith⟩
  far R := ⟨T + |R| + 1, by simp only [mem_Ioi]; linarith [abs_nonneg R], fun t ht hs => by
    have h1 : 0 < t - T := sub_pos.2 ht
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]; linarith [le_abs_self R]⟩
  mem t ht := by
    have h1 : 0 < t - T := sub_pos.2 ht
    refine ⟨subset_closure (show 0 < Complex.im _ by simp; linarith), fun h0 => ?_⟩
    have := congrArg Complex.im (h0 : _ = (0 : ℂ))
    simp at this; linarith
  dense s t hst h := ⟨(s + t) / 2, ⟨by linarith, by linarith⟩, by
    have h1 : T < (s + t) / 2 := h ⟨by linarith, by linarith⟩
    show 0 < Complex.im _
    simp; linarith⟩

section Chart
variable {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F QH) (hi : InjOn F QH) (hm : MapsTo F QH QH)
include hd hi hm

/-- The image of the half-plane, as a window. -/
def dom (F : ℂ → ℂ) (hd : DifferentiableOn ℂ F QH) (hi : InjOn F QH) : Window :=
  ⟨F '' QH, SmallGammaGeodesics.CC.isOpen_image_conf QuantumZipper.isOpen_H hd hi⟩

/-- The rule of the field in the chart. -/
theorem fl_rule : ∃ P : HTest → HTest, (∀ h φ, fl F h φ = h (P φ)) ∧ (∀ φ : HTest, tsupport (P φ : ℂ → ℝ) ⊆ F '' tsupport (φ : ℂ → ℝ)) ∧
    (∀ (a : ℂ → ℝ) (φ : HTest), ∫ y, a y * P φ y = ∫ z, a (F z) * φ z) ∧ ∀ φ : HTest, IsPush F hWin φ (P φ) := by
  obtain ⟨P, hPs, hPe, hPi, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) (f := F) (b := fun _ => 0) hd hi hm continuousOn_const
  have hp : ∀ φ : HTest, IsPush F hWin φ (P φ) := fun φ => ⟨fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hPs φ h), hPj φ⟩
  refine ⟨P, fun h φ => ?_, fun φ => ?_, hPi, hp⟩
  · have := hPe h φ
    simp only [zero_mul, integral_zero, add_zero] at this; exact this
  · obtain ⟨χ, h1, h2⟩ := exists_push (U := hWin) (V := hWin) hd hi hm φ
    rw [(hp φ).unique hd hi h1]; exact h2

omit hm in
/-- The Green form in the chart. -/
theorem green_chart {K K' : Set ℂ} (hK : IsClosed K) (hK' : IsClosed K') (hKK : ∀ z ∈ QH, F z ∈ K ↔ z ∈ K') {φ ψ : HTest}
    (hp : IsPush F hWin φ ψ) : greenCov (F '' QH \ K) ψ ψ = greenCov (QH \ K') φ φ := by
  have hbj : BijOn F QH (F '' QH) := hi.bijOn_image
  obtain ⟨χ, hχ, -⟩ := exists_push (U := dom F hd hi) (V := hWin) hd hi hbj.mapsTo φ
  have h1 : (ψ : ℂ → ℝ) = χ := hp.unique hd hi hχ
  rw [h1]
  exact N24_3Fin.green_push (U := dom F hd hi) (V := hWin) (g := F) hd hbj hK hK' hKK hχ hχ

/-- A harmonic field stays harmonic in the chart. -/
theorem harm_chart {A B : Set ℂ} (hB : IsOpen B) (hBH : B ⊆ QH) (h : MapsTo F B A) {k : HField} (hk : HarmonicDist k A) :
    HarmonicDist (fl F k) B := by
  obtain ⟨g, hg, hr⟩ := hk
  obtain ⟨P, h1, h2, h3, -⟩ := fl_rule hd hi hm
  refine ⟨fun z => g (F z), fun z hz => ?_, fun ψ hψ => ?_⟩
  · exact N4_1.harmonicAt_comp (hg _ (h hz)) (hd.analyticAt (QuantumZipper.isOpen_H.mem_nhds (hBH hz)))
  · rw [h1, hr _ ((h2 ψ).trans ((image_mono hψ).trans h.image_subset)), h3]

end Chart

variable {κ : Measure Ω} {F : ℂ → ℂ} {T : Ω → ℝ≥0} {γ : Ω → ℝ≥0 → ℂ} {h : Ω → HField} {Z : Ω → ℝ → ℂ} {g : ℚ → Ω → HField}
  {K : ℚ → Ω → Measure Ω} {q : ℝ} {w : Word}

/-- The part of the chart off the past of the path. -/
theorem Fbd.region (H : Fbd κ F T γ h Z g K q w) {ω : Ω} (h1 : Run (Ioi (T ω : ℝ)) (Z ω)) (h2 : ∀ s ≤ T ω, γ ω s ∉ F '' QH)
    (h3 : ∀ s : ℝ, (T ω : ℝ) < s → F (Z ω s) = γ ω s.toNNReal) {t : ℝ} (ht : (T ω : ℝ) < t) {z : ℂ} (hz : z ∈ QH) :
    F z ∈ γ ω '' Icc 0 t.toNNReal ↔ z ∈ (runPath (Ioi (T ω : ℝ)) (Z ω)).track (ck (Ioi (T ω : ℝ)) (Z ω) t).toNNReal := by
  constructor
  · rintro ⟨s, hs, he⟩
    have hTs : T ω < s := not_le.1 fun hn => h2 s hn (he ▸ mem_image_of_mem F hz)
    have hTs' : (T ω : ℝ) < s := by exact_mod_cast hTs
    have hst : (s : ℝ) ≤ t := by
      have := hs.2
      rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((T ω).2.trans ht.le)] at this
    have h4 := h3 s hTs'
    rw [Real.toNNReal_coe, he] at h4
    have h5 : Z ω s ∈ QH := by
      have h6 : 0 ≤ (Z ω s).im := by
        have := (h1.mem s hTs').1
        rwa [show closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOf_lt_im 0] at this
      rcases h6.lt_or_eq with h7 | h7
      · exact h7
      · have h8 : Z ω s = ((Z ω s).re : ℂ) := Complex.ext rfl (by simp [← h7])
        exact absurd (by rw [← h8, h4]; exact mem_image_of_mem F hz) (H.hb (Z ω s).re)
    refine ⟨(ck (Ioi (T ω : ℝ)) (Z ω) s).toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal ((ck_mono h1).monotoneOn hTs' ht hst)⟩, ?_⟩
    rw [run_ck h1 hTs']; exact H.hi h5 hz h4
  · rintro ⟨u, hu, he⟩
    have he : (runPath (Ioi (T ω : ℝ)) (Z ω)).η u = z := he
    have hu0 : 0 < u := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, run_zero] at he
      rw [← he] at hz; exact lt_irrefl _ (show 0 < (0 : ℂ).im from hz)
    have h5 := kp_mem h1 hu0
    rw [run_eq hu0] at he
    refine ⟨(kp (Ioi (T ω : ℝ)) (Z ω) u).toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal ?_⟩, by rw [← h3 _ h5, he]⟩
    rw [kp_le h1 hu0 ht, ← Real.coe_toNNReal _ (ck_pos h1 ht).le]
    exact_mod_cast hu.2

omit mΩ in
/-- The value at `t` of a path continuous at `t`, read from the values before `t` at the rational times with the record in `D`. -/
theorem left_read {D : Set ℂ} (hD : MeasurableSet D) {Fi : ℂ → ℂ} (hF : Measurable Fi) (t : ℚ) :
    ∃ L : (ℚ → ℂ) → ℂ, Measurable L ∧ ∀ (c : ℚ → ℂ) (Z : ℝ → ℂ), ContinuousAt Z t → ∀ T : ℝ, T < t →
      (∀ s : ℚ, s < t → c s ∈ D → T < s ∧ Fi (c s) = Z s) → (∀ a : ℝ, a < t → ∃ s : ℚ, a < s ∧ s < t ∧ c s ∈ D) → L c = Z t := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let A : ℕ → ℕ → (ℚ → ℂ) → Prop := fun n k c => ((t : ℝ) - 1 / (n + 1) < e k ∧ e k < t) ∧ c (e k) ∈ D
  have hA : ∀ n k, MeasurableSet {c | A n k c} := fun n k => (MeasurableSet.const _).inter ((measurable_pi_apply (e k)) hD)
  have hp : ∀ n (c : ℚ → ℂ), ∃ k, A n k c ∨ ∀ j, ¬ A n j c := fun n c => by
    by_cases h : ∃ k, A n k c
    · exact h.imp fun k hk => Or.inl hk
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have hB : ∀ n k, MeasurableSet {c | A n k c ∨ ∀ j, ¬ A n j c} := fun n k => by
    have e : {c | A n k c ∨ ∀ j, ¬ A n j c} = {c | A n k c} ∪ ⋂ j, {c | A n j c}ᶜ := by
      ext c; simp only [mem_union, mem_iInter, mem_compl_iff]; rfl
    rw [e]; exact (hA n k).union (MeasurableSet.iInter fun j => (hA n j).compl)
  let f : ℕ → (ℚ → ℂ) → ℂ := fun n c => Fi (c (e (Nat.find (hp n c))))
  have hf : ∀ n, Measurable (f n) := fun n =>
    Measurable.find (f := fun k (c : ℚ → ℂ) => Fi (c (e k))) (fun k => hF.comp (measurable_pi_apply (e k)))
      (fun k => hB n k) (hp n)
  refine ⟨fun c => limUnder atTop fun n => f n c, (StronglyMeasurable.limUnder fun n => (hf n).stronglyMeasurable).measurable,
    fun c Z hZ T hT h1 h2 => Tendsto.limUnder_eq ?_⟩
  have h3 : ∀ n, A n (Nat.find (hp n c)) c := fun n => by
    rcases Nat.find_spec (hp n c) with h | h
    · exact h
    · obtain ⟨s, hs1, hs2, hs3⟩ := h2 (t - 1 / (n + 1)) (sub_lt_self _ (by positivity))
      obtain ⟨k, rfl⟩ := he s
      exact absurd ⟨⟨hs1, hs2⟩, hs3⟩ (h k)
  have h4 : Tendsto (fun n => (e (Nat.find (hp n c)) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => (t : ℝ) - 1 / (n + 1)) (h := fun _ => (t : ℝ)) ?_ tendsto_const_nhds
      (fun n => (h3 n).1.1.le) fun n => (Rat.cast_le (K := ℝ)).2 (h3 n).1.2.le
    have h5 : Tendsto (fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 ((t : ℝ) - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [sub_zero] at h5
  exact (hZ.tendsto.comp h4).congr fun n => (h1 _ (h3 n).1.2 (h3 n).2).2.symm

/-- **The graph identity in the chart.** -/
theorem Fbd.graph (H : Fbd κ F T γ h Z g K q w) (hw : w.legal) (hq : 0 < q) (hG : GFF κ (fun ω => fl F (h ω)) (w.mean q)) :
    ∀ᵐ ω ∂κ, hcurve (runPath (Ioi (T ω : ℝ)) (Z ω)) = graphPath q w (fl F (h ω)) := by
  classical
  have := H.prob
  -- the inverse of the chart, measurable
  set D := F '' QH with hD
  have hDo : IsOpen D := (dom F H.hd H.hi).isOpen
  let Fi : ℂ → ℂ := D.piecewise (Function.invFunOn F QH) fun _ => 0
  have hinv : ∀ z ∈ QH, Fi (F z) = z := fun z hz => by
    show D.piecewise _ _ _ = _
    rw [piecewise_eq_of_mem _ _ _ (mem_image_of_mem F hz)]; exact H.hi.leftInvOn_invFunOn hz
  have hFim : Measurable Fi := by
    have h1 : DifferentiableOn ℂ (Function.invFunOn F QH) D := by
      refine (QuantumZipper.CA.differentiableOn_univalentOPH_symm QuantumZipper.isOpen_H H.hd H.hi).congr ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [H.hi.leftInvOn_invFunOn hz]
      exact (QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H H.hd H.hi hz).symm
    exact h1.continuousOn.measurable_piecewise continuousOn_const hDo.measurableSet
  -- good samples
  set Good : Ω → Prop := fun ω => Run (Ioi (T ω : ℝ)) (Z ω) ∧ (∀ t : ℝ, (T ω : ℝ) < t → γ ω t.toNNReal ∈ D → Z ω t = Fi (γ ω t.toNNReal)) ∧
    (∀ s ≤ T ω, γ ω s ∉ D) ∧ ∀ a b : ℝ, (T ω : ℝ) ≤ a → a < b → ∃ s : ℚ, a < s ∧ s < b ∧ γ ω (s : ℝ).toNNReal ∈ D with hGd
  have hgood : ∀ᵐ ω ∂κ, Good ω := by
    filter_upwards [H.run, H.val, H.cont, H.old] with ω h1 h2 h3 h4
    refine ⟨h1, fun t ht hD' => ?_, h4, fun a b ha hab => ?_⟩
    · obtain ⟨z, hz, he⟩ := id hD'
      have h5 : Z ω t ∈ QH := by
        have h6 : 0 ≤ (Z ω t).im := by
          have := (h1.mem t ht).1
          rwa [show closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOf_lt_im 0] at this
        rcases h6.lt_or_eq with h7 | h7
        · exact h7
        · have h8 : Z ω t = ((Z ω t).re : ℂ) := Complex.ext rfl (by simp [← h7])
          exact absurd (by rw [← h8, h2 t ht]; exact hD') (H.hb (Z ω t).re)
      rw [← h2 t ht, hinv _ h5]
    · obtain ⟨m, hm1, hm2⟩ := exists_between hab
      obtain ⟨r, hr, hrH⟩ := h1.dense m b hm2 fun x hx => ha.trans_lt (hm1.trans_le hx.1)
      have hTr : (T ω : ℝ) < r := ha.trans_lt (hm1.trans hr.1)
      have ho : IsOpen (Ioo a b ∩ (fun s : ℝ => γ ω s.toNNReal) ⁻¹' D) :=
        isOpen_Ioo.inter (hDo.preimage (h3.comp continuous_real_toNNReal))
      obtain ⟨_, hs, s, rfl⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨r, ⟨hm1.trans hr.1, hr.2⟩, by
        show γ ω r.toNNReal ∈ D
        rw [← h2 r hTr]; exact mem_image_of_mem F hrH⟩ |>.elim fun s hs => (⟨_, hs, s, rfl⟩ : ∃ x : ℝ, x ∈ _ ∧ ∃ s : ℚ, (s : ℝ) = x)
      exact ⟨s, hs.1.1, hs.1.2, hs.2⟩
  set N : Set Ω := toMeasurable κ {ω | ¬ Good ω} with hN
  have hN0 : κ N = 0 := by rw [hN, measure_toMeasurable]; exact hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNg : ∀ ω ∉ N, Good ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hae : ∀ᵐ ω ∂κ, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  set Th : Ω → ℝ := fun ω => if ω ∈ N then 0 else T ω with hTh
  have hThT : ∀ ω ∉ N, Th ω = T ω := fun ω hω => ite_eq_right hω
  set Y : Ω → ℝ → ℂ := fun ω => if ω ∈ N then fun t => ((t - (0 : ℝ) : ℝ) : ℂ) * Complex.I else Z ω with hY
  have hYZ : ∀ ω ∉ N, Y ω = Z ω := fun ω hω => ite_eq_right hω
  set I : Ω → Set ℝ := fun ω => Ioi (Th ω) with hI
  have hIT : ∀ ω ∉ N, I ω = Ioi (T ω : ℝ) := fun ω hω => by show Ioi (Th ω) = _; rw [hThT ω hω]
  have hYr : ∀ ω, Run (I ω) (Y ω) := fun ω => by
    by_cases hω : ω ∈ N
    · rw [show Y ω = _ from ite_eq_left hω, show I ω = Ioi (0 : ℝ) by show Ioi (Th ω) = _; rw [show Th ω = 0 from ite_eq_left hω]]
      exact run_line _
    · rw [hYZ ω hω, hIT ω hω]; exact (hNg ω hω).1
  set J : ℚ → MeasurableSpace Ω := fun t => readSigma κ (xs γ t) with hJ
  have hIm : ∀ t : ℚ, MeasurableSet[J t] {ω | (t : ℝ) ∈ I ω} := fun t => by
    have hev : ∀ s : ℚ, Measurable fun c : ℚ → ℂ => c s := fun s => measurable_pi_apply s
    set C : Set (ℚ → ℂ) := ⋃ s : ℚ, {c | (0 ≤ s ∧ s < t) ∧ c s ∈ D} with hC
    have hCm : MeasurableSet C := MeasurableSet.iUnion fun s => (MeasurableSet.const _).inter ((hev s) hDo.measurableSet)
    have key : ∀ ω ∉ N, ((t : ℝ) ∈ I ω ↔ xs γ t ω ∈ C) := fun ω hω => by
      obtain ⟨-, -, g3, g4⟩ := hNg ω hω
      rw [hIT ω hω]
      constructor
      · intro ht
        obtain ⟨s, hs1, hs2, hsD⟩ := g4 _ _ le_rfl (show (T ω : ℝ) < t from ht)
        have h0 : (0 : ℝ) ≤ s := (T ω).2.trans hs1.le
        have hst : s < t := by exact_mod_cast hs2
        refine mem_iUnion.2 ⟨s, ⟨by exact_mod_cast h0, hst⟩, ?_⟩
        show γ ω ((min s t : ℚ) : ℝ).toNNReal ∈ D
        rw [min_eq_left hst.le]; exact hsD
      · intro h
        obtain ⟨s, ⟨h0, hst⟩, hs⟩ := mem_iUnion.1 h
        have hs : γ ω ((min s t : ℚ) : ℝ).toNNReal ∈ D := hs
        rw [min_eq_left hst.le] at hs
        have h1 : ¬ (s : ℝ).toNNReal ≤ T ω := fun h => g3 _ h hs
        have h2 : (T ω : ℝ) < s := by
          rw [not_le, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast h0)] at h1; exact h1
        exact h2.trans (by exact_mod_cast hst)
    have hT0 : MeasurableSet {ω | (t : ℝ) ∈ I ω} := by
      have e : {ω | (t : ℝ) ∈ I ω} = N.ite {ω | (0 : ℝ) < t} ((xs γ t) ⁻¹' C) := by
        ext ω
        by_cases hω : ω ∈ N
        · simp only [Set.ite, mem_union, mem_inter_iff, hω, Set.mem_sdiff, not_true, and_true, and_false, or_false]
          show Th ω < t ↔ _
          rw [show Th ω = 0 from ite_eq_left hω]; rfl
        · simp only [Set.ite, mem_union, mem_inter_iff, hω, Set.mem_sdiff, not_false_eq_true, and_true, and_false, false_or]
          exact key ω hω
      rw [e]
      exact hNm.ite (MeasurableSet.const _) ((xs_meas H.γm t) hCm)
    exact N42_1Fin.mem_readSigma.2 ⟨hT0, _, ⟨C, hCm, rfl⟩, hae.mono fun ω hω => key ω hω⟩
  have hObs : Obs κ J I Y := by
    refine ⟨fun t => N42_1Fin.readSigma_le _, fun s t hst => ?_, fun t s hs h0 => N42_1Fin.readSigma_null s hs h0, hYr, hIm, fun t => ?_⟩
    · refine N42_1Fin.readSigma_mono_of (f := fun c : ℚ → ℂ => fun u => c (min u s)) (by fun_prop) (ae_of_all _ fun ω => ?_)
      funext u
      show γ ω ((min u s : ℚ) : ℝ).toNNReal = γ ω ((min (min u s) t : ℚ) : ℝ).toNNReal
      rw [min_assoc, min_eq_left hst]
    · have hNJ : MeasurableSet[J t] N := N42_1Fin.readSigma_null _ hNm hN0
      obtain ⟨Lt, hLm, hLt⟩ := left_read hDo.measurableSet hFim t
      have hFJ : Measurable[J t] fun ω => Lt (xs γ t ω) :=
        N42_1Fin.measurable_readSigma_of hLm (hLm.comp (xs_meas H.γm t)) (ae_of_all _ fun _ => rfl)
      have e : ({ω | (t : ℝ) ∈ I ω}.indicator fun ω => Y ω t) = {ω | (t : ℝ) ∈ I ω}.indicator
          (N.piecewise (fun _ => ((t - (0 : ℝ) : ℝ) : ℂ) * Complex.I) fun ω => Lt (xs γ t ω)) := by
        funext ω
        by_cases ht : (t : ℝ) ∈ I ω
        · rw [indicator_of_mem (show ω ∈ {ω | (t : ℝ) ∈ I ω} from ht), indicator_of_mem (show ω ∈ {ω | (t : ℝ) ∈ I ω} from ht)]
          by_cases hω : ω ∈ N
          · rw [piecewise_eq_of_mem _ _ _ hω, show Y ω = _ from ite_eq_left hω]
          · rw [piecewise_eq_of_notMem _ _ _ hω, hYZ ω hω]
            rw [hIT ω hω] at ht
            obtain ⟨g1, g2, g3, g4⟩ := hNg ω hω
            have ht' : (T ω : ℝ) < t := ht
            refine (hLt _ (Z ω) ((g1.cont t ht').continuousAt (isOpen_Ioi.mem_nhds ht')) (T ω) ht' (fun s hs hsD => ?_) fun a ha => ?_).symm
            · have hsD : γ ω ((min s t : ℚ) : ℝ).toNNReal ∈ D := hsD
              show _ < (s : ℝ) ∧ Fi (γ ω ((min s t : ℚ) : ℝ).toNNReal) = _
              rw [min_eq_left hs.le] at hsD ⊢
              have h1 : (T ω : ℝ) < s := by
                by_contra hn
                exact g3 _ (Real.toNNReal_le_iff_le_coe.2 (not_lt.1 hn)) hsD
              exact ⟨h1, (g2 s h1 hsD).symm⟩
            · obtain ⟨s, h1, h2, h3⟩ := g4 (max a (T ω)) t (le_max_right _ _) (max_lt ha ht')
              refine ⟨s, (le_max_left _ _).trans_lt h1, by exact_mod_cast h2, ?_⟩
              show γ ω ((min s t : ℚ) : ℝ).toNNReal ∈ D
              rw [min_eq_left (by exact_mod_cast h2.le)]; exact h3
        · rw [indicator_of_notMem (show ω ∉ {ω | (t : ℝ) ∈ I ω} from ht), indicator_of_notMem (show ω ∉ {ω | (t : ℝ) ∈ I ω} from ht)]
      rw [e]
      let := J t
      exact (measurable_const.piecewise hNJ hFJ).indicator (hIm t)
  have hpth : ∀ ω ∉ N, pth I Y ω = runPath (Ioi (T ω : ℝ)) (Z ω) := fun ω hω => by unfold pth; rw [hYZ ω hω, hIT ω hω]
  have hckt : ∀ (t : ℚ), ∀ ω ∉ N, ckt I Y t ω = (ck (Ioi (T ω : ℝ)) (Z ω) t).toNNReal := fun t ω hω => by
    unfold ckt; rw [hYZ ω hω, hIT ω hω]
  obtain ⟨W, hW⟩ : ∃ W : Ω → ℝ≥0 → ℝ, ∀ ω, (pth I Y ω).driven (W ω) := by
    choose W hW using fun ω => ((n29_3 _ (run_valid (hYr ω))).2.2.2.2.2.2.2 (run_inj (hYr ω))).2
    exact ⟨W, hW⟩
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := fl_rule H.hd H.hi H.hm
  have hlaw : ∀ (t : ℚ) (φ : HTest), ∀ᵐ ω ∂κ, (t : ℝ) ∈ I ω → Y ω t ∈ IGBlueprint.H →
      condExp (readSigma κ fun ω => (xs γ t ω, g t ω)) κ (fun ω => cis (fl F (h ω) φ)) ω =
        charGaussian (fl F (g t ω) φ) (greenCov (IGBlueprint.H \ (pth I Y ω).track (ckt I Y t ω)) φ φ) := fun t φ => by
    have hint : Integrable (fun ω => cis (fl F (h ω) φ)) κ :=
      Integrable.of_bound (cisf_meas hG.2.1 φ).aestronglyMeasurable 1 (ae_of_all _ fun ω => (N29_8Fin.norm_cis _).le)
    have h1 := N42_1Fin.condExp_readSigma ((xs_meas H.γm t).prodMk (H.gm t)) hint
    have h2 := H.law t (P φ) ((hP2 φ).trans (image_mono φ.tsupport_subset))
    have e : (fun ω => cis (fl F (h ω) φ)) = fun ω => cis (h ω (P φ)) := by funext ω; rw [hP1]
    rw [e] at h1 ⊢
    filter_upwards [h1, h2, hae, H.old, H.val, H.cont] with ω h3 h4 h5 h6 h7 h8 ht _
    rw [hIT ω h5] at ht
    rw [h3, h4, hP1]
    congr 1
    rw [hpth ω h5, hckt t ω h5]
    exact green_chart H.hd H.hi (isCompact_Icc.image h8).isClosed (N29_3.isCompact_image (run_valid (hNg ω h5).1).1 _).isClosed
      (fun z hz => H.region (hNg ω h5).1 h6 h7 ht hz) (hP4 φ)
  have hharm : ∀ t : ℚ, ∀ᵐ ω ∂κ, (t : ℝ) ∈ I ω → Y ω t ∈ IGBlueprint.H →
      HarmonicDist (fl F (g t ω)) (IGBlueprint.H \ (pth I Y ω).track (ckt I Y t ω)) := fun t => by
    filter_upwards [H.harm t, hae, H.old, H.val] with ω h1 h5 h6 h7 ht _
    rw [hIT ω h5] at ht
    rw [hpth ω h5, hckt t ω h5]
    refine harm_chart (A := F '' QH \ γ ω '' Icc 0 (t : ℝ).toNNReal) H.hd H.hi H.hm (QuantumZipper.isOpen_H.sdiff (N29_3.isCompact_image (run_valid (hNg ω h5).1).1 _).isClosed)
      sdiff_subset (fun z hz => ⟨mem_image_of_mem F hz.1, fun h => hz.2 ((H.region (hNg ω h5).1 h6 h7 ht hz.1).1 h)⟩) h1
  have hle : ∀ t : ℚ, J t ≤ readSigma κ fun ω => (xs γ t ω, g t ω) := fun t =>
    N42_1Fin.readSigma_mono_of measurable_fst (ae_of_all _ fun ω => rfl)
  have hch : ∀ (t : ℚ) (φ : HTest), ∀ᵐ ω ∂κ, (t : ℝ) ∈ I ω → Y ω t ∈ IGBlueprint.H → (pth I Y ω).survives φ (ckt I Y t ω) →
      condExp (J t) κ (fun ω => cis (fl F (h ω) φ)) ω = chr (pth I Y ω) q w (bR q w) (W ω) φ (ckt I Y t ω) := fun t φ => by
    obtain ⟨v, hv1, hv2⟩ := chr_known (q := q) (b := bR q w) hObs hW hw t φ
    have hint : Integrable (fun ω => cis (fl F (h ω) φ)) κ :=
      Integrable.of_bound (cisf_meas hG.2.1 φ).aestronglyMeasurable 1 (ae_of_all _ fun ω => (N29_8Fin.norm_cis _).le)
    have h1 := cond_of_tow (κ := κ) (hObs.le t) hint (live_meas hObs t φ) hv1 (k := fun ω => ∫ ω', cis (fl F (h ω') φ) ∂K t ω) (by
        refine ae_of_all _ fun ω hω => ?_
        rw [hv2 ω hω.1 hω.2.2]
        have h3 := green_nonneg (ext_open (pth_valid hObs ω) (ckt I Y t ω)) (ext_sub_H (pth_valid hObs ω) _) φ hω.2.2
        show ‖charGaussian _ _‖ ≤ 1
        unfold charGaussian
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]
        rw [Complex.div_ofNat_re, Complex.ofReal_re]
        linarith) (by
        filter_upwards [H.ker t, hae] with ω h3 h5 hω
        have ht := hω.1
        rw [hIT ω h5] at ht
        rw [hv2 ω hω.1 hω.2.2]
        have h2 := hW ω
        have h6 := hω.2.2
        show _ = chr _ q w _ _ φ (ckt I Y t ω)
        rw [hpth ω h5] at h2 h6 ⊢
        rw [hckt t ω h5] at h6 ⊢
        exact h3 ht (by have := hω.2.1; rwa [hYZ ω h5] at this) (W ω) h2 φ h6) (fun C hC => by
        obtain ⟨hCm, C', hC', he⟩ := N42_1Fin.mem_readSigma.1 hC
        have he' : C =ᵐ[κ] C' := he.mono fun _ h => propext h
        rw [setIntegral_congr_set he', setIntegral_congr_set he']
        simp only [hP1]
        exact H.tow t C' hC' (P φ))
    filter_upwards [h1] with ω h2 h3 h4 h5
    rw [h2 ⟨h3, h4, h5⟩, hv2 ω h3 h5]; rfl
  have hfib : Fib κ J I Y (fun ω => fl F (h ω)) q w (bR q w) W fun t ω => fl F (g t ω) := by
    refine ⟨hObs, hG.2.1, hW, fun t => ⟨readSigma κ fun ω => (xs γ t ω, g t ω), hle t, N42_1Fin.readSigma_le _, hlaw t⟩, hharm, fun t => ?_,
      fun t φ => ?_⟩
    · exact mean_of (κ := κ) hObs hG.2.1 (hle t) (N42_1Fin.readSigma_le _) (hlaw t) (hharm t) (hch t)
    · obtain ⟨v, h1, h2⟩ := chr_known (q := q) (b := bR q w) hObs hW hw t φ
      exact ⟨v, h1, ae_of_all _ fun ω ht _ hs => h2 ω ht hs⟩
  filter_upwards [hfib.graph hw hq hG, hae] with ω h1 h2
  rw [hpth ω h2] at h1
  exact h1

end CriticalFK.P466
