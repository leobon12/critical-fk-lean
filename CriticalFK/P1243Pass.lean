import CriticalFK.P1243Count

/-! Lower semicontinuity of the expected sums along the disks, convergence of the
expected number of walls by the second moment, and the passage of local observables. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1243
open S10 P203 P1084 P1166 P1064

/-- `P1197.le_of_tv` along infinitely many indices. -/
theorem le_of_tv_frequently {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X) (ν : Measure X)
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hlim : Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0)) {E : Set X} {ε : ℝ≥0∞}
    (h : ∃ᶠ n in atTop, μ n E ≤ ε) : ν E ≤ ε := by
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop h
  exact P1197.le_of_tv (fun k => μ (φ k)) ν (hlim.comp hφ.tendsto_atTop) (Eventually.of_forall h1)

variable {p : Bool} {Q : Measure WallSample}

/-- `P1197.transfer_le` along infinitely many radii. -/
theorem transfer_frequently (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (n : ℕ) {P : WallSystem → Prop}
    (hP : ∀ S T, ValidSystem p S → ValidSystem p T → Agree n S T → P S → P T) {ε : ℝ≥0∞}
    (hd : ∃ᶠ R in atTop, mixedDiskSamples p R {x | P x.2} ≤ ε) : Q {x | P x.2} ≤ ε := by
  let := hg.probability
  let := P206.wall_standardBorel
  let C : LocalAuxiliaryField (fieldBall n) × Measure S10.Wall → WallCode := fun y => countCode y.2
  have hC : Measurable C := measurable_countCode.comp measurable_snd
  let E : Set WallCode := {y | ∃ S, ValidSystem p S ∧
    countCode (localWallCounting (S43.disk ((n : ℝ) + 1)) S) = y ∧ P S}
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) := mixedDiskLocalLaw_finite hF p R n
  have hlim := Lib.N25_2.tendsto_tv_map hC (hl n)
  have hD : ∃ᶠ R in atTop, (mixedDiskLocalLaw p R n).map C E ≤ ε := by
    refine (hd.and_eventually (eventually_ge_atTop n)).mono ?_
    rintro R ⟨hR, hn⟩
    let := mixedDiskSamples_probability hF p R
    let : StandardBorelSpace (Fld (fieldBall R)) := LQGMetric.standardBorelSpace_distOn _
    let : Nonempty (Fld (fieldBall R) × WallSystem) := ⟨(0, fun _ => none)⟩
    rw [mixedDiskLocalLaw, Measure.map_map hC (measurable_diskLocalReadout hn),
      P204.map_apply_of_standardBorel_source _ (hC.comp (measurable_diskLocalReadout hn))]
    refine (measure_mono_ae ?_).trans hR
    filter_upwards [mixedDiskSamples_valid hF p R] with x hv
    rintro ⟨S, hS, he, hn⟩
    exact hP S x.2 hS hv (fun W hW =>
      ⟨occurs_of_code hS hv he W hW, occurs_of_code hv hS he.symm W hW⟩) hn
  have hQ := le_of_tv_frequently _ _ hlim hD
  rw [Measure.map_map hC (measurable_sphereLocalReadout n)] at hQ
  refine (measure_mono_ae ?_).trans ((Measure.le_map_apply
    (hC.comp (measurable_sphereLocalReadout n)).aemeasurable E).trans hQ)
  filter_upwards [hg.valid] with x hv hx
  exact ⟨x.2, hv, rfl, hx⟩

/-- Local measurable events converge. -/
theorem event_tendsto (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (n : ℕ) {E : Set WallSystem} (hE : MeasurableSet E)
    (hP : ∀ S T, ValidSystem p S → ValidSystem p T → Agree n S T → S ∈ E → T ∈ E) :
    Tendsto (fun R => mixedDiskSamples p R {x | x.2 ∈ E}) atTop (𝓝 (Q {x | x.2 ∈ E})) := by
  let := hg.probability
  have hpr (R : ℕ) := mixedDiskSamples_probability hF p R
  have hP' : ∀ S T, ValidSystem p S → ValidSystem p T → Agree n S T → ¬ S ∈ E → ¬ T ∈ E :=
    fun S T hS hT h hn hT' => hn (hP T S hT hS (fun W hW => (h W hW).symm) hT')
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_contra hn
    refine ha.not_ge (transfer_frequently hF hg hl n (P := fun S => S ∈ E) hP ?_)
    exact (not_eventually.1 hn).mono fun R hR => not_lt.1 hR
  · by_contra hn
    have h1 : ∃ᶠ R in atTop, b ≤ mixedDiskSamples p R {x | x.2 ∈ E} :=
      (not_eventually.1 hn).mono fun R hR => not_lt.1 hR
    have hb1 : b ≤ 1 := by
      obtain ⟨R, hR⟩ := h1.exists
      exact hR.trans prob_le_one
    have h2 : Q {x | ¬ x.2 ∈ E} ≤ 1 - b := by
      refine transfer_frequently hF hg hl n (P := fun S => ¬ S ∈ E) hP' (h1.mono fun R hR => ?_)
      have := prob_compl_eq_one_sub (μ := mixedDiskSamples p R) (hE.preimage measurable_snd)
      exact this.le.trans (tsub_le_tsub_left hR 1)
    have h3 : Q {x | ¬ x.2 ∈ E} = 1 - Q {x | x.2 ∈ E} :=
      prob_compl_eq_one_sub (μ := Q) (hE.preimage measurable_snd)
    rw [h3] at h2
    exact hb.not_ge ((ENNReal.sub_le_sub_iff_left hb1 ENNReal.one_ne_top).1 h2)

/-- An upper bound along infinitely many indices passes to the limit. -/
def LowerLimit (a : ℕ → ℝ≥0∞) (b : ℝ≥0∞) : Prop := ∀ C, (∃ᶠ R in atTop, a R ≤ C) → b ≤ C

theorem local_lowerLimit (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (n : ℕ) {h : WallSystem → ℝ≥0∞} (hm : Measurable h)
    (hP : ∀ S T, ValidSystem p S → ValidSystem p T → Agree n S T → h S = h T) :
    LowerLimit (fun R => ∫⁻ x, h x.2 ∂mixedDiskSamples p R) (∫⁻ x, h x.2 ∂Q) := by
  intro C hC
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hC
  have hmX {X : Type} [MeasurableSpace X] : Measurable fun x : X × WallSystem => h x.2 :=
    hm.comp measurable_snd
  have h2 := P1024.lintegral_le_of_setwise
    (fun k => (mixedDiskSamples p (φ k)).map fun x => h x.2) (Q.map fun x => h x.2)
    (fun A hA => by
      simp only [Measure.map_apply hmX hA]
      exact (event_tendsto hF hg hl n (hm hA) fun S T hS hT hST hSA => by
        change h T ∈ A
        rw [← hP S T hS hT hST]; exact hSA).comp hφ.tendsto_atTop)
    id C (Eventually.of_forall fun k => by
      rw [lintegral_map measurable_id hmX]; exact h1 k)
  rwa [lintegral_map measurable_id hmX] at h2

/-- Two parts which are lower semicontinuous, with convergent finite sum, converge. -/
theorem tendsto_of_sum {a b t : ℕ → ℝ≥0∞} {a₀ b₀ t₀ : ℝ≥0∞} (h : ∀ R, a R + b R = t R)
    (h₀ : a₀ + b₀ = t₀) (ht : Tendsto t atTop (𝓝 t₀)) (hfin : t₀ ≠ ∞)
    (ha : LowerLimit a a₀) (hb : LowerLimit b b₀) : Tendsto a atTop (𝓝 a₀) := by
  have hb0 : b₀ ≠ ∞ := fun h => hfin (by rw [← h₀, h, add_top])
  refine tendsto_order.2 ⟨fun x hx => ?_, fun c hc => ?_⟩
  · by_contra hn
    exact hx.not_ge (ha x ((not_eventually.1 hn).mono fun R hR => not_lt.1 hR))
  · by_contra hn
    have h1 : ∃ᶠ R in atTop, c ≤ a R := (not_eventually.1 hn).mono fun R hR => not_lt.1 hR
    have h2 : t₀ < c + b₀ := by
      rw [← h₀]
      exact ENNReal.add_lt_add_right hb0 hc
    obtain ⟨u, hu1, hu2⟩ := exists_between h2
    have h3 : b₀ ≤ u - c := by
      refine hb _ ((h1.and_eventually (ht.eventually_lt_const hu1)).mono ?_)
      rintro R ⟨hR, hR2⟩
      have hc' : c ≠ ∞ := (hR.trans_lt ((le_self_add.trans (h R).le).trans_lt
        (hR2.trans hu2 |>.trans_le le_top))).ne
      refine ENNReal.le_sub_of_add_le_right hc' ?_
      calc b R + c ≤ b R + a R := by gcongr
        _ = t R := by rw [add_comm, h]
        _ ≤ u := hR2.le
    have hcu : c ≤ u := by
      by_contra hcu
      rw [tsub_eq_zero_of_le (not_le.1 hcu).le] at h3
      obtain ⟨R, hR, hR2⟩ := (h1.and_eventually (ht.eventually_lt_const hu1)).exists
      exact hcu (hR.trans ((le_self_add.trans (h R).le).trans hR2.le))
    refine hu2.not_ge ?_
    calc c + b₀ ≤ c + (u - c) := by gcongr
      _ = u := add_tsub_cancel_of_le hcu

/-- The sum of `g` over the walls of the window. -/
def total (B : Set S10.Wall) (g : ST3.LoopCollection × S10.Wall → ℝ≥0∞) (S : WallSystem) : ℝ≥0∞ :=
  cnt S (B.indicator fun W => g (unmarked S, W))

theorem measurable_total {B : Set S10.Wall} (hB : MeasurableSet B)
    {g : ST3.LoopCollection × S10.Wall → ℝ≥0∞} (hg : Measurable g) : Measurable (total B g) :=
  measurable_cnt (measurable_obs hB hg)

/-- Sums of local observables are lower semicontinuous along the disks. -/
theorem total_lowerLimit (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (he : Enclosed Q) {B : Set S10.Wall} (hB : MeasurableSet B) {n : ℕ}
    (hBn : ∀ W ∈ B, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1))
    {g : ST3.LoopCollection × S10.Wall → ℝ≥0∞} (hgm : Measurable g) (hgl : LocalObs n g) :
    LowerLimit (fun R => ∫⁻ x, total B g x.2 ∂mixedDiskSamples p R) (∫⁻ x, total B g x.2 ∂Q) := by
  intro C hC
  have h1 (m : ℕ) (hm : n ≤ m) : ∫⁻ x, low n m B g x.2 ∂Q ≤ C :=
    local_lowerLimit hF hg hl m (measurable_low n m hB hgm)
      (fun S T hS hT h => low_congr hm hBn hgl hS hT h) C
      (hC.mono fun R hR => (lintegral_mono fun x : Fld (fieldBall R) × WallSystem =>
        low_le n m B g x.2).trans hR)
  have h2 : (fun x : WallSample => total B g x.2) =ᵐ[Q]
      fun x => liminf (fun m => low n m B g x.2) atTop := by
    filter_upwards [hg.valid, hg.avoids_pole, he] with x hv hp hx
    exact ((tendsto_const_nhds.congr' ((low_eventually (fun W hW => (hv.1 W hW).1) hp (hx (n + 1))
      B g).mono fun m hm => hm.symm)).liminf_eq).symm
  rw [lintegral_congr_ae h2]
  refine (lintegral_liminf_le fun m => (measurable_low n m hB hgm).comp measurable_snd).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop n] with m hm using h1 m hm

/-- The expected number of walls in a window converges. -/
theorem count_tendsto (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    {B : Set S10.Wall} (hB : DiskWindow p B) :
    Tendsto (fun R => ∫⁻ x, wallCounting x.2 B ∂mixedDiskSamples p R) atTop
      (𝓝 (∫⁻ x, wallCounting x.2 B ∂Q)) := by
  let := hg.probability
  have hpr (R : ℕ) := mixedDiskSamples_probability hF p R
  obtain ⟨n, hn⟩ := hB.bounded
  obtain ⟨C, hC, hmom⟩ := hB.moment
  have hNm : Measurable fun S : WallSystem => wallCounting S B :=
    (Measure.measurable_coe hB.measurable).comp measurable_wallCounting
  have hmin {X : Type} [MeasurableSpace X] (K : ℕ) :
      Measurable fun x : X × WallSystem => min (wallCounting x.2 B) (K : ℝ≥0∞) :=
    (hNm.comp measurable_snd).min measurable_const
  have hsq (R : ℕ) : Measurable fun x : Fld (fieldBall R) × WallSystem => wallCounting x.2 B ^ 2 :=
    (hNm.comp measurable_snd).pow_const 2
  have hloc : ∀ S T, ValidSystem p S → ValidSystem p T → Agree n S T →
      wallCounting S B = wallCounting T B := by
    intro S T hS hT h
    rw [← cnt_indicator S hB.measurable, ← cnt_indicator T hB.measurable]
    exact cnt_congr hS hT h (fun W hW => by
      rw [indicator_of_notMem fun hr => hW (hn W hr)]; exact ⟨rfl, rfl⟩) fun _ _ => rfl
  have hcut (K : ℕ) : Tendsto (fun R => ∫⁻ x, min (wallCounting x.2 B) K ∂mixedDiskSamples p R)
      atTop (𝓝 (∫⁻ x, min (wallCounting x.2 B) K ∂Q)) := by
    have hsum {X : Type} [MeasurableSpace X] (P : Measure (X × WallSystem)) [IsProbabilityMeasure P] :
        ∫⁻ x, min (wallCounting x.2 B) K ∂P + ∫⁻ x, (K - min (wallCounting x.2 B) K) ∂P = K := by
      rw [← lintegral_add_left (hmin K)]
      simp only [add_tsub_cancel_of_le (min_le_right _ _), lintegral_const, measure_univ, mul_one]
    exact tendsto_of_sum (fun R => hsum (mixedDiskSamples p R)) (hsum Q) tendsto_const_nhds
      (ENNReal.natCast_ne_top K)
      (local_lowerLimit hF hg hl n (h := fun S => min (wallCounting S B) K)
        (hNm.min measurable_const) fun S T hS hT h => by rw [hloc S T hS hT h])
      (local_lowerLimit hF hg hl n (h := fun S => K - min (wallCounting S B) K)
        (measurable_const.sub (hNm.min measurable_const))
        fun S T hS hT h => by rw [hloc S T hS hT h])
  refine tendsto_order.2 ⟨fun a ha => ?_, fun c hc => ?_⟩
  · by_contra hn'
    exact ha.not_ge (local_lowerLimit hF hg hl n hNm hloc a
      ((not_eventually.1 hn').mono fun R hR => not_lt.1 hR))
  · have hK : Tendsto (fun K : ℕ => ∫⁻ x, wallCounting x.2 B ∂Q + C / K) atTop
        (𝓝 (∫⁻ x, wallCounting x.2 B ∂Q + 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top
        (Or.inr hC.ne) |>.trans (by rw [ENNReal.div_top]))
    rw [add_zero] at hK
    obtain ⟨K, hKc, hK0⟩ := ((hK.eventually_lt_const hc).and (eventually_gt_atTop 0)).exists
    have hK0' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK0.ne'
    have h1 : ∫⁻ x, min (wallCounting x.2 B) K ∂Q + C / K < c :=
      (add_le_add_left (lintegral_mono fun x => min_le_left _ _) _).trans_lt hKc
    filter_upwards [((hcut K).add_const (C / K)).eventually_lt_const h1] with R hR
    refine lt_of_le_of_lt ?_ hR
    have h2 (a : ℝ≥0∞) : a ≤ min a K + a ^ 2 / K := by
      rcases le_total a K with h | h
      · rw [min_eq_left h]; exact le_self_add
      · refine le_add_left ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl hK0') (Or.inl (ENNReal.natCast_ne_top K)), pow_two]
        gcongr
    calc ∫⁻ x, wallCounting x.2 B ∂mixedDiskSamples p R
        ≤ ∫⁻ x, (min (wallCounting x.2 B) K + wallCounting x.2 B ^ 2 / K) ∂mixedDiskSamples p R :=
          lintegral_mono fun x => h2 _
      _ = ∫⁻ x, min (wallCounting x.2 B) K ∂mixedDiskSamples p R +
          (∫⁻ x, wallCounting x.2 B ^ 2 ∂mixedDiskSamples p R) / K := by
          rw [lintegral_add_left (hmin K)]
          simp only [div_eq_mul_inv]
          rw [lintegral_mul_const _ (hsq R)]
      _ ≤ _ := by gcongr; exact hmom R

end CriticalFK.P1243
