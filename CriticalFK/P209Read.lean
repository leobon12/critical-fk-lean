import CriticalFK.P209Fin
import CriticalFK.P205Level
import IGBlueprint.Lib.N28_3BankAlmostSure
import IGBlueprint.Lib.N29_7TerminalLimit

/-! P209: the constant mean of a free field on a window is read from the field, by countably many tests of
small variance chosen from the window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The tests in a list. -/
def tt (n : ℕ) : PlaneTest :=
  match (Encodable.decode n : Option (Finset (ℕ × ℕ) × ℕ × ℕ)) with
  | some x => τ x.1 x.2
  | none => 0

theorem exists_tt (F : Finset (ℕ × ℕ)) (j : ℕ × ℕ) : ∃ n, tt n = τ F j :=
  ⟨Encodable.encode (F, j), by unfold tt; rw [Encodable.encodek]⟩

/-- The `n`th test is good for `D` at the level `m`. -/
def Ok (D : Window) (m n : ℕ) : Prop := tsupport (tt n : ℂ → ℝ) ⊆ points D ∧ 1 / 2 ≤ mass (tt n) ∧
  greenCov (points D) (tt n) (tt n) ≤ (1 / 2 : ℝ) ^ m

/-- There are tests of small variance. -/
def Tame (D : Window) : Prop := ∀ m, ∃ n, Ok D m n

theorem measurableSet_ok (m n : ℕ) : MeasurableSet {D : Window | Ok D m n} := by
  have h1 : MeasurableSet {D : Window | tsupport (tt n : ℂ → ℝ) ⊆ points D} :=
    MoT.S05M2.meas_sub (tt n).hasCompactSupport.isCompact
  have h2 : Measurable fun D : Window => greenCov (points D) (tt n) (tt n) :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen) (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  exact h1.inter ((MeasurableSet.const _).inter (measurableSet_le h2 measurable_const))

theorem measurableSet_tame : MeasurableSet {D : Window | Tame D} := by
  have e : {D : Window | Tame D} = ⋂ m, ⋃ n, {D : Window | Ok D m n} := by
    ext D; simp [Tame]
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => measurableSet_ok m n

theorem pick_ex (m : ℕ) (D : Window) : ∃ n, Ok D m n ∨ ∀ k, ¬ Ok D m k := by
  by_cases h : ∃ n, Ok D m n
  · exact h.imp fun n hn => Or.inl hn
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

/-- The first good test. -/
def pick (m : ℕ) (D : Window) : ℕ := Nat.find (pick_ex m D)

theorem measurable_pick (m : ℕ) : Measurable (pick m) := by
  refine measurable_find (pick_ex m) fun k => (measurableSet_ok m k).union ?_
  have e : {D : Window | ∀ k, ¬ Ok D m k} = ⋂ k, {D : Window | Ok D m k}ᶜ := by ext D; simp
  show MeasurableSet {D : Window | ∀ k, ¬ Ok D m k}
  rw [e]
  exact MeasurableSet.iInter fun k => (measurableSet_ok m k).compl

theorem pick_ok {D : Window} (h : Tame D) (m : ℕ) : Ok D m (pick m D) :=
  (Nat.find_spec (pick_ex m D)).resolve_right fun hn => (h m).elim fun n h1 => hn n h1

variable {V : Window}

/-- `c` is the mean of `k` read on `D`. -/
def Reads (D : Window) (k : Fld V) (c : ℝ) : Prop :=
  Tendsto (fun m => k (asTest V (tt (pick m D))) / mass (tt (pick m D)) - c) atTop (𝓝 0)

theorem measurableSet_reads (V : Window) : MeasurableSet {x : (Window × Fld V) × ℝ | Reads x.1.1 x.1.2 x.2} := by
  refine measurableSet_tendsto (𝓝 0) fun m => ?_
  have h1 : Measurable fun y : Fld V × ℕ => y.1 (asTest V (tt y.2)) :=
    measurable_from_prod_countable_left fun n => measurable_distOn_apply (asTest V (tt n))
  have h2 : Measurable fun x : (Window × Fld V) × ℝ => pick m x.1.1 :=
    (measurable_pick m).comp (measurable_fst.comp measurable_fst)
  exact ((h1.comp ((measurable_snd.comp measurable_fst).prodMk h2)).div
    ((measurable_of_countable fun n : ℕ => mass (tt n)).comp h2)).sub measurable_snd

theorem reads_unique {D : Window} {k : Fld V} {c d : ℝ} (hc : Reads D k c) (hd : Reads D k d) : c = d := by
  have h := hd.sub hc
  simp only [sub_sub_sub_cancel_left, sub_zero] at h
  linarith [tendsto_nhds_unique h (tendsto_const_nhds (x := c - d))]

theorem asTest_top (φ : PlaneTest) : asTest ⊤ φ = φ := Lib.N2_3.asTest_self (U := ⊤) φ

theorem reads_shift {D : Window} (hD : Tame D) {k k' : PlaneField} {c κ : ℝ}
    (h : ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ points D → k' φ = k φ + κ * mass φ) (hc : Reads D k c) :
    Reads D k' (c + κ) := by
  refine hc.congr fun m => ?_
  have h1 := pick_ok hD m
  have h2 : mass (tt (pick m D)) ≠ 0 := by have := h1.2.1; intro h0; rw [h0] at this; norm_num at this
  simp only [asTest_top]
  rw [h _ h1.1, add_div, mul_div_cancel_right₀ _ h2]
  ring

theorem restrict_read {D : Window} (hDV : D ≤ V) (hT : Tame D) (k : PlaneField) (c : ℝ) :
    Reads D (restrictField V k) c ↔ Reads D k c := by
  unfold Reads
  refine iff_of_eq (congrArg (fun g => Tendsto g atTop (𝓝 0)) (funext fun m => ?_))
  have h : restrictField V k (asTest V (tt (pick m D))) = k (tt (pick m D)) := by
    let φ' : Test V := ⟨tt (pick m D), (tt (pick m D)).contDiff, (tt (pick m D)).hasCompactSupport,
      (pick_ok hT m).1.trans hDV⟩
    have e : asTest V (tt (pick m D)) = φ' := Lib.N2_3.asTest_self (U := V) φ'
    rw [e, Lib.N2_3R.restrictField_apply le_top]
    exact congrArg k (asTest_top _)
  rw [h, asTest_top]

/-- **The mean of the free field is read.** -/
theorem reads_ae {D : Window} (hDV : D ≤ V) (hD : ZBAdmissible D) (hT : Tame D) {c : ℝ} {Q : Measure (Fld V)}
    (hQ : Q.map (restrictField D) = gffLaw D fun _ => c) : ∀ᵐ k ∂Q, Reads D k c := by
  have h0 : ∀ m, ∃ ψ : Test D, ∀ z, ψ z = (mass (tt (pick m D)))⁻¹ * tt (pick m D) z := fun m =>
    ⟨(mass (tt (pick m D)))⁻¹ • (⟨tt (pick m D), (tt (pick m D)).contDiff, (tt (pick m D)).hasCompactSupport,
      (pick_ok hT m).1⟩ : Test D), fun z => rfl⟩
  choose ψ hψ using h0
  have hpos : ∀ m, 1 / 2 ≤ mass (tt (pick m D)) := fun m => (pick_ok hT m).2.1
  have hne : ∀ m, mass (tt (pick m D)) ≠ 0 := fun m h => by have := hpos m; rw [h] at this; norm_num at this
  have hg : GFF (gffLaw D fun _ => c) id fun _ => c := Lib.N25_2.gff_gffLaw hD (locInt_const _ _)
  have h1 := Lib.N28_3.ae_centered_gff_geometric hg ψ 4 (by norm_num) (Eventually.of_forall fun m => by
    have e : (ψ m : ℂ → ℝ) = fun z => (mass (tt (pick m D)))⁻¹ * tt (pick m D) z := funext (hψ m)
    rw [e]
    have e2 : greenCov (points D) (fun z => (mass (tt (pick m D)))⁻¹ * tt (pick m D) z)
        (fun z => (mass (tt (pick m D)))⁻¹ * tt (pick m D) z) =
        (mass (tt (pick m D)))⁻¹ ^ 2 * greenCov (points D) (tt (pick m D)) (tt (pick m D)) :=
      Lib.N29_7.Limit.zeroGFFTestCov_smul_any _ _ _
    rw [e2]
    have h3 : (mass (tt (pick m D)))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hpos m]) two_pos]; linarith [hpos m]
    have h4 : 0 ≤ (mass (tt (pick m D)))⁻¹ := inv_nonneg.2 (by linarith [hpos m])
    have h5 : (mass (tt (pick m D)))⁻¹ ^ 2 ≤ 4 := by nlinarith
    calc _ ≤ (mass (tt (pick m D)))⁻¹ ^ 2 * (1 / 2) ^ m := mul_le_mul_of_nonneg_left (pick_ok hT m).2.2 (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity))
  rw [← hQ] at h1
  filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField hDV).aemeasurable h1] with k hk
  refine hk.congr fun m => ?_
  have h2 : restrictField D k (ψ m) = k (asTest V (tt (pick m D))) / mass (tt (pick m D)) := by
    rw [Lib.N25_2.restrictField_eq hDV]
    show k (testIncl D V (ψ m)) = _
    let φ' : Test V := ⟨tt (pick m D), (tt (pick m D)).contDiff, (tt (pick m D)).hasCompactSupport,
      (pick_ok hT m).1.trans hDV⟩
    have e0 : asTest V (tt (pick m D)) = φ' := Lib.N2_3.asTest_self (U := V) φ'
    have e : testIncl D V (ψ m) = (mass (tt (pick m D)))⁻¹ • φ' := TestFunction.ext fun z => by
      rw [coe_testIncl hDV, hψ]; rfl
    rw [e0, e, map_smul, smul_eq_mul, div_eq_inv_mul]
  have h3 : ∫ z, c * ψ m z = c := by
    simp only [hψ]
    rw [integral_const_mul, integral_const_mul]
    show c * ((mass (tt (pick m D)))⁻¹ * mass (tt (pick m D))) = c
    rw [inv_mul_cancel₀ (hne m), mul_one]
  show restrictField D k (ψ m) - ∫ z, c * ψ m z = _
  rw [h2, h3]

/-- One wall with its prescription and its traces. -/
theorem tame_of {W : Wall} (hW : W.Valid) {Q : Measure PlaneField} (hQ : Fits W Q) (s : Side)
    (ht : ∀ᵐ k ∂Q, AngularTrace k (sideChart W s) (W.datum s))
    (hQs : Q.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) fun _ => W.datum s) :
    Tame (sideWindow W s) := by
  have := hQ.prob
  set D := sideWindow W s with hDdef
  have hD : ZBAdmissible D := sideWindow_adm hW s
  obtain ⟨ψ, h1, h2⟩ := P205.exists_angular
  have hf := (P205.sideChart_spec hW s).1
  let I := ∫ t, ψ t
  let φ : ℕ → PlaneTest := fun n => I⁻¹ • transportedSleeve ⊤ (sideChart W s) 0 n ψ
  have hm : ∀ᶠ n in atTop, mass (φ n) = 1 := by
    filter_upwards [P205.mass_sleeve hf 0 h1] with n hn
    have e : mass (φ n) = I⁻¹ * mass (transportedSleeve ⊤ (sideChart W s) 0 n ψ) := by
      unfold mass; rw [← integral_const_mul]; rfl
    rw [e, hn, inv_mul_cancel₀ h2]
  have hs : ∀ᶠ n in atTop, tsupport (φ n : ℂ → ℝ) ⊆ points D := by
    filter_upwards [P205.transported hf 0 h1] with n hn
    refine subset_trans (closure_mono ?_) (hn.1.trans (points_sideWindow hW s).symm.subset)
    intro z hz hz'
    exact hz (by show I⁻¹ * _ = 0; rw [hz', mul_zero])
  have hchar : ∀ᶠ n in atTop, ∫ k, cis (k (φ n)) ∂Q = charGaussian (W.datum s) (greenCov (points D) (φ n) (φ n)) := by
    filter_upwards [hm, hs] with n hn hn'
    let φD : Test D := ⟨φ n, (φ n).contDiff, (φ n).hasCompactSupport, hn'⟩
    have hc : Measurable fun h : Fld D => cis (h φD) := Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φD)
    have h3 : ∫ h : Fld D, cis (h φD) ∂gffLaw D (fun _ => W.datum s) = _ :=
      Lib.N26_1Fin.gff_char hD (Lib.N25_2.gff_gffLaw hD (locInt_const (W.datum s) (points D))) φD
    rw [← hQs, integral_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable
      hc.aestronglyMeasurable] at h3
    have e1 : ∀ k : PlaneField, restrictField D k φD = k (φ n) := fun k => by
      rw [Lib.N25_2.restrictField_eq le_top]
      show k (testIncl D ⊤ φD) = _
      exact congrArg k (TestFunction.ext fun z => by rw [coe_testIncl le_top]; rfl)
    simp only [e1] at h3
    rw [h3, integral_const_mul]
    show charGaussian (W.datum s * mass (φ n)) _ = _
    rw [hn, mul_one]; rfl
  have hlim : Tendsto (fun n => ∫ k, cis (k (φ n)) ∂Q) atTop (𝓝 (∫ _, cis (W.datum s) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le) ?_
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    · filter_upwards [ht] with k hk
      refine (Lib.N27_1Fin.cis_cont.tendsto _).comp ?_
      have h3 := (hk 0 ψ h1).const_mul I⁻¹
      have e : I⁻¹ * (W.datum s * ∫ t, ψ t) = W.datum s := by
        rw [mul_comm (W.datum s), ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      rw [e] at h3
      exact h3.congr fun n => (map_smul k I⁻¹ _).symm
  have h4 : Tendsto (fun n => Real.exp (-(greenCov (points D) (φ n) (φ n)) / 2)) atTop (𝓝 1) := by
    have h5 := hlim.norm
    rw [integral_const, probReal_univ, one_smul, Lib.N27_1Fin.norm_cis_one] at h5
    refine h5.congr' ?_
    filter_upwards [hchar] with n hn
    rw [hn, Lib.N21_2.norm_charGaussian]
  have h6 : Tendsto (fun n => greenCov (points D) (φ n) (φ n)) atTop (𝓝 0) := by
    have h7 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h4).const_mul (-2)
    simp only [Function.comp_def, Real.log_exp, Real.log_one, mul_zero] at h7
    exact h7.congr fun n => by ring
  intro m
  obtain ⟨n, a, b, c⟩ := (hm.and (hs.and (h6.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ m by positivity)))).exists
  obtain ⟨F, j, a1, -, a3, a4⟩ := exists_approx hW s (φ n) b
  obtain ⟨i, i1, i2⟩ := ((a3.eventually_const_lt (show (1 / 2 : ℝ) < mass (φ n) by rw [a]; norm_num)).and
    (a4.eventually_lt_const c)).exists
  obtain ⟨l, hl⟩ := exists_tt F (j i)
  exact ⟨l, by rw [hl]; exact a1 i, by rw [hl]; exact i1.le, by rw [hl]; exact i2.le⟩

/-- **The sides of almost every wall are read.** -/
theorem ae_tame (ha : U6_1a) (hb : U6_1b) (p : Bool) : ∀ᵐ x ∂cam p, ∀ s, Tame (sideWindow x.2 s) := by
  refine ae_cam_of hb p fun E hE hfin => ?_
  have := jl_finite hfin
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : ∀ᵐ y ∂jl p E, ∀ s, AngularTrace y.2 (sideChart y.1 s) (y.1.datum s) :=
    ae_map_aem (aem_pair hb p).restrict (ae_restrict_of_ae ((hb p).1.2.2.2.2.2.2.1.mono fun _ h => h.2))
  rw [← lk_joint p E] at h1
  refine ae_of_fst hb (R := fun W => ∀ s, Tame (sideWindow W s)) ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, ae_fits ha hb p hE hfin, side_law hb p hE hfin .left,
    side_law hb p hE hfin .right] with W a b c d s
  refine tame_of b.valid b s (a.mono fun _ h => h s) ?_
  cases s; exacts [c.2, d.2]

end CriticalFK.P209
