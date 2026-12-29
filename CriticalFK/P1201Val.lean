import CriticalFK.P1140Plan
import CriticalFK.P1139Bdry
import CriticalFK.P1165Split
import CriticalFK.P202SideSmall
import CriticalFK.P209SideId

/-! P1201: the relabelled layer, the two parts of a test, and the value given the wall and the layer. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl zeroGFFTestCov_indicator)
open LQGMetric.MarkovZB QuantumZipper QuantumZipper.GermZeroOne
open scoped ENNReal Classical
namespace CriticalFK.P1201
open S10 P202

/-- The same closed set; the label at every rational point is the label of its cell. -/
def relab (V : Window) (A : Layer) : Layer := ⟨A.closed, fun n => layerMean V A (rationalPoint n)⟩

theorem layerMean_relab (V : Window) (A : Layer) (z : ℂ) :
    layerMean V (relab V A) z = layerMean V A z := by
  rw [P201.layerMean_eq, P201.layerMean_eq]
  have e : P201.off V (relab V A) = P201.off V A := rfl
  rw [e]
  split_ifs with h
  · have h1 := P201.mem_cel.1 (P201.mem_cel_ix h)
    have hi := (P201.exists_idx h)
    show layerMean V A (rationalPoint (P201.ix (P201.off V A) z)) = _
    obtain ⟨n, hn, hz⟩ := hi
    have hx : P201.ix (P201.off V A) z = n := (P201.mem_cel.1 (by
      have : z ∈ P201.cel (P201.off V A) n := by rw [P201.cel_idx hn]; exact hz
      exact this)).2.1
    rw [hx, P201.layerMean_eq, ite_eq_left hn.1]
    congr 1
    have : rationalPoint n ∈ P201.cel (P201.off V A) n := by
      rw [P201.cel_idx hn]; exact P201.self_cmp hn.1
    exact (P201.mem_cel.1 this).2.1
  · rfl

theorem measurable_relab {X : Type} [MeasurableSpace X] {V : X → Window} {A : X → Layer}
    (hV : Measurable V) (hA : Measurable A) : Measurable fun x => relab (V x) (A x) := by
  refine P201.meas_layer (fun n => hA (P201.meas_hit (P201.bl n).isOpen)) fun n => ?_
  have h1 : Measurable fun x => (((V x, A x), rationalPoint n) : (Window × Layer) × ℂ) :=
    (hV.prodMk hA).prodMk measurable_const
  have h2 := P201.meas_layerMean
  generalize hg : (fun q : (Window × Layer) × ℂ => layerMean q.1.1 q.1.2 q.2) = g at h2
  have e : (fun x => (relab (V x) (A x)).label n) = fun x => g ((V x, A x), rationalPoint n) := by
    rw [← hg]; rfl
  rw [e]
  exact h2.comp h1

theorem carpet_eq {x : PalmSample} {t : Side} (h : P1140.InnerGood x t) :
    P1086.carpetLayer x t = relab (sideWindow x.2 t) (sideLayer x t) := by
  have h1 : (P1086.carpetLayer x t).closed = (sideLayer x t).closed :=
    TopologicalSpace.Closeds.ext h.trace
  have h2 : (P1086.carpetLayer x t).label = fun n =>
      layerMean (sideWindow x.2 t) (sideLayer x t) (rationalPoint n) := funext h.label
  unfold relab
  rw [← h1, ← h2]

/-- The variance only sees the values in the open set. -/
theorem green_congr (W : Window) {f g : ℂ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (h : ∀ z ∈ points W, f z = g z) :
    greenCov (points W) f f = greenCov (points W) g g := by
  have e : (W : Set ℂ).indicator f = (W : Set ℂ).indicator g := indicator_congr h
  have h1 := zeroGFFTestCov_indicator W hf hfc hf hfc
  have h2 := zeroGFFTestCov_indicator W hg hgc hg hgc
  rw [e] at h1
  exact h1.symm.trans h2

/-- A test supported in two disjoint windows is the sum of its two parts. -/
theorem split {V V' : Window} (hd : Disjoint (points V) (points V')) (φ : PlaneTest)
    (h : tsupport (φ : ℂ → ℝ) ⊆ points V ∪ points V') :
    ∃ (a : Test V) (b : Test V'), (a : ℂ → ℝ) = (points V).indicator φ ∧
      (b : ℂ → ℝ) = (points V').indicator φ ∧ φ = testIncl V ⊤ a + testIncl V' ⊤ b := by
  have hz : (φ : ℂ → ℝ) ∈ zeroSpace (points V ∪ points V') := ⟨φ.contDiff, φ.hasCompactSupport, h⟩
  obtain ⟨h1, h2, h3, -⟩ := P201.zs_split V.isOpen V'.isOpen hd hz
  refine ⟨⟨_, h1.1, h1.2.1, h1.2.2⟩, ⟨_, h2.1, h2.2.1, h2.2.2⟩, rfl, rfl, ?_⟩
  refine TestFunction.ext fun z => ?_
  have h4 := congrFun h3 z
  show φ z = testIncl V ⊤ _ z + testIncl V' ⊤ _ z
  rw [coe_testIncl le_top, coe_testIncl le_top]
  exact h4

/-- The value given the wall and the layer of side `t`. -/
def val (t : Side) (φ : PlaneTest) (q : Wall × Layer) : ℂ :=
  charGaussian ((∫ z, layerMean (sw t q.1) q.2 z * φ z) +
      q.1.datum t.opp * ∫ z in points (sw t.opp q.1), φ z)
    (greenCov (points (P201.off (sw t q.1) q.2)) φ φ + greenCov (points (sw t.opp q.1)) φ φ)

theorem measurable_val (t : Side) (φ : PlaneTest) : Measurable (val t φ) := by
  have h1 : Measurable fun q : Wall × Layer => (sw t q.1, q.2) :=
    ((measurable_sw t).comp measurable_fst).prodMk measurable_snd
  have h2 : StronglyMeasurable fun q : (Wall × Layer) × ℂ => layerMean (sw t q.1.1) q.1.2 q.2 * φ q.2 :=
    ((P201.meas_layerMean.comp ((h1.comp measurable_fst).prodMk measurable_snd)).mul
      (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  have h4 : Measurable fun O : Window => greenCov (points O) φ φ :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen) (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  have h5 : StronglyMeasurable fun q : Window × ℂ => (points q.1).indicator (φ : ℂ → ℝ) q.2 := by
    have : Measurable fun q : Window × ℂ => if q.2 ∈ points q.1 then φ q.2 else 0 :=
      Measurable.ite P201.meas_mem2 (φ.continuous.measurable.comp measurable_snd) measurable_const
    exact this.stronglyMeasurable
  have h6 : Measurable fun V : Window => ∫ z in points V, φ z := by
    have h7 := (StronglyMeasurable.integral_prod_right
      (f := fun (V : Window) (z : ℂ) => (points V).indicator (φ : ℂ → ℝ) z) (ν := volume) h5).measurable
    have e : (fun V : Window => ∫ z in points V, φ z) =
        fun V : Window => ∫ z, (points V).indicator (φ : ℂ → ℝ) z :=
      funext fun V => (integral_indicator V.isOpen.measurableSet).symm
    rw [e]; exact h7
  have h8 : Measurable fun q : Wall × Layer => sw t.opp q.1 := (measurable_sw _).comp measurable_fst
  exact P209.cont_char.measurable.comp
    (((h2.integral_prod_right (ν := volume)).measurable.add
      (((measurable_datum _).comp measurable_fst).mul (h6.comp h8))).prodMk
      ((h4.comp (P201.meas_off.comp h1)).add (h4.comp h8)))

/-- The law of the two restrictions, side `t` first. -/
theorem pair_side {W : Wall} (hW : W.Valid) {μ : Measure PlaneField}
    (h : μ.map (fun h => (restrictField (sideWindow W .left) h, restrictField (sideWindow W .right) h)) =
      (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
        (gffLaw (sideWindow W .right) (fun _ => W.datum .right))) (t : Side) :
    μ.map (fun h => (restrictField (sideWindow W t) h, restrictField (sideWindow W t.opp) h)) =
      (gffLaw (sideWindow W t) (fun _ => W.datum t)).prod
        (gffLaw (sideWindow W t.opp) (fun _ => W.datum t.opp)) := by
  cases t
  · exact h
  have hr (t : Side) : Measurable (restrictField (sideWindow W t) : PlaneField → _) :=
    Lib.N2_3R.measurable_restrictField le_top
  have := isProbability_gff (P209.sideWindow_adm hW .left) (W.datum .left)
  have := isProbability_gff (P209.sideWindow_adm hW .right) (W.datum .right)
  have h1 := congrArg (Measure.map Prod.swap) h
  rw [Measure.map_map measurable_swap ((hr .left).prodMk (hr .right)), Measure.prod_swap] at h1
  exact h1

theorem disj_side {W : Wall} (hW : W.Valid) (t : Side) :
    Disjoint (points (sideWindow W t)) (points (sideWindow W t.opp)) := by
  cases t
  · exact P1165.sideWindow_disjoint hW
  · exact (P1165.sideWindow_disjoint hW).symm

/-- The parts of the value. -/
theorem val_eq {W : Wall} (hW : W.Valid) (t : Side) (A : Layer) (φ : PlaneTest)
    {a : Test (sideWindow W t)} {b : Test (sideWindow W t.opp)}
    (ha : (a : ℂ → ℝ) = (points (sideWindow W t)).indicator φ)
    (hb : (b : ℂ → ℝ) = (points (sideWindow W t.opp)).indicator φ) :
    val t φ (W, relab (sideWindow W t) A) =
      charGaussian (∫ z, layerMean (sideWindow W t) A z * a z)
          (greenCov (points (sideWindow W t) \ A.trace) a a) *
        charGaussian (W.datum t.opp * ∫ z, b z) (greenCov (points (sideWindow W t.opp)) b b) := by
  unfold val
  simp only [sw_eq hW]
  rw [← P1112.charGaussian_add]
  congr 2
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show layerMean _ (relab _ A) z * φ z = layerMean _ A z * a z
    rw [layerMean_relab, ha]
    by_cases hz : z ∈ points (sideWindow W t)
    · rw [indicator_of_mem hz]
    · have : layerMean (sideWindow W t) A z = 0 := by
        rw [P201.layerMean_eq, ite_eq_right fun h => hz (P201.off_le _ _ h)]
      rw [this, zero_mul, zero_mul]
  · rw [hb]
    exact congrArg _ (integral_indicator (sideWindow W t.opp).isOpen.measurableSet).symm
  · refine green_congr (P201.off (sideWindow W t) A) φ.continuous φ.hasCompactSupport a.continuous
      a.hasCompactSupport fun z hz => ?_
    rw [ha]
    exact (indicator_of_mem (show z ∈ points (sideWindow W t) from P201.off_le _ _ hz) _).symm
  · refine green_congr _ φ.continuous φ.hasCompactSupport b.continuous b.hasCompactSupport fun z hz => ?_
    rw [hb, indicator_of_mem hz]

theorem norm_val_le {W : Wall} (hW : W.Valid) {t : Side} (A : Layer) {φ : PlaneTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W t) ∪ points (sideWindow W t.opp)) :
    ‖val t φ (W, relab (sideWindow W t) A)‖ ≤ 1 := by
  obtain ⟨a, b, ha, hb, -⟩ := split (disj_side hW t) φ hφ
  rw [val_eq hW t A φ ha hb, norm_mul]
  have h1 := norm_charGaussian_le (∫ z, layerMean (sideWindow W t) A z * a z)
    (P201.Adm.gv_nonneg (P209.sideWindow_adm hW t) (P201.off_le _ A) a)
  have h2 := norm_charGaussian_le (W.datum t.opp * ∫ z, b z)
    (P201.Adm.gv_nonneg (P209.sideWindow_adm hW t.opp) le_rfl b)
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (one_mul _).le

/-- The carpet layer of side `t` as a function of the wall and the lift. -/
def G (t : Side) (x : Wall × PlaneField) : Layer := relab (sw t x.1) (lay t x)

theorem measurable_G (hF : S43.U6_1a) (t : Side) : Measurable (G t) :=
  measurable_relab ((measurable_sw t).comp measurable_fst) ((measurable_firstLayer hF.1 ⊤).comp
    (((measurable_sw t).comp measurable_fst).prodMk
      (((measurable_datum t).comp measurable_fst).prodMk measurable_snd)))

end CriticalFK.P1201
