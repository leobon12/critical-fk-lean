import CriticalFK.P288Sample
import IGBlueprint.Lib.ExtMillerWuWien
import IGBlueprint.Lib.BesselHit

/-! P288, 17: almost every path of states is good; the Brownian motion as a function of the path. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal

namespace CriticalFK.P288

open IGBlueprint IGBlueprint.Lib Geo Ito InteractingSLE
open IGBlueprint.Lib.N7_2Fin (PS toPS stgOf crv)

variable {k ρ : ℝ}

instance side_countable : Countable Side := by
  refine Function.Injective.countable (f := fun s : Side => match s with | .left => 0 | .right => 1) (β := ℕ) ?_
  intro a b hab; cases a <;> cases b <;> simp_all

/-- The denominator of the equation of the force point. -/
def dn (f : Sm) (s : Side) (u : ℝ≥0) : ℝ := (sg f).V s 0 u - (sg f).W u

theorem cont_dn (f : Sm) (s : Side) : Continuous (dn f s) := (cont_V f s).sub (cont_W f)

theorem meas_dn (s : Side) (u : ℝ≥0) : Measurable fun f => dn f s u := ((upto u).mV s u le_rfl).sub ((upto u).mW u le_rfl)

/-- The equations, tested at countably many times. -/
def EqS : Set Sm := {f | ∀ s i, 0 ≤ s.sign * dn f s (denseSeq ℝ≥0 i)} ∩ ({f | ∀ s, ∀ n : ℕ, ∫⁻ u in Ioc (0 : ℝ) n, ‖2 / dn f s u.toNNReal‖ₑ < ⊤} ∩
  ({f | ∀ s i, (sg f).V s 0 (denseSeq ℝ≥0 i) = ∫ u in (0 : ℝ)..(denseSeq ℝ≥0 i), 2 / dn f s u.toNNReal} ∩
  {f | ∀ s, ∫⁻ u in Ioi (0 : ℝ), indicator {(0 : ℝ)} (fun _ => (1 : ℝ≥0∞)) (dn f s u.toNNReal) = 0}))

theorem meas_EqS : MeasurableSet EqS := by
  have hj : ∀ s, Measurable fun p : ℝ × Sm => dn p.2 s p.1.toNNReal := fun s =>
    measurable_uncurry_of_continuous_of_measurable (u := fun (x : ℝ) f => dn f s x.toNNReal) (fun f => (cont_dn f s).comp continuous_real_toNNReal) fun x => meas_dn s _
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · simp only [setOf_forall]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun i => measurableSet_le measurable_const ((meas_dn s _).const_mul _)
  · simp only [setOf_forall]
    refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun n => measurableSet_lt ?_ measurable_const
    exact ((hj s).const_div 2).enorm.lintegral_prod_left'
  · simp only [setOf_forall]
    refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun i => measurableSet_eq_fun ((upto _).mV s _ le_rfl) ?_
    exact meas_int (g := fun u f => dn f s u) (fun f => cont_dn f s) (meas_dn s) (φ := fun x => 2 / x) (by fun_prop) 0 _ (NNReal.coe_nonneg _)
  · simp only [setOf_forall]
    refine MeasurableSet.iInter fun s => measurableSet_eq_fun ?_ measurable_const
    exact ((measurable_const.indicator (measurableSet_singleton _)).comp (hj s)).lintegral_prod_left'

theorem EqS.sgn {f : Sm} (h : f ∈ EqS) (s : Side) (t : ℝ≥0) : 0 ≤ s.sign * dn f s t := by
  have hc : IsClosed {t | 0 ≤ s.sign * dn f s t} := isClosed_le continuous_const (continuous_const.mul (cont_dn f s))
  have h1 : closure (range (denseSeq ℝ≥0)) ⊆ {t | 0 ≤ s.sign * dn f s t} := closure_minimal (by rintro _ ⟨i, rfl⟩; exact h.1 s i) hc
  exact h1 (denseRange_denseSeq ℝ≥0 t)

theorem EqS.int {f : Sm} (h : f ∈ EqS) (s : Side) (x y : ℝ) : IntervalIntegrable (fun u : ℝ => 2 / dn f s u.toNNReal) volume x y := by
  have hm : Measurable fun u : ℝ => 2 / dn f s u.toNNReal := ((cont_dn f s).comp continuous_real_toNNReal).measurable.const_div 2
  have key : ∀ x : ℝ, IntervalIntegrable (fun u : ℝ => 2 / dn f s u.toNNReal) volume 0 x := fun x => by
    rcases le_total 0 x with hx | hx
    · obtain ⟨n, hn⟩ := exists_nat_ge x
      have h1 : IntervalIntegrable (fun u : ℝ => 2 / dn f s u.toNNReal) volume 0 n := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)]
        exact ⟨hm.aestronglyMeasurable, h.2.1 s n⟩
      exact h1.mono_set (by rw [uIcc_of_le hx, uIcc_of_le (Nat.cast_nonneg n)]; exact Icc_subset_Icc le_rfl hn)
    · refine (intervalIntegrable_const (c := 2 / dn f s 0)).congr fun u hu => ?_
      rw [uIoc_of_ge hx] at hu
      show 2 / dn f s 0 = 2 / dn f s u.toNNReal
      rw [Real.toNNReal_of_nonpos hu.2]
  exact (key x).symm.trans (key y)

theorem EqS.eqV {f : Sm} (h : f ∈ EqS) (s : Side) (t : ℝ≥0) : (sg f).V s 0 t = ∫ u in (0 : ℝ)..t, 2 / dn f s u.toNNReal := by
  have h1 : Continuous fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, 2 / dn f s u.toNNReal :=
    (intervalIntegral.continuous_primitive (EqS.int h s) 0).comp NNReal.continuous_coe
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer (cont_V f s) h1 (funext fun i => h.2.2.1 s i)) t

theorem EqS.pos {f : Sm} (h : f ∈ EqS) (s : Side) : ∀ᵐ u : ℝ, 0 < u → 0 < gap (sg f) s u.toNNReal := by
  have hm : Measurable fun u : ℝ => indicator {(0 : ℝ)} (fun _ => (1 : ℝ≥0∞)) (dn f s u.toNNReal) :=
    (measurable_const.indicator (measurableSet_singleton _)).comp ((cont_dn f s).comp continuous_real_toNNReal).measurable
  have h1 := (lintegral_eq_zero_iff hm).1 (h.2.2.2 s)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 h1] with u hu hu0
  refine lt_of_le_of_ne (EqS.sgn h s _) fun e => ?_
  have h2 : dn f s u.toNNReal = 0 := by
    rcases mul_eq_zero.1 e.symm with h3 | h3
    · exact absurd h3 fun e => by simpa [e] using sign_sq s
    · exact h3
  have h3 := hu hu0
  simp [h2] at h3

/-- A point with rational coordinates. -/
def qq (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

/-- What holds for almost every path. -/
structure Ok (ρ : ℝ) (f : Sm) : Prop where
  eqs : Eqs ρ ρ (sg f)
  pt : ∀ q : ℚ × ℚ, 0 < q.2 → ∃ p w, InP (sg f) p (qq q) w
  path : (sg f).path = crv f
  pos : ∀ s, ∀ᵐ u : ℝ, 0 < u → 0 < gap (sg f) s u.toNNReal

theorem law_sg (hk : ordinary k) (hρ : -2 < ρ) : (law k ρ).map sg = stageLaw k (.adjacent ρ ρ) := by
  unfold law
  rw [Measure.map_map (show Measurable sg from N7_2Fin.measurable_stgOf) meas_pr]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [N7_2Fin.ae_facts hk (N5_2.ready_of_legal (adj_legal hρ))] with a ⟨hf, hg, _, hp, _, hl⟩
  exact N7_2Fin.stgOf_toPS (u := .adjacent ρ ρ) hf hg hp (hl (adj_legal hρ))

theorem ae_sg (hk : ordinary k) (hρ : -2 < ρ) {Q : Stage → Prop} (h : ∀ᵐ a ∂stageLaw k (.adjacent ρ ρ), Q a) : ∀ᵐ f ∂law k ρ, Q (sg f) := by
  rw [← law_sg hk hρ] at h
  exact ae_of_ae_map (show Measurable sg from N7_2Fin.measurable_stgOf).aemeasurable h

theorem crv_eq {f : Sm} (h : (sg f).toDrive.frozen (.adjacent ρ ρ) ∧ (sg f).generated ∧ (sg f).W 0 = 0 ∧ (sg f).life = ⊤) : (sg f).path = crv f := by
  have e : toPS 1 1 (sg f).toDrive = f := N7_2Fin.toPS_drvOf f
  have hc := N7_2Fin.crv_toPS (nL := 1) (nR := 1) h.2.1 ⟨h.1.1, h.1.2.1⟩ h.2.2.1 h.2.2.2
  rw [e] at hc
  exact hc.symm

theorem ae_EqS (hk : ordinary k) (hρ : -2 < ρ) : ∀ᵐ f ∂law k ρ, f ∈ EqS := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, X, hP, hXm, hX, H⟩ := exists_smp hk hρ
  rw [law_eq hXm hX]
  have hΨ : Measurable fun ω => (toPS 1 1 (X ω).toDrive : Sm) := meas_pr.comp hXm
  refine (ae_map_iff (p := fun f => f ∈ EqS) hΨ.aemeasurable meas_EqS).2 ?_
  refine .of_forall fun ω => ?_
  have h := H.eqs ω
  have e := H.sg_eq ω
  have ed : ∀ s u, dn (toPS 1 1 (X ω).toDrive) s u = (X ω).V s 0 u - (X ω).W u := fun s u => by unfold dn; rw [e]
  refine ⟨fun s i => by rw [ed]; exact h.sgn s _, fun s n => ?_, fun s i => ?_, fun s => ?_⟩
  · have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).1 (h.int s n (Nat.cast_nonneg n))
    simp only [ed]
    exact h1.2
  · simp only [ed]
    show (sg (toPS 1 1 (X ω).toDrive)).V s 0 _ = _
    rw [e]
    exact h.eqV s _
  · simp only [ed]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_of_ae (H.pos_ae ω s), ae_restrict_mem measurableSet_Ioi] with u hu hu0
    refine indicator_of_notMem (fun h0 => ?_) _
    have h1 := hu hu0
    rw [gap, show (X ω).V s 0 u.toNNReal - (X ω).W u.toNNReal = 0 from h0, mul_zero] at h1
    exact lt_irrefl _ h1

/-- **Almost every path is good.** -/
theorem ae_ok (hk : ordinary k) (hρ : -2 < ρ) : ∀ᵐ f ∂law k ρ, Ok ρ f := by
  have hl := adj_legal hρ
  have h1 := ae_sg hk hρ (N7_2Fin.ae_facts hk (N5_2.ready_of_legal hl))
  have h2 : ∀ q : ℚ × ℚ, 0 < q.2 → ∀ᵐ f ∂law k ρ, pt (qq q) ∉ (sg f).path.trace := fun q hq => by
    refine ae_sg hk hρ (Q := fun a => pt (qq q) ∉ a.path.trace) ?_
    have h3 := N35_4FinCho.ae_notMem_chordal hk.1 (by linarith [hk.2]) hl.1 (z := qq q) (show (q.2 : ℝ) ≠ 0 from by exact_mod_cast hq.ne')
    exact ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hl.1) h3
  have h2' : ∀ᵐ f ∂law k ρ, ∀ q : ℚ × ℚ, 0 < q.2 → pt (qq q) ∉ (sg f).path.trace :=
    ae_all_iff.2 fun q => by
      by_cases hq : 0 < q.2
      · exact (h2 q hq).mono fun f hf _ => hf
      · exact .of_forall fun f hf => absurd hf hq
  filter_upwards [h1, h2', ae_EqS hk hρ] with f ⟨hf, hg, hs, h0, ht, hlf⟩ h4 h5
  have hR : Reg ρ ρ (sg f) := ⟨hg, hs, hlf hl, hf.1, h0, ht, fun s => cont_V f s, fun s t => EqS.sgn h5 s t⟩
  refine ⟨⟨hR, fun s t _ => EqS.int h5 s 0 t, fun s t => EqS.eqV h5 s t⟩, fun q hq => exists_inP hR ?_ (h4 q hq), crv_eq ⟨hf, hg, h0, hlf hl⟩, fun s => EqS.pos h5 s⟩
  show (0 : ℝ) < (q.2 : ℝ)
  exact_mod_cast hq

/-- The law of the curve. -/
theorem chordal_eq (hk : ordinary k) (hρ : -2 < ρ) : chordal k (.adjacent ρ ρ) = (law k ρ).map crv := by
  show (stageLaw k (.adjacent ρ ρ)).map Stage.path = _
  rw [← law_sg hk hρ, AEMeasurable.map_map_of_aemeasurable (by
    rw [law_sg hk hρ]; exact PathMeasurable.aemeasurable_path hk.1 (adj_legal hρ).1) (show Measurable sg from N7_2Fin.measurable_stgOf).aemeasurable]
  exact Measure.map_congr ((ae_ok hk hρ).mono fun f h => h.path)

/-! ### The Brownian motion -/

/-- The driving Brownian motion, read off the path. -/
def bb (k ρ : ℝ) (f : Sm) : C(ℝ≥0, ℝ) :=
  ⟨fun t => ((sg f).W t + ρ / 2 * ((sg f).V .left 0 t + (sg f).V .right 0 t)) / Real.sqrt k,
    ((cont_W f).add (continuous_const.mul ((cont_V f _).add (cont_V f _)))).div_const _⟩

theorem meas_bb (k ρ : ℝ) : Measurable (bb k ρ) := ContinuousMap.measurable_iff_eval.2 fun t =>
  (((upto t).mW t le_rfl).add ((((upto t).mV _ t le_rfl).add ((upto t).mV _ t le_rfl)).const_mul _)).div_const _

section
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {X : Ω → Stage}

theorem int_gap {l r : ℝ} {a : Stage} (h : Eqs l r a) (s : Side) (c : ℝ) (t : ℝ≥0) : (∫ u in (0 : ℝ)..t, c / gap a s u.toNNReal) = c * s.sign / 2 * a.V s 0 t := by
  rw [h.eqV s t, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hσ := sign_sq s
  have hσ0 : s.sign ≠ 0 := fun e => by simpa [e] using hσ
  simp only [gap]
  by_cases h0 : a.V s 0 u.toNNReal - a.W u.toNNReal = 0
  · simp [h0]
  · field_simp
    linear_combination (-c) * hσ

theorem Smp.bb_eq (H : Smp k ρ P 𝓕 B X) (hk : 0 < k) (ω : Ω) (t : ℝ≥0) : bb k ρ (toPS 1 1 (X ω).toDrive) t = B t ω := by
  show ((sg (toPS 1 1 (X ω).toDrive)).W t + ρ / 2 * ((sg (toPS 1 1 (X ω).toDrive)).V .left 0 t + (sg (toPS 1 1 (X ω).toDrive)).V .right 0 t)) / Real.sqrt k = _
  have h1 := H.gap_eq ω .left t
  rw [int_gap (H.eqs ω), int_gap (H.eqs ω)] at h1
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  rw [H.sg_eq, div_eq_iff hs.ne']
  simp only [gap, Side.sign, Side.opp] at h1
  linarith

theorem Smp.map_bb (H : Smp k ρ P 𝓕 B X) (hk : 0 < k) (hXm : Measurable X) (hX : P.map X = stageLaw k (.adjacent ρ ρ)) :
    (law k ρ).map (bb k ρ) = (P.map (QuantumZipper.RS.toCPath B H.hBc)).map fun f => (⟨f.1, f.2⟩ : C(ℝ≥0, ℝ)) := by
  have hBm : ∀ t, Measurable (B t) := fun t => (H.hB.2.1 t).mono (𝓕.le t) le_rfl
  have hc : Measurable fun f : {f : ℝ≥0 → ℝ // Continuous f} => (⟨f.1, f.2⟩ : C(ℝ≥0, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun t => (measurable_pi_apply t).comp measurable_subtype_coe
  rw [law_eq hXm hX, Measure.map_map (meas_bb k ρ) (show Measurable fun ω => (toPS 1 1 (X ω).toDrive : Sm) from meas_pr.comp hXm), Measure.map_map hc (QuantumZipper.RS.measurable_toCPath hBm _)]
  congr 1
  funext ω
  exact ContinuousMap.ext fun t => H.bb_eq hk ω t

end

/-- **All these laws have the same Brownian motion.** -/
theorem bb_law {k' ρ' : ℝ} (hk : ordinary k) (hρ : -2 < ρ) (hk' : ordinary k') (hρ' : -2 < ρ') : (law k ρ).map (bb k ρ) = (law k' ρ').map (bb k' ρ') := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, X, hP, hXm, hX, H⟩ := exists_smp hk hρ
  obtain ⟨Ω', mΩ', P', 𝓕', B', X', hP', hXm', hX', H'⟩ := exists_smp hk' hρ'
  rw [H.map_bb hk.1 hXm hX, H'.map_bb hk'.1 hXm' hX']
  congr 1
  exact QuantumZipper.RS.map_toCPath_eq H.hB.1.toIsPreBrownianReal H'.hB.1.toIsPreBrownianReal
    (fun t => (H.hB.2.1 t).mono (𝓕.le t) le_rfl) (fun t => (H'.hB.2.1 t).mono (𝓕'.le t) le_rfl) _ _

end CriticalFK.P288
