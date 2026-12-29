import CriticalFK.P227Reading
import CriticalFK.P227NodesAll
import CriticalFK.P223Nodes

/-! At every caller of every copy the half-layer is regular and the real height of the field over
it is read near the layer inside a fixed window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P214

/-- A Borel property of the window and its half-layer. -/
theorem meas_layerNP (hs : FamMeas) {Z : Set (Window × Layer)} (hZ : MeasurableSet Z) :
    NP.Meas fun E m h => (E, halfLayer E m h) ∈ Z := fun U => by
  have mle : MeasurableSet {y : Window × ℝ × Fld U | y.1 ≤ U} := measurable_fst (Lib.N25_1.measurableSet_le_window U)
  let V : Window × ℝ × Fld U → Window := fun y => if y.1 ≤ U then y.1 else ⊥
  have mV : Measurable V := Measurable.ite mle measurable_fst measurable_const
  have hVU : ∀ y, V y ≤ U := fun y => by
    by_cases h : y.1 ≤ U
    · show (if _ then _ else _) ≤ U; rw [ite_eq_left h]; exact h
    · show (if _ then _ else _) ≤ U; rw [ite_eq_right h]; exact bot_le
  have hL := meas_layer hs mV (d := fun y : Window × ℝ × Fld U => y.2.1) (h := fun y => y.2.2)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hVU
  convert mle.inter ((mV.prodMk hL) hZ) using 1
  ext y
  by_cases h : y.1 ≤ U
  · have hV : V y = y.1 := ite_eq_left h
    show _ ∧ _ ↔ y.1 ≤ U ∧ (V y, halfLayer (V y) _ _) ∈ Z
    rw [hV]
  · exact ⟨fun hh => absurd hh.1 h, fun hh => absurd hh.1 h⟩

theorem meas_cnd (V : Window) (n : ℕ) (c : Code) :
    MeasurableSet {q : Window × Layer | Cnd V q.1 q.2 n c} := by
  have : {q : Window × Layer | closedBall (rationalPoint c.1) (2 * rad c.2.1) ⊆ points q.1 ∩ points V} =
      Prod.fst ⁻¹' {D : Window | closedBall (rationalPoint c.1) (2 * rad c.2.1) ⊆ points D} ∩
        {q | closedBall (rationalPoint c.1) (2 * rad c.2.1) ⊆ points V} := by
    ext q; exact subset_inter_iff
  have h1 : MeasurableSet {q : Window × Layer | closedBall (rationalPoint c.1) (2 * rad c.2.1) ⊆ points q.1 ∩ points V} := by
    rw [this]
    exact (measurable_fst (P201.meas_cpt (isCompact_closedBall _ _))).inter (MeasurableSet.const _)
  exact h1.inter ((measurable_snd (P202.measurable_layer_hit isOpen_ball)).inter (MeasurableSet.const _))

theorem meas_fir (V : Window) (n i : ℕ) : MeasurableSet {q : Window × Layer | Fir V q.1 q.2 n i} := by
  have : {q : Window × Layer | Fir V q.1 q.2 n i} =
      {q | Cnd V q.1 q.2 n (code i)} ∩ ⋂ j, ⋂ (_ : j < i), {q | Cnd V q.1 q.2 n (code j)}ᶜ := by
    ext q; simp only [Fir, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
  rw [this]
  exact (meas_cnd V n _).inter (.iInter fun j => .iInter fun _ => (meas_cnd V n _).compl)

theorem meas_meanInt (φ : PlaneTest) :
    Measurable fun q : Window × Layer => ∫ z, layerMean q.1 q.2 z * φ z := by
  have h : Measurable fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2 * φ p.2 :=
    P202.measurable_layerMean.mul (φ.continuous.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem meas_rdNP (hs : FamMeas) (V : Window) : NP.Meas fun E m h => Rd V E (halfLayer E m h) h := fun U => by
  have mle : MeasurableSet {y : Window × ℝ × Fld U | y.1 ≤ U} := measurable_fst (Lib.N25_1.measurableSet_le_window U)
  let D : Window × ℝ × Fld U → Window := fun y => if y.1 ≤ U then y.1 else ⊥
  have mV : Measurable D := Measurable.ite mle measurable_fst measurable_const
  have hVU : ∀ y, D y ≤ U := fun y => by
    by_cases h : y.1 ≤ U
    · show (if _ then _ else _) ≤ U; rw [ite_eq_left h]; exact h
    · show (if _ then _ else _) ≤ U; rw [ite_eq_right h]; exact bot_le
  have hL := meas_layer hs mV (d := fun y : Window × ℝ × Fld U => y.2.1) (h := fun y => y.2.2)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hVU
  have hq := mV.prodMk hL
  have e : ∀ y, y.1 ≤ U ∧ Rd V y.1 (halfLayer y.1 y.2.1 (restrictField y.1 y.2.2)) (restrictField y.1 y.2.2) ↔
      y.1 ≤ U ∧ ∀ j : ℕ, ∃ M : ℕ, ∀ n, M ≤ n → ∀ i,
        Fir V (D y) (halfLayer (D y) y.2.1 (restrictField (D y) y.2.2)) n i →
          |P211.ev U (tst (code i)) y.2.2 - ∫ z, layerMean (D y) (halfLayer (D y) y.2.1 (restrictField (D y) y.2.2)) z *
            tst (code i) z| ≤ 1 / ((j : ℝ) + 1) := fun y => by
    refine and_congr_right fun h => ?_
    have hV : D y = y.1 := ite_eq_left h
    rw [hV]
    refine forall_congr' fun j => exists_congr fun M => forall_congr' fun n => imp_congr_right fun _ =>
      forall_congr' fun i => imp_congr_right fun hi => ?_
    unfold res
    rw [P211.ev_restrict h ((tst_supp hi.1).trans inter_subset_left)]
  suffices h3 : MeasurableSet {y : Window × ℝ × Fld U | ∀ j : ℕ, ∃ M : ℕ, ∀ n, M ≤ n → ∀ i,
        Fir V (D y) (halfLayer (D y) y.2.1 (restrictField (D y) y.2.2)) n i →
          |P211.ev U (tst (code i)) y.2.2 - ∫ z, layerMean (D y) (halfLayer (D y) y.2.1 (restrictField (D y) y.2.2)) z *
            tst (code i) z| ≤ 1 / ((j : ℝ) + 1)} by
    exact (congrArg MeasurableSet (Set.ext e)).mpr (mle.inter h3)
  simp only [ofPred_forall, ofPred_exists]
  refine .iInter fun j => .iUnion fun M => .iInter fun n => .iInter fun _ => .iInter fun i =>
    P212.meas_imp (hq (meas_fir V n i)) ?_
  exact measurableSet_le (((P211.measurable_ev U _).comp (measurable_snd.comp measurable_snd)).sub
    ((meas_meanInt _).comp hq)).abs measurable_const

theorem null_rdNP (h1 : U6_1a) (V : Window) : NP.Null fun E m h => Rd V E (halfLayer E m h) h := fun E hE m => by
  have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
    h1.1.1 E hE (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith [heightGap_pos])
  have hE' := P202.admissible_of_dirichlet hE
  have hP := P202.isProbability_gff hE' (m * heightGap)
  have hq : Measurable fun T : Fld E => (T, halfLayer E m T) := measurable_id.prodMk hF.1
  have hmeas : MeasurableSet {p : Layer × Fld E | Rd V E p.1 p.2} := by
    unfold Rd
    simp only [ofPred_forall, ofPred_exists]
    refine .iInter fun j => .iUnion fun M => .iInter fun n => .iInter fun _ => .iInter fun i =>
      P212.meas_imp ((measurable_const.prodMk measurable_fst) (meas_fir V n i)) ?_
    have e : (fun p : Layer × Fld E => ∫ z, layerMean E p.1 z * tst (code i) z) =
        (fun q : Window × Layer => ∫ z, layerMean q.1 q.2 z * tst (code i) z) ∘ fun p => (E, p.1) := rfl
    refine measurableSet_le (Measurable.abs (Measurable.sub ((P211.measurable_ev E _).comp measurable_snd) ?_)) measurable_const
    rw [e]
    exact (meas_meanInt _).comp (measurable_const.prodMk measurable_fst)
  refine P212.up (p := fun A T => Rd V E A T) (gffLaw E fun _ => m * heightGap) hF.1 hmeas ?_
  have := P212.jnt_prob (gffLaw E fun _ => m * heightGap) hF.1
  have h2 := P202.fibre_char hE' (P := P212.jnt (gffLaw E fun _ => m * heightGap) (halfLayer E m)) hF.2
  obtain ⟨-, -, -, y, hy, -⟩ := P223.outside_of_dirichlet hE
  filter_upwards [ae_of_ae_map hq.aemeasurable hF.2.2.2.1, ae_of_ae_map hq.aemeasurable h2] with S ha hb
  exact rd_of_char hE' ⟨y, hy⟩ ha.2.2.1.isPreconnected hb

/-- The labels are bounded. -/
def Bnd (E : Window) (A : Layer) : Prop := ∃ B : ℕ, ∀ n, CellIndex E A n → |A.label n| ≤ B

theorem meas_bnd : MeasurableSet {q : Window × Layer | Bnd q.1 q.2} := by
  unfold Bnd
  simp only [ofPred_exists, ofPred_forall]
  refine .iUnion fun B => .iInter fun n => P212.meas_imp ((P202.measurableSet_cellIndex n)) ?_
  exact measurableSet_le ((P202.measurable_label_apply n).comp measurable_snd).abs measurable_const

theorem Bnd.integrable {E : Window} {A : Layer} (h : Bnd E A) (φ : PlaneTest) :
    Integrable fun z => layerMean E A z * φ z := by
  obtain ⟨B, hB⟩ := h
  refine (P209.test_integrable φ).bdd_mul (c := B) (P202.measurable_layerMean_z E A).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  by_cases hz : ∃ n, z ∈ points (cell E A n)
  · obtain ⟨n, hn⟩ := hz
    rw [P202.layerMean_of_mem hn]; exact hB n (P202.index_of_mem hn)
  · rw [P202.layerMean_of_notMem (not_exists.1 hz), abs_zero]; positivity

/-- What is used at every caller. -/
def Fine (V : Window) (E : Window) (m : ℝ) (h : Fld E) : Prop :=
  (frontier (points E) ⊆ (halfLayer E m h).trace ∧ (halfLayer E m h).trace ⊆ closure (points E) ∧ volume ((halfLayer E m h).trace ∩ points E) = 0 ∧
    (E, halfLayer E m h) ∉ P223.bad ∧ Bnd E (halfLayer E m h)) ∧ Rd V E (halfLayer E m h) h

/-- **At all callers of all copies.** -/
theorem fine_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P) (V : Window) :
    ∀ᵐ b ∂P, ∀ s r C, CanonicalCaller d (b.scalar s) r C → Fine V C.node.domain C.node.mean C.node.field := by
  have hs := famMeas_of h1
  refine comparison_ae h1 hb hh (Q := Fine V) ?_ ?_ hP
  · exact NP.Meas.and (Q := fun E m h => (E, halfLayer E m h) ∈ {q : Window × Layer | frontier (points q.1) ⊆ q.2.trace ∧
      q.2.trace ⊆ closure (points q.1) ∧ volume (q.2.trace ∩ points q.1) = 0 ∧ q ∉ P223.bad ∧ Bnd q.1 q.2})
      (meas_layerNP hs (P201.meas_fr.inter (P201.meas_incl.inter (P201.meas_nul.inter (P223.measurable_bad.compl.inter meas_bnd))))) (meas_rdNP hs V)
  · intro E hE m
    have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
      h1.1.1 E hE (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith [heightGap_pos])
    have hq : Measurable fun T : Fld E => (T, halfLayer E m T) := measurable_id.prodMk hF.1
    filter_upwards [ae_of_ae_map hq.aemeasurable hF.2.2.2.1, P223.bad_null h1 E hE m, null_rdNP h1 V E hE m]
      with S ha hb hc
    obtain ⟨B, hB⟩ := exists_nat_ge (|m * heightGap - heightGap| + |m * heightGap + heightGap|)
    refine ⟨⟨ha.1.1, ha.1.2.1, ha.2.1, hb, B, fun n hn => ?_⟩, hc⟩
    have h1 := abs_nonneg (m * heightGap - heightGap)
    have h2 := abs_nonneg (m * heightGap + heightGap)
    rcases ha.2.2.2 n hn with h | h <;> rw [h] <;> linarith

end CriticalFK.P227
#print axioms CriticalFK.P227.fine_ae
