import CriticalFK.P1691Exact
import CriticalFK.P660Cut
import CriticalFK.P660Pairs

/-! P1906: the map with exactly n edges, cut along its central loop, against the free pair of disks: one side with BOTH perimeters, and the ring word. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open S03 S48 I01 P659
open P1691 hiding View

/-- Code and tapes of the free pair. -/
abbrev free (P : ℝ) : Measure P1691.View := (mixedCode P).prod twoTapes

/-- **The exact map with its code.** -/
theorem exact_cut : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, unitScale n = B (n + 1) ∧ ∃ Q : Measure P660.Full, IsProbabilityMeasure Q ∧
    Q.map Prod.fst = exactPalmLaw n (unitScale n) ∧ (∀ᵐ v ∂Q, P660.Linked v) ∧
    Q.map Prod.snd ≤ (C * ((n + 1 : ℕ) : ℝ≥0∞)) • (free (unitScale n)).restrict {z | Fits (n + 1) z} := by
  obtain ⟨C, hC, h'⟩ := P1161.size_probability
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h', hB.eventually_ge_atTop 2] with n h2 hB2
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  refine ⟨hP, ?_⟩
  have hP0 : 0 < unitScale n := by rw [hP]; linarith
  set P := unitScale n with hPd
  have hr := P660.ring_law
  have p1 : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hr hP0
  have hz : pairLaw P (P594.sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw P (P594.sizeSet n) at h2
    rw [h0, mul_zero] at h2; exact absurd h2 (by simp)
  have ht := measure_ne_top (pairLaw P) (P594.sizeSet n)
  have hE := P594.exact_eq hz ht
  have pE : IsProbabilityMeasure (exactPalmLaw n P) :=
    ⟨by rw [hE, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hz ht]⟩
  have hU := P660.readTapes_measurable' hr
  have hG : Measurable fun x : PalmSample => (readCode x, P660.readTapes' hr x) := readCode_measurable.prodMk hU
  have hF : Measurable fun x : PalmSample => (x, readCode x, P660.readTapes' hr x) := measurable_id.prodMk hG
  have hlaw : (pairLaw P).map (fun x => (readCode x, P660.readTapes' hr x)) = free P := by
    have h := congrArg (fun μ => μ.map Prod.snd) (P660.joint_law hr hP0)
    have p3 : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP0
    have p4 : IsProbabilityMeasure fairBit := fairBit_probability
    have p5 : IsProbabilityMeasure seedsLaw := seeds_probability
    rw [Measure.map_map measurable_snd (readBit_measurable.prodMk hG), Measure.map_snd_prod, measure_univ, one_smul] at h
    exact h
  refine ⟨(exactPalmLaw n P).map fun x => (x, readCode x, P660.readTapes' hr x), (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hF]; exact Measure.map_id
  · refine (graph_embedding hG).ae_map_iff.mpr ?_
    rw [hE]
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    apply Measure.ae_smul_measure
    apply (ae_withDensity_iff (palmWeight_measurable P)).mpr
    exact Filter.Eventually.of_forall fun x hx => (P660.keys_good' hr x.1 x.2.1.1.1 x.2.2).2.2 (weight_support hx).1 x.2.1.1 rfl x.2.1.2
  · rw [Measure.map_map measurable_snd hF]
    refine Measure.le_iff.2 fun W mW => ?_
    have mW' : MeasurableSet (W ∩ {z | Fits (n + 1) z}) := mW.inter (fits_measurable _)
    rw [Measure.map_apply (measurable_snd.comp hF) mW, Measure.smul_apply, Measure.restrict_apply mW, smul_eq_mul, hE, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurable_snd.comp hF mW), ← hlaw, Measure.map_apply hG mW']
    refine mul_le_mul' ?_ (measure_mono_ae ?_)
    · calc (pairLaw P (P594.sizeSet n))⁻¹ = 1 * (pairLaw P (P594.sizeSet n))⁻¹ := (one_mul _).symm
        _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (P594.sizeSet n) * (pairLaw P (P594.sizeSet n))⁻¹ := mul_le_mul_left h2 _
        _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]
    · filter_upwards [P1161.code_volume P] with x hv
      rintro ⟨h4, h5⟩
      have h5' : x.1 = n := h5
      rw [h5'] at hv
      exact ⟨h4, hv⟩

/-- The law of the two perimeters. -/
abbrev idx (P : ℝ) : Measure (ℕ × ℕ) := S09.normalizedFinite (P660.indexLaw P)
def per (s : Bool) (p : ℕ × ℕ) : ℕ := if s then p.2 else p.1

theorem cell_perimeters (p : ℕ × ℕ) : ∀ᵐ z ∂P660.cellLaw p, z.1.1 = p := by
  have h : ∀ᵐ c ∂(P660.cellLaw p).map Prod.fst, c.1 = p := by
    rw [P660.cellLaw, Measure.map_fst_prod, measure_univ, one_smul]
    exact (ae_map_iff (P660.measurable_cellMk p).aemeasurable .of_discrete).2 (.of_forall fun q => rfl)
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem cell_side (p : ℕ × ℕ) (s : Bool) : (P660.cellLaw p).map (sideInput s) = fanLaw (per s p) := by
  obtain ⟨k, l⟩ := p
  have hc : Measurable fun c : P191.CutCode => codeDisk c s := .of_discrete
  have e : sideInput s = Prod.map (fun c => codeDisk c s) (fun u : Bool → Seeds => u s) := rfl
  have h1 : ((ringFillings k l).map (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) (k, l))).map (fun c => codeDisk c s) = P494.fillLaw (per s (k, l)) := by
    rw [Measure.map_map hc (P660.measurable_cellMk (k, l))]
    have w : IsProbabilityMeasure (ringWordLaw k l) := (P660.ring_law.2.2.2 k l).1
    cases s with
    | false =>
      have : (fun c : P191.CutCode => codeDisk c false) ∘ (Sigma.mk (k, l)) = (Sigma.mk k : Disk k → S08.Filling) ∘ Prod.fst ∘ Prod.snd := rfl
      rw [this, ← Measure.map_map .of_discrete (measurable_fst.comp measurable_snd), ← Measure.map_map measurable_fst measurable_snd, ringFillings,
        Measure.map_snd_prod, measure_univ, one_smul, independentDisks, Measure.map_fst_prod, measure_univ, one_smul]
      rfl
    | true =>
      have : (fun c : P191.CutCode => codeDisk c true) ∘ (Sigma.mk (k, l)) = (Sigma.mk l : Disk l → S08.Filling) ∘ Prod.snd ∘ Prod.snd := rfl
      rw [this, ← Measure.map_map .of_discrete (measurable_snd.comp measurable_snd), ← Measure.map_map measurable_snd measurable_snd, ringFillings,
        Measure.map_snd_prod, measure_univ, one_smul, independentDisks, Measure.map_snd_prod, measure_univ, one_smul]
      rfl
  have h2 : (Measure.pi fun _ : Bool => seedsLaw).map (fun u => u s) = seedsLaw := (measurePreserving_eval (fun _ : Bool => seedsLaw) s).map_eq
  have : IsProbabilityMeasure ((ringFillings k l).map (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) (k, l))) :=
    (Measure.isProbabilityMeasure_map_iff (P660.measurable_cellMk (k, l)).aemeasurable).2 inferInstance
  rw [e, P660.cellLaw, ← Measure.map_prod_map _ _ hc (measurable_pi_apply s), h1, h2, P660.fan_eq]

/-- One side at given perimeters. -/
theorem cell_bound {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Bool) (p : ℕ × ℕ) (g : FanInput → ℝ≥0∞), Measurable g →
    (n : ℝ≥0∞) * ∫⁻ z in {z | Fits n z} ∩ InWindow m (B n) s, g (sideInput s z) ∂P660.cellLaw p ≤ K * ∫⁻ x, g x ∂fanLaw (per s p) := by
  obtain ⟨K, hK, h⟩ := P1160.fillings_bound hm
  refine ⟨K, hK, h.mono fun n hn s p g mg => ?_⟩
  have mE : MeasurableSet ({z | Fits n z} ∩ InWindow m (B n) s) := (fits_measurable n).inter (inWindow_measurable _ _ _)
  have key : (n : ℝ≥0∞) • ((P660.cellLaw p).restrict ({z | Fits n z} ∩ InWindow m (B n) s)).map (sideInput s) ≤ K • fanLaw (per s p) := by
    refine Measure.le_iff.2 fun A mA => ?_
    have mZ := sideInput_measurable s mA
    have p0 : IsProbabilityMeasure ((ringFillings p.1 p.2).map (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p)) :=
      (Measure.isProbabilityMeasure_map_iff (P660.measurable_cellMk p).aemeasurable).2 inferInstance
    rw [← cell_side, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply (sideInput_measurable s) mA,
      Measure.map_apply (sideInput_measurable s) mA, Measure.restrict_apply mZ, P660.cellLaw, Measure.prod_apply_symm (mZ.inter mE), Measure.prod_apply_symm mZ,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right (mZ.inter mE)), ← lintegral_const_mul _ (measurable_measure_prodMk_right mZ)]
    refine lintegral_mono fun u => ?_
    rw [Measure.map_apply (P660.measurable_cellMk p) .of_discrete, Measure.map_apply (P660.measurable_cellMk p) .of_discrete]
    refine le_trans (mul_le_mul_right (measure_mono fun q hq => ?_) _) (hn s p.1 p.2 {D | (D, u s) ∈ A})
    exact ⟨hq.2.1, hq.2.2, hq.1⟩
  have h2 := lintegral_mono' key (le_refl g)
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_map mg (sideInput_measurable s)] at h2
  exact h2

theorem free_integral (P : ℝ) {f : P1691.View → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z ∂free P = ∫⁻ p, ∫⁻ z, f z ∂P660.cellLaw p ∂idx P := by
  rw [free, P660.mixed_eq, Measure.lintegral_bind (Measurable.of_discrete).aemeasurable hf.aemeasurable]

/-- **One side, with both perimeters.** -/
theorem side_bound {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (P : ℝ) (s : Bool) (g : ℕ × ℕ → FanInput → ℝ≥0∞), (∀ p, Measurable (g p)) →
    (n : ℝ≥0∞) * ∫⁻ z in {z | Fits n z} ∩ InWindow m (B n) s, g z.1.1 (sideInput s z) ∂free P ≤ K * ∫⁻ p, ∫⁻ x, g p x ∂fanLaw (per s p) ∂idx P := by
  obtain ⟨K, hK, h⟩ := cell_bound hm
  refine ⟨K, hK, h.mono fun n hn P s g mg => ?_⟩
  have mE : MeasurableSet ({z | Fits n z} ∩ InWindow m (B n) s) := (fits_measurable n).inter (inWindow_measurable _ _ _)
  have mg' : Measurable fun z : P1691.View => g z.1.1 (sideInput s z) := by
    have h1 : Measurable fun q : (ℕ × ℕ) × FanInput => g q.1 q.2 := measurable_from_prod_countable_right mg
    exact h1.comp ((Measurable.of_discrete (f := fun c : P191.CutCode => c.1)).comp measurable_fst |>.prodMk (sideInput_measurable s))
  rw [← lintegral_indicator mE, free_integral P (mg'.indicator mE), ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n), ← lintegral_const_mul' _ _ hK]
  refine lintegral_mono fun p => ?_
  rw [lintegral_indicator mE]
  refine le_trans (le_of_eq ?_) (hn s p (g p) (mg p))
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ((cell_perimeters p).mono fun z hz => ?_))
  dsimp only
  rw [hz]

/-- A bad ring word in the window. -/
def WordBad (m Q : ℝ) (n : ℕ) (ε : ℝ) (S : Set (ℕ × ℕ)) : Set P191.CutCode :=
  {c | c.2.2 ∈ volumeConstraint n c.1.1 c.1.2 ∧ P1160.Window m Q false c ∧ c.1 ∈ S ∧ ¬ P494.WordNear ε c.2.1}

theorem cell_word {n : ℕ} {m ε : ℝ} {c e : ℝ≥0∞} {S : Set (ℕ × ℕ)} (k l : ℕ)
    (h : m⁻¹ ≤ l / B n → l / B n ≤ m → ∀ S : Set (RingWord k l × Disk k),
      (n : ℝ≥0∞) * ringFillings k l {q | q.2 ∈ volumeConstraint n k l ∧ (q.1, q.2.1) ∈ S} ≤ c * ((ringWordLaw k l).prod (criticalDisk k)) S)
    (hS : (k, l) ∈ S → ringWordLaw k l {w | ¬ P494.WordNear ε w} ≤ e) :
    (n : ℝ≥0∞) * ringFillings k l {q | (⟨(k, l), q⟩ : P191.CutCode) ∈ WordBad m (B n) n ε S} ≤ c * e := by
  have p3 : IsProbabilityMeasure (criticalDisk k) := inferInstance
  by_cases hw : (m⁻¹ ≤ l / B n ∧ l / B n ≤ m) ∧ (k, l) ∈ S
  swap
  · have h0 : {q | (⟨(k, l), q⟩ : P191.CutCode) ∈ WordBad m (B n) n ε S} = ∅ := eq_empty_of_forall_notMem fun q hq => hw ⟨hq.2.1, hq.2.2.1⟩
    rw [h0, measure_empty, mul_zero]
    exact zero_le
  let W : Set (RingWord k l) := {w | ¬ P494.WordNear ε w}
  have h3 := h hw.1.1 hw.1.2 (W ×ˢ univ)
  have h4 : {q | (⟨(k, l), q⟩ : P191.CutCode) ∈ WordBad m (B n) n ε S} ⊆ {q | q.2 ∈ volumeConstraint n k l ∧ (q.1, q.2.1) ∈ W ×ˢ univ} :=
    fun q hq => ⟨hq.1, hq.2.2.2, trivial⟩
  rw [Measure.prod_prod, measure_univ, mul_one] at h3
  exact (mul_le_mul_right (measure_mono h4) _).trans (h3.trans (mul_le_mul_right (hS hw.2) _))

/-- **The ring word**, for perimeters in a set where a bad word is rare. -/
theorem word_bound {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (P : ℝ) (ε : ℝ) (e : ℝ≥0∞) (S : Set (ℕ × ℕ)), 0 < P →
    (∀ p ∈ S, ringWordLaw p.1 p.2 {w | ¬ P494.WordNear ε w} ≤ e) →
    (n : ℝ≥0∞) * free P (Prod.fst ⁻¹' WordBad m (B n) n ε S) ≤ K * e := by
  have hm0 : 0 < m⁻¹ := by positivity
  have hmm : m⁻¹ < m := (inv_lt_one_of_one_lt₀ hm).trans hm
  refine ⟨ENNReal.ofReal (4 * Real.exp (-2) / m⁻¹ ^ 2 + 1), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [P191.blue_side_bound P1160.reservoir hm0 hmm] with n h P ε e S hP hS
  have hi := P660.index_prob hP
  have mE : MeasurableSet (Prod.fst ⁻¹' WordBad m (B n) n ε S : Set P1691.View) := measurable_fst .of_discrete
  rw [← lintegral_indicator_one mE, free_integral P (measurable_one.indicator mE), ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (4 * Real.exp (-2) / m⁻¹ ^ 2 + 1) * e) fun p => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  dsimp only
  rw [lintegral_indicator_one mE]
  have h1 := cell_word (m := m) p.1 p.2 (h p.1 p.2) (hS p)
  have h2 : P660.cellLaw p (Prod.fst ⁻¹' WordBad m (B n) n ε S) = ringFillings p.1 p.2 {q | (⟨p, q⟩ : P191.CutCode) ∈ WordBad m (B n) n ε S} := by
    rw [← Measure.map_apply measurable_fst .of_discrete, P660.cellLaw, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_apply (P660.measurable_cellMk p) .of_discrete]
    rfl
  rw [h2]; exact h1

end CriticalFK.P1906
#print axioms CriticalFK.P1906.exact_cut
#print axioms CriticalFK.P1906.side_bound
#print axioms CriticalFK.P1906.word_bound
