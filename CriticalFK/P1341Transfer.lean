import CriticalFK.P1341Assembly
import CriticalFK.P1295Limit

/-! P1341: positivity of the limit continuations from positivity along almost every sample. The
finite charts of a stage and the stable chart differ by a set of small measure. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1341
open I01 P559 P1289 P1291

/-- An actual continuation which is not fresh has both sides at least δ up to ε before its end. -/
def Stay (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (ε : ℝ≥0) (δ : ℝ) : Set (BlockJoint c) :=
  {x | (x.2.2.2.1 (some b) i).1 = false → ∀ q : ℝ≥0,
    ((q + ε : ℝ≥0) : ℝ≥0∞) < rootDuration (actualTree c b i x) →
      ∀ a, δ ≤ rootPath (actualTree c b i x) q a}

theorem isClosed_stay (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (ε : ℝ≥0) (δ : ℝ) :
    IsClosed (Stay c b i ε δ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Stay, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨hm, q, hq, a, ha⟩ := hx
  have hcm : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
  obtain ⟨s, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
  have h1 : q + ε < s := ENNReal.coe_lt_coe.1 h1
  obtain ⟨η, hη, hr⟩ := near_right ((continuous_rootPath.comp (continuous_actualTree c b i)).tendsto x) q
    (sub_pos.2 ha)
  have hqs : q < s - ε := lt_tsub_iff_right.2 h1
  obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hqs (lt_add_of_pos_right q hη))
  filter_upwards [hr m hm1 (hm2.trans_le (min_le_right _ _)),
    (hcm.tendsto x).eventually ((isOpen_discrete {v : Bool | v = false}).mem_nhds hm),
    ((continuous_rootDuration.comp (continuous_actualTree c b i)).tendsto x).eventually
      (lt_mem_nhds h2)] with y k1 k2 k3
  intro hy
  have k4 := hy k2 m ((ENNReal.coe_lt_coe.2
    (lt_tsub_iff_right.1 (hm2.trans_le (min_le_left _ _)))).trans k3) a
  have k5 := PiLp.dist_apply_le (rootPath (actualTree c b i y) m) (rootPath (actualTree c b i x) q) a
  rw [Real.dist_eq] at k5
  have k6 := le_abs_self (rootPath (actualTree c b i y) m a - rootPath (actualTree c b i x) q a)
  have k1 : dist (rootPath (actualTree c b i y) m) (rootPath (actualTree c b i x) q) <
    δ - rootPath (actualTree c b i x) q a := k1
  linarith

theorem stay_mono {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {ε : ℝ≥0} {δ δ' : ℝ} (h : δ' ≤ δ) :
    Stay c b i ε δ ⊆ Stay c b i ε δ' := fun _ hx hm q hq a => h.trans (hx hm q hq a)

theorem away_of_stay {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {x : BlockJoint c}
    (h : ∀ m : ℕ, ∃ n : ℕ, x ∈ Stay c b i (1 / (m + 1)) (1 / (n + 1 : ℝ))) : Away c b i x := by
  intro hm t ht
  obtain ⟨s, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have h1 : t < s := ENNReal.coe_lt_coe.1 h1
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (sub_pos.2 (NNReal.coe_lt_coe.2 h1))
  obtain ⟨n, hn⟩ := h m
  refine ⟨1 / (n + 1 : ℝ), by positivity, fun q hq a => hn hm q ?_ a⟩
  refine lt_trans (ENNReal.coe_lt_coe.2 ?_) h2
  rw [← NNReal.coe_lt_coe]
  push_cast
  have : (q : ℝ) ≤ t := NNReal.coe_le_coe.2 hq
  linarith

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- **The pathwise statement.** At almost every sample of the stable chart the sides of a finite
continuation which is not fresh are macroscopic until shortly before its end, from some size on. -/
def PathPositive (p : PrimaryData Ω) (F : LocalReaders) (c : FiniteChartCode) (b : Fin c.blocks)
    (bound i : ℕ) : Prop :=
  ∀ᵐ z ∂limitChartMeasure p c bound, ∀ ε : ℝ≥0, 0 < ε → ∃ δ > 0, ∀ᶠ j in atTop,
    finiteJointAt p F c j z ∈ Stay c b i ε δ

/-- The finite charts have asymptotically no mass off the stable chart. -/
theorem excess_tendsto {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) {c : FiniteChartCode}
    (hm : ∀ j, Measurable (finiteJointAt p F c j)) (bound : ℕ) :
    Tendsto (fun j => (p.law.prod mosaicMarkLaw)
      (finiteChartEvent p c bound j \ stableChartEvent p c bound)) atTop (𝓝 0) := by
  obtain ⟨hS, hfin, hfin', hw, -⟩ := hp.2.2.2.2.2 c bound
  set M := p.law.prod mosaicMarkLaw
  set S := stableChartEvent p c bound
  set E := finiteChartEvent p c bound
  have hmass := P1290.mass_tendsto hw
  have e1 : ∀ j, finiteChartJoint p F c bound j univ = M (E j) := fun j => by
    change (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) univ = _
    rw [Measure.map_apply (hm j) MeasurableSet.univ, preimage_univ, finiteChartMeasure,
      Measure.restrict_apply_univ]
  have e2 : limitChartJoint p L c bound univ = M S := by
    change (limitChartMeasure p c bound).map (limitJointAt p L c) univ = _
    rw [Measure.map_apply (measurable_limitJointAt p F L hp c) MeasurableSet.univ, preimage_univ,
      limitChartMeasure, Measure.restrict_apply_univ]
  simp only [e1, e2] at hmass
  have hSfin : M S ≠ ⊤ := by rw [← e2]; have := hw.2.1; exact measure_ne_top _ _
  have hEfin : ∀ j, M (E j) ≠ ⊤ := fun j => by rw [← e1]; have := hw.1 j; exact measure_ne_top _ _
  -- the part inside the stable chart has full mass in the limit
  let D : ℕ → Set (Ω × MosaicMarks) := fun n => {z | ∀ j ≥ n, z ∈ E j}
  have hD : Monotone D := fun a b hab z hz j hj => hz j (hab.trans hj)
  have hDS : ⋃ n, D n = S := by
    ext z
    simp only [mem_iUnion]
    exact eventually_atTop.symm
  have hDlim : Tendsto (fun n => M (D n)) atTop (𝓝 (M S)) := by
    rw [← hDS]; exact tendsto_measure_iUnion_atTop hD
  have hin : Tendsto (fun j => M (E j ∩ S)) atTop (𝓝 (M S)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hDlim tendsto_const_nhds
      (fun j => measure_mono fun z hz => ⟨hz j le_rfl, by rw [← hDS]; exact mem_iUnion.2 ⟨j, hz⟩⟩)
      (fun j => measure_mono inter_subset_right)
  have hsub := ENNReal.Tendsto.sub hmass hin (Or.inl hSfin)
  rw [tsub_self] at hsub
  refine hsub.congr fun j => ?_
  rw [← measure_inter_add_diff₀ (E j) hS]
  exact ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top (hEfin j) (measure_mono inter_subset_left))

theorem positive_of_path {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) {c : FiniteChartCode}
    (hm : ∀ j, Measurable (finiteJointAt p F c j)) {b : Fin c.blocks} {bound i : ℕ}
    (h : PathPositive p F c b bound i) : ∀ᵐ x ∂limitChartJoint p L c bound, Away c b i x := by
  have hbo := (P1290.nice_joint c).bo
  have hmain : ∀ ε : ℝ≥0, 0 < ε → ∀ᵐ x ∂limitChartJoint p L c bound,
      ∃ n : ℕ, x ∈ Stay c b i ε (1 / (n + 1 : ℝ)) := by
    intro ε hε
    set ν := limitChartJoint p L c bound
    let C : ℕ → Set (BlockJoint c) := fun n => Stay c b i ε (1 / (n + 1 : ℝ))
    have hCm : ∀ n, MeasurableSet (C n) := fun n => (isClosed_stay c b i ε _).measurableSet
    let Bad : ℕ → Set (Ω × MosaicMarks) := fun n => ⋃ j, ⋃ _ : n ≤ j, finiteJointAt p F c j ⁻¹' (C n)ᶜ
    have hBm : ∀ n, MeasurableSet (Bad n) := fun n =>
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j (hCm n).compl
    have hCmono : ∀ {a b : ℕ}, a ≤ b → C a ⊆ C b := fun hab =>
      stay_mono (one_div_le_one_div_of_le (by positivity) (by
        have : (_ : ℝ) ≤ _ := Nat.cast_le.2 hab
        linarith))
    have hBanti : Antitone Bad := fun a b hab z hz => by
      simp only [Bad, mem_iUnion] at hz ⊢
      obtain ⟨j, hj, hz⟩ := hz
      exact ⟨j, hab.trans hj, fun hc => hz (hCmono hab hc)⟩
    have hfin : IsFiniteMeasure (limitChartMeasure p c bound) := (hp.2.2.2.2.2 c bound).2.1
    have hzero : limitChartMeasure p c bound (⋂ n, Bad n) = 0 := by
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h)
      intro hgood
      obtain ⟨δ, hδ, hev⟩ := hgood ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hδ
      have hz := mem_iInter.1 hz (max N m)
      simp only [Bad, mem_iUnion] at hz
      obtain ⟨j, hj, hz⟩ := hz
      exact hz (hCmono (le_max_right N m) (stay_mono hm'.le (hN j ((le_max_left _ _).trans hj))))
    have hBlim : Tendsto (fun n => limitChartMeasure p c bound (Bad n)) atTop (𝓝 0) := by
      rw [← hzero]
      exact tendsto_measure_iInter_atTop (fun n => (hBm n).nullMeasurableSet) hBanti
        ⟨0, measure_ne_top _ _⟩
    have hle : ∀ e : ℝ≥0∞, 0 < e → e ≠ ⊤ → ν (⋂ n, (C n)ᶜ) ≤ e := by
      intro e he hetop
      have he2 : 0 < e / 2 := ENNReal.half_pos he.ne'
      obtain ⟨n, hn⟩ := (hBlim.eventually_lt_const he2).exists
      refine (measure_mono (iInter_subset _ n)).trans
        (P1295.joint_open_le hp hm bound (isClosed_stay c b i ε _).isOpen_compl hetop ?_)
      filter_upwards [(excess_tendsto hp hm bound).eventually_lt_const he2, eventually_ge_atTop n]
        with j h1 h2
      rw [finiteChartMeasure, Measure.restrict_apply (hm j (hCm n).compl)]
      rw [limitChartMeasure, Measure.restrict_apply (hBm n)] at hn
      calc _ ≤ (p.law.prod mosaicMarkLaw) ((Bad n ∩ stableChartEvent p c bound) ∪
            (finiteChartEvent p c bound j \ stableChartEvent p c bound)) := by
            refine measure_mono fun z hz => ?_
            by_cases hs : z ∈ stableChartEvent p c bound
            · exact .inl ⟨mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨h2, hz.1⟩⟩, hs⟩
            · exact .inr ⟨hz.2, hs⟩
        _ ≤ _ := measure_union_le _ _
        _ ≤ e / 2 + e / 2 := add_le_add hn.le h1.le
        _ = e := ENNReal.add_halves e
    have h0 : ν (⋂ n, (C n)ᶜ) = 0 := by
      by_contra hne
      have hpos := pos_iff_ne_zero.2 hne
      have hνf : IsFiniteMeasure ν := (hp.2.2.2.2.2 c bound).2.2.2.1.2.1
      have hbad := hle _ (ENNReal.half_pos hne) (ENNReal.div_ne_top (measure_ne_top _ _) (by simp))
      exact absurd hbad (not_le.2 (ENNReal.half_lt_self hne (measure_ne_top _ _)))
    refine measure_mono_null (fun x hx => mem_iInter.2 fun n hc => hx ⟨n, hc⟩) h0
  filter_upwards [ae_all_iff.2 fun m : ℕ => hmain (1 / (m + 1)) (by positivity)] with x hx
  exact away_of_stay hx
end

#print axioms positive_of_path
end CriticalFK.P1341
