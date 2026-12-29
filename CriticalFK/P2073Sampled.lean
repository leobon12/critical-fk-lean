import CriticalFK.P227SlotAe
import CriticalFK.P227PicInside

/-! P2073, part 1: the sampled ends of ONE caller. The proofs of `P227.sampled_null`, `sampled`, `sampled_extra` and `sampled_dense`, which use of a comparison law
only the birth marginal of the caller. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P2073
open S11 P227

/-- **One null set of base and ends**, null for each base. -/
theorem sampled_null (h44 : S04.L4_4_limit) {R : CallerEndpoints → Fld dWin → Prop}
    (hR : FreshFact R) {d : DepthReader} {P : Measure ComparisonBase} [IsProbabilityMeasure P]
    {s n : ℕ} (hP : CallerBirthMarginal d P s n) :
    ∃ N : Set (ComparisonBase × CallerEndpoints), MeasurableSet N ∧
      (∀ b, ∀ᵐ e ∂endpointLaw 0 (rim (b.quantum s n)), (b, e) ∉ N) ∧
      ∀ᵐ b ∂P, Present d b s n → rim (b.quantum s n) univ ≠ 0 →
        P228.CircleGood (rim (b.quantum s n)) ∧
        ∀ e, (b, e) ∉ N → R e (field0 d b s n) := by
  obtain ⟨hm, hu, hdisk, hfield⟩ := hP
  set M := P.restrict {b | Present d b s n} with hM
  have hq := measurable_quantum s n
  let κ : Kernel QuantumChart CallerEndpoints := endpointKernel 0 measurable_rim
  let G : Set QuantumChart := {x | rim x univ ≠ 0}
  have hG : MeasurableSet G := ((Measure.measurable_coe MeasurableSet.univ).comp measurable_rim)
    (measurableSet_singleton 0).compl
  let C : Set QuantumChart := {x | P228.CircleGood (rim x)}
  have hC : MeasurableSet C := measurable_disk.snd.snd P228.measurableSet_circleGood
  have hlen : ∀ᵐ b ∂M, b.quantum s n ∈ G → b.quantum s n ∈ C :=
    ae_rim_good h44 hm hq (fun _ => rfl) hdisk
  let ρ : Measure QuantumChart := (M.map (fun b => b.quantum s n)).restrict G
  have hρC : ∀ᵐ x ∂ρ, x ∈ G ∧ x ∈ C := by
    have h1 : ∀ᵐ x ∂M.map (fun b => b.quantum s n), x ∈ G → x ∈ C :=
      (ae_map_iff hq.aemeasurable (by
        have : {x | x ∈ G → x ∈ C} = Gᶜ ∪ C := by ext x; simp [imp_iff_not_or]
        rw [this]; exact hG.compl.union hC)).2 hlen
    have h2 : ∀ᵐ x ∂ρ, x ∈ G := ae_restrict_mem hG
    filter_upwards [ae_restrict_of_ae h1, h2] with x a b using ⟨b, a b⟩
  let Lst : CallerEndpoints → Prop := DenseList
  have hκ : ∀ᵐ x ∂ρ, ∀ᵐ e ∂κ x, Lst e := by
    filter_upwards [hρC] with x hx
    have : IsFiniteMeasure (rim x) := by unfold rim; infer_instance
    exact endpoint_good (ENNReal.toReal_pos hx.1 (measure_ne_top _ _)) hx.2.length
  let lam : Measure CallerEndpoints := ρ.bind κ
  have hlam : ∀ {B : Set CallerEndpoints}, MeasurableSet B → lam B = ∫⁻ x, κ x B ∂ρ := fun hB =>
    Measure.bind_apply hB κ.measurable.aemeasurable
  have hfin : IsFiniteMeasure lam := ⟨by
    rw [hlam MeasurableSet.univ]
    simp only [measure_univ, lintegral_one]
    exact measure_lt_top _ _⟩
  have hlst : ∀ᵐ e ∂lam, Lst e := by
    have hm9 : MeasurableSet {e | ¬ Lst e} := measurable_denseList.compl
    rw [ae_iff, hlam hm9, lintegral_eq_zero_iff (κ.measurable_coe hm9)]
    exact hκ.mono fun x hx => ae_iff.1 hx
  have hfan := ae_prod_finite (gffLaw dWin (fun _ => 0)) (p := Lst)
    (r := fun w => R w.1 w.2) (fun μ hμ hp => hR μ hμ hp) lam hlst
  obtain ⟨N, hNs, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hfan)
  let φ : QuantumChart × Fld dWin → ℝ≥0∞ := fun x => κ x.1 {e | (e, x.2) ∈ N}
  have hφ : Measurable φ :=
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst)
      (t := {y : (QuantumChart × Fld dWin) × CallerEndpoints | (y.2, y.1.2) ∈ N})
      ((measurable_snd.prodMk measurable_fst.snd) hN)
  let W : Set (QuantumChart × Fld dWin) := {x | φ x ≠ 0}
  have hW : MeasurableSet W := hφ (measurableSet_singleton 0).compl
  have hsec : ∀ h : Fld dWin, MeasurableSet {e : CallerEndpoints | (e, h) ∈ N} := fun h =>
    measurable_prodMk_right hN
  have hW0 : (ρ.prod (gffLaw dWin (fun _ => 0))) W = 0 := by
    rw [Measure.prod_apply_symm hW]
    rw [Measure.prod_apply_symm hN, lintegral_eq_zero_iff
      (measurable_measure_prodMk_right hN)] at hN0
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hN0] with h hh
    have h1 : lam {e | (e, h) ∈ N} = 0 := hh
    rw [hlam (hsec h), lintegral_eq_zero_iff (κ.measurable_coe (hsec h))] at h1
    exact ae_iff.1 h1
  have hW1 : ∀ᵐ x ∂ρ, gffLaw dWin (fun _ => 0) (Prod.mk x ⁻¹' W) = 0 :=
    (Measure.measure_prod_null hW).1 hW0
  let Z : Set (QuantumChart × Fld dWin) := (Prod.fst ⁻¹' G) ∩ W
  have hZ : MeasurableSet Z := (measurable_fst hG).inter hW
  have hZ1 : ∀ᵐ b ∂M, gffLaw dWin (fun _ => 0) (Prod.mk (b.quantum s n) ⁻¹' Z) = 0 := by
    have h2 := ae_of_ae_map hq.aemeasurable ((ae_restrict_iff' hG).1 hW1)
    filter_upwards [h2] with b hb
    by_cases hbG : b.quantum s n ∈ G
    · exact measure_mono_null (fun h hh => hh.2) (hb hbG)
    · have : Prod.mk (b.quantum s n) ⁻¹' Z = ∅ :=
        eq_empty_of_forall_notMem fun h hh => hbG hh.1
      rw [this, measure_empty]
  have hcent := ae_center hm hq hu hfield hZ hZ1
  have hf0 : AEMeasurable (fun b => field0 d b s n) M :=
    N25_2.measurable_shiftMap.comp_aemeasurable (hu.prodMk hm.snd.neg)
  let f := hf0.mk
  have hfm : Measurable f := hf0.measurable_mk
  have hbase : ∀ᵐ b ∂P, Present d b s n → field0 d b s n = f b ∧
      (b.quantum s n ∈ G → φ (b.quantum s n, f b) = 0) := by
    apply ae_imp_of_ae_restrict
    filter_upwards [hcent, hf0.ae_eq_mk] with b hb he
    refine ⟨he, fun hbG => ?_⟩
    by_contra hn
    refine hb ⟨hbG, ?_⟩
    show φ (b.quantum s n, field0 d b s n) ≠ 0
    rw [he]; exact hn
  let N3 : Set (ComparisonBase × CallerEndpoints) :=
    {x | φ (x.1.quantum s n, f x.1) = 0} ∩ {x | (x.2, f x.1) ∈ N}
  have hN3 : MeasurableSet N3 :=
    ((hφ.comp ((hq.prodMk hfm).comp measurable_fst)) (measurableSet_singleton 0)).inter
      ((measurable_snd.prodMk (hfm.comp measurable_fst)) hN)
  refine ⟨N3, hN3, fun b => ?_, ?_⟩
  · by_cases hb : φ (b.quantum s n, f b) = 0
    · have h4 : endpointLaw 0 (rim (b.quantum s n)) {e | (e, f b) ∈ N} = 0 := hb
      exact (measure_eq_zero_iff_ae_notMem.1 h4).mono fun e he hh => he hh.2
    · exact ae_of_all _ fun e hh => hb hh.1
  · filter_upwards [hbase, ae_imp_of_ae_restrict hlen] with b a3 a1 hpres hwG
    obtain ⟨e1, e2⟩ := a3 hpres
    refine ⟨a1 hpres hwG, fun e he => ?_⟩
    have hnot : (e, f b) ∉ N := fun hh => he ⟨e2 hwG, hh⟩
    rw [e1]
    by_contra hn
    exact hnot (hNs hn)

/-- **Facts of the sampled list.** -/
theorem sampled (h44 : S04.L4_4_limit) {R : CallerEndpoints → Fld dWin → Prop}
    (hR : FreshFact R) {d : DepthReader} {P : Measure ComparisonBase} [IsProbabilityMeasure P]
    {s n : ℕ} (hP : CallerBirthMarginal d P s n)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, Present d w.1 s n → ‖(w.2 s n).2 0‖ = 1 → R (w.2 s n) (field0 d w.1 s n) := by
  obtain ⟨N, hN, h1, h2⟩ := sampled_null h44 hR hP
  filter_upwards [ae_base hQ h2, ae_caller hQ s n hN (ae_of_all _ h1), ae_positive hQ s n]
    with w a1 a2 a3 hp hn
  exact (a1 hp (a3 hn)).2 _ a2

/-- **Facts of the sampled list with one more target**, almost every point of the rim. -/
theorem sampled_extra (h44 : S04.L4_4_limit) {R : CallerEndpoints → Fld dWin → Prop}
    (hR : FreshFact R) {d : DepthReader} {P : Measure ComparisonBase} [IsProbabilityMeasure P]
    {s n : ℕ} (hP : CallerBirthMarginal d P s n)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, Present d w.1 s n → ∀ᵐ y ∂rim (w.1.quantum s n),
      R (consList y (w.2 s n)) (field0 d w.1 s n) := by
  obtain ⟨N, hN, h1, h2⟩ := sampled_null h44 hR hP
  have hq := measurable_quantum s n
  let κ : Kernel ComparisonBase ℂ :=
    ⟨fun b => seedLaw 0 (rim (b.quantum s n)), measurable_seedLaw 0 (measurable_rim.comp hq)⟩
  have hκm : IsMarkovKernel κ := ⟨fun b => seed_prob 0 _⟩
  let ψ : ComparisonBase × CallerEndpoints → ℝ≥0∞ := fun x =>
    κ x.1 {y | (x.1, consList y x.2) ∈ N}
  have hψ : Measurable ψ :=
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst)
      (t := {y : (ComparisonBase × CallerEndpoints) × ℂ | (y.1.1, consList y.2 y.1.2) ∈ N})
      ((measurable_fst.fst.prodMk (measurable_consList.comp
        (measurable_fst.snd.prodMk measurable_snd))) hN)
  have h3 := ae_caller hQ s n (hψ (measurableSet_singleton 0).compl) (ae_of_all _ fun b => by
    have h4 := h1 b
    rw [← endpoint_cons] at h4
    have h5 := ae_of_ae_map measurable_consList.aemeasurable h4
    filter_upwards [Measure.ae_ae_of_ae_prod h5] with e he hh
    exact hh (measure_eq_zero_iff_ae_notMem.2 he))
  filter_upwards [ae_base hQ h2, h3] with w a1 a2 hp
  by_cases hz : rim (w.1.quantum s n) univ = 0
  · rw [Measure.measure_univ_eq_zero.1 hz]; simp
  · obtain ⟨hgood, hall⟩ := a1 hp hz
    have h6 : ∀ᵐ y ∂seedLaw 0 (rim (w.1.quantum s n)), (w.1, consList y (w.2 s n)) ∉ N :=
      measure_eq_zero_iff_ae_notMem.1 (not_not.1 a2)
    have hfin : IsFiniteMeasure (rim (w.1.quantum s n)) := by unfold rim; infer_instance
    have hσ : seedLaw 0 (rim (w.1.quantum s n)) = lengthSampling (rim (w.1.quantum s n)) := by
      simp [seedLaw, pos_iff_ne_zero, hz, measure_lt_top]
    rw [hσ, lengthSampling] at h6
    have h7 := (Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))).1 h6
    exact h7.mono fun y hy => hall _ hy

/-- The boundary of a present caller has positive length, and its pool is dense. -/
theorem sampled_dense (h44 : S04.L4_4_limit) {d : DepthReader} {P : Measure ComparisonBase} [IsProbabilityMeasure P]
    {s n : ℕ} (hP : CallerBirthMarginal d P s n)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, Present d w.1 s n →
      P228.CircleGood (rim (w.1.quantum s n)) ∧ DenseList (w.2 s n) := by
  have hm := hP.1
  have hdisk := hP.2.2.1
  have hq := measurable_quantum s n
  let G : Set ComparisonBase := {b | rim (b.quantum s n) univ ≠ 0 ∧
    P228.CircleGood (rim (b.quantum s n))}
  have hG : MeasurableSet G :=
    ((((Measure.measurable_coe MeasurableSet.univ).comp measurable_rim).comp hq)
      (measurableSet_singleton 0).compl).inter
      ((measurable_disk.snd.snd.comp hq) P228.measurableSet_circleGood)
  let N : Set (ComparisonBase × CallerEndpoints) := {x | x.1 ∈ G ∧ ¬ DenseList x.2}
  have hN : MeasurableSet N := (measurable_fst hG).inter (measurable_snd measurable_denseList.compl)
  have hN0 : ∀ b, ∀ᵐ e ∂endpointLaw 0 (rim (b.quantum s n)), (b, e) ∉ N := by
    intro b
    by_cases hb : b ∈ G
    · have : IsFiniteMeasure (rim (b.quantum s n)) := by unfold rim; infer_instance
      filter_upwards [endpoint_good (ENNReal.toReal_pos hb.1 (measure_ne_top _ _)) hb.2.length]
        with e he hh using hh.2 he
    · exact ae_of_all _ fun e hh => hb hh.1
  have hgood : ∀ᵐ b ∂P, Present d b s n → b ∈ G := by
    apply ae_imp_of_ae_restrict
    filter_upwards [perimeter_ne h44 (hP),
      ae_rim_good h44 hm hq (fun _ => rfl) hdisk] with b h1 h2
    exact ⟨h1, h2 h1⟩
  filter_upwards [ae_base hQ hgood, ae_caller hQ s n hN (ae_of_all _ hN0)] with w h1 h2 hp
  exact ⟨(h1 hp).2, by_contra fun hh => h2 ⟨h1 hp, hh⟩⟩

end CriticalFK.P2073
