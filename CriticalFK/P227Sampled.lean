import CriticalFK.P227Transfer

/-! Every almost sure fact of a centred disk field and an independent dense list
holds for the callers of a comparison law: for the sampled list, and for the list
with one more target sampled from the length. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- A fact R of ends and centred field, for every law of the ends on dense lists. -/
def FreshFact (R : CallerEndpoints → Fld dWin → Prop) : Prop :=
  ∀ μ : Measure CallerEndpoints, IsProbabilityMeasure μ → (∀ᵐ e ∂μ, DenseList e) →
    ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), R w.1 w.2

/-- **One null set of base and ends**, null for each base. -/
theorem sampled_null (h44 : S04.L4_4_limit) {R : CallerEndpoints → Fld dWin → Prop}
    (hR : FreshFact R) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P) (s n : ℕ) :
    ∃ N : Set (ComparisonBase × CallerEndpoints), MeasurableSet N ∧
      (∀ b, ∀ᵐ e ∂endpointLaw 0 (rim (b.quantum s n)), (b, e) ∉ N) ∧
      ∀ᵐ b ∂P, Present d b s n → rim (b.quantum s n) univ ≠ 0 →
        P228.CircleGood (rim (b.quantum s n)) ∧
        ∀ e, (b, e) ∉ N → R e (field0 d b s n) := by
  have := hP.1
  obtain ⟨hm, hu, hdisk, hfield⟩ := hP.2.2.2.2 s n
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

theorem seed_zero {ν : Measure ℂ} (h : ν univ = 0) : seedLaw (0 : ℂ) ν = Measure.dirac 0 := by
  simp [seedLaw, h]

/-- A caller whose first target lies on the circle has a boundary of positive length. -/
theorem ae_positive {P : Measure ComparisonBase} {Q : Measure ComparisonSample}
    (hQ : FreshEndpointCoupling P Q) (s n : ℕ) :
    ∀ᵐ w ∂Q, ‖(w.2 s n).2 0‖ = 1 → rim (w.1.quantum s n) univ ≠ 0 := by
  have hq := measurable_quantum s n
  let G : Set QuantumChart := {x | rim x univ ≠ 0}
  have hG : MeasurableSet G := ((Measure.measurable_coe MeasurableSet.univ).comp measurable_rim)
    (measurableSet_singleton 0).compl
  have he0 : Measurable fun x : ComparisonBase × CallerEndpoints => x.2.2 0 :=
    (measurable_pi_apply 0).comp measurable_snd.snd
  let N4 : Set (ComparisonBase × CallerEndpoints) :=
    {x | x.1.quantum s n ∈ Gᶜ} ∩ {x | ‖x.2.2 0‖ = 1}
  have hN4 : MeasurableSet N4 := ((hq.comp measurable_fst) hG.compl).inter
    (measurableSet_eq_fun he0.norm measurable_const)
  have h4 := ae_caller hQ s n hN4 (ae_of_all _ fun b => by
    by_cases hb : b.quantum s n ∈ G
    · exact ae_of_all _ fun e hh => hh.1 hb
    · have hb0 : rim (b.quantum s n) univ = 0 := not_not.1 hb
      have : IsProbabilityMeasure (densePoolLaw 0 (rim (b.quantum s n))) := by
        unfold densePoolLaw; infer_instance
      have hev : (densePoolLaw 0 (rim (b.quantum s n))).map (fun y => y 0) =
          seedLaw 0 (rim (b.quantum s n)) := Measure.infinitePi_map_eval _ 0
      have h5 : ∀ᵐ z ∂seedLaw 0 (rim (b.quantum s n)), z = 0 := by
        rw [seed_zero hb0, ae_dirac_eq]; exact rfl
      rw [← hev] at h5
      have h6 := ae_of_ae_map (measurable_pi_apply 0).aemeasurable h5
      have h7 : ∀ᵐ e ∂endpointLaw 0 (rim (b.quantum s n)), e.2 0 = 0 :=
        Measure.quasiMeasurePreserving_snd.ae h6
      exact h7.mono fun e he hh => by
        have h8 : ‖e.2 0‖ = 1 := hh.2
        rw [he, norm_zero] at h8
        exact zero_ne_one h8)
  filter_upwards [h4] with w a5 hnorm hz
  exact a5 ⟨fun h => h hz, hnorm⟩

/-- **Facts of the sampled list.** -/
theorem sampled (h44 : S04.L4_4_limit) {R : CallerEndpoints → Fld dWin → Prop}
    (hR : FreshFact R) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) (s n : ℕ) :
    ∀ᵐ w ∂Q, Present d w.1 s n → ‖(w.2 s n).2 0‖ = 1 → R (w.2 s n) (field0 d w.1 s n) := by
  obtain ⟨N, hN, h1, h2⟩ := sampled_null h44 hR hP s n
  filter_upwards [ae_base hQ h2, ae_caller hQ s n hN (ae_of_all _ h1), ae_positive hQ s n]
    with w a1 a2 a3 hp hn
  exact (a1 hp (a3 hn)).2 _ a2

/-- One more target in front of a list. -/
def consList (y : ℂ) (e : CallerEndpoints) : CallerEndpoints :=
  (e.1, fun k => Nat.casesOn k y e.2)

theorem measurable_cons : Measurable fun x : (ℕ → ℂ) × ℂ =>
    (fun k => Nat.casesOn k x.2 x.1 : ℕ → ℂ) := by
  refine measurable_pi_iff.2 fun k => ?_
  cases k with
  | zero => exact measurable_snd
  | succ k => exact (measurable_pi_apply k).comp measurable_fst

/-- An iid list with one more independent point is an iid list. -/
theorem pool_cons (σ : Measure ℂ) [IsProbabilityMeasure σ] :
    ((Measure.infinitePi fun _ : ℕ => σ).prod σ).map
      (fun x => (fun k => Nat.casesOn k x.2 x.1 : ℕ → ℂ)) = Measure.infinitePi fun _ : ℕ => σ := by
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => σ) fun S t ht => ?_
  rw [Measure.map_apply measurable_cons (MeasurableSet.pi S.countable_toSet fun i _ => ht i)]
  let S' : Finset ℕ := S.preimage Nat.succ Nat.succ_injective.injOn
  have hs : (fun x : (ℕ → ℂ) × ℂ => (fun k => Nat.casesOn k x.2 x.1 : ℕ → ℂ)) ⁻¹'
      Set.pi (S : Set ℕ) t =
      Set.pi (S' : Set ℕ) (fun k => t (k + 1)) ×ˢ (if 0 ∈ S then t 0 else univ) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, S', Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨fun k hk => h (k + 1) hk, ?_⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h1, h2⟩ k hk
      cases k with
      | zero => rw [ite_eq_left hk] at h2; exact h2
      | succ k => exact h1 k hk
  rw [hs, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht (i + 1))]
  have h3 : ∏ i ∈ S.erase 0, σ (t i) = ∏ i ∈ S', σ (t (i + 1)) := by
    refine (Finset.prod_nbij' (fun i => i + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_).symm
    · intro i hi
      have hi' : Nat.succ i ∈ S := (Finset.mem_preimage (f := Nat.succ)).1 hi
      exact Finset.mem_erase.2 ⟨Nat.succ_ne_zero i, hi'⟩
    · intro i hi
      obtain ⟨h0, hi⟩ := Finset.mem_erase.1 hi
      refine Finset.mem_preimage.2 ?_
      rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    · intro i _; rfl
    · intro i hi
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.1 hi).1)
    · intro i _; rfl
  rw [← h3]
  by_cases h0 : 0 ∈ S
  · rw [ite_eq_left h0, Finset.prod_erase_mul S _ h0]
  · rw [ite_eq_right h0, measure_univ, mul_one, Finset.erase_eq_of_notMem h0]

theorem measurable_consList : Measurable fun x : CallerEndpoints × ℂ => consList x.2 x.1 :=
  measurable_fst.fst.prodMk
    (measurable_cons.comp (measurable_fst.snd.prodMk measurable_snd))

theorem endpoint_cons (ν : Measure ℂ) :
    ((endpointLaw 0 ν).prod (seedLaw 0 ν)).map (fun x => consList x.2 x.1) = endpointLaw 0 ν := by
  let σ := seedLaw (0 : ℂ) ν
  have h1 : (endpointLaw 0 ν).prod (seedLaw 0 ν) =
      (σ.prod ((Measure.infinitePi fun _ : ℕ => σ).prod σ)).map
        (MeasurableEquiv.prodAssoc (α := ℂ) (β := ℕ → ℂ) (γ := ℂ)).symm := by
    have := (measurePreserving_prodAssoc σ (Measure.infinitePi fun _ : ℕ => σ) σ).symm
    exact this.map_eq.symm
  rw [h1, Measure.map_map measurable_consList (MeasurableEquiv.measurable _)]
  have h2 : ((fun x : CallerEndpoints × ℂ => consList x.2 x.1) ∘
      (MeasurableEquiv.prodAssoc (α := ℂ) (β := ℕ → ℂ) (γ := ℂ)).symm) =
      Prod.map id (fun x : (ℕ → ℂ) × ℂ => (fun k => Nat.casesOn k x.2 x.1 : ℕ → ℂ)) := rfl
  rw [h2, ← Measure.map_prod_map _ _ measurable_id measurable_cons, Measure.map_id, pool_cons]
  rfl

/-- **Facts of the sampled list with one more target**, almost every point of the rim. -/
theorem sampled_extra (h44 : S04.L4_4_limit) {R : CallerEndpoints → Fld dWin → Prop}
    (hR : FreshFact R) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) (s n : ℕ) :
    ∀ᵐ w ∂Q, Present d w.1 s n → ∀ᵐ y ∂rim (w.1.quantum s n),
      R (consList y (w.2 s n)) (field0 d w.1 s n) := by
  obtain ⟨N, hN, h1, h2⟩ := sampled_null h44 hR hP s n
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

theorem fresh_fan (h65 : S10.L6_5_crosscuts) : FreshFact FanProp :=
  fun μ _ h => fan_random h65 μ h

/-- **The fans of a comparison law have the facts of L6.5**, for every caller whose
sampled targets lie on the circle. -/
theorem sampled_fan (h44 : S04.L4_4_limit) (h65 : S10.L6_5_crosscuts) {d : DepthReader}
    {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase}
    (hP : ComparisonLaw d K U p q P) {Q : Measure ComparisonSample}
    (hQ : FreshEndpointCoupling P Q) (s n : ℕ) :
    ∀ᵐ w ∂Q, Present d w.1 s n → ‖(w.2 s n).2 0‖ = 1 →
      FanProp (w.2 s n) (field0 d w.1 s n) :=
  sampled h44 (fresh_fan h65) hP hQ s n

end CriticalFK.P227
#print axioms CriticalFK.P227.sampled_fan
#print axioms CriticalFK.P227.sampled_extra
