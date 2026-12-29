import CriticalFK.P227SlotMarkers
import CriticalFK.P201Null
import CriticalFK.P212E61
import CriticalFK.P201Touch
import CriticalFK.P223Random

/-! P227: a sampled path of a caller misses the pole. The place of the pole in the chart of the caller is read from the chart
only, so it is a fixed point for the fresh field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- A fact of the chart, the ends and the centred field. -/
def FreshQ (A : Set (QuantumChart × CallerEndpoints)) (R : QuantumChart → CallerEndpoints → Fld dWin → Prop) : Prop :=
  ∀ μ : Measure (QuantumChart × CallerEndpoints), IsProbabilityMeasure μ → (∀ᵐ x ∂μ, x ∈ A ∧ DenseList x.2) →
    ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), R w.1.1 w.1.2 w.2

theorem sampledQ_null (h44 : S04.L4_4_limit) {R : QuantumChart → CallerEndpoints → Fld dWin → Prop} {A : Set (QuantumChart × CallerEndpoints)} (hA : MeasurableSet A)
    (hR : FreshQ A R) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P) (s n : ℕ)
    (hl : ∀ x : QuantumChart, P228.CircleGood (rim x) → ∀ᵐ e ∂endpointLaw 0 (rim x), (x, e) ∈ A) :
    ∃ N : Set (ComparisonBase × CallerEndpoints), MeasurableSet N ∧
      (∀ b, ∀ᵐ e ∂endpointLaw 0 (rim (b.quantum s n)), (b, e) ∉ N) ∧
      ∀ᵐ b ∂P, Present d b s n → rim (b.quantum s n) univ ≠ 0 →
        P228.CircleGood (rim (b.quantum s n)) ∧
        ∀ e, (b, e) ∉ N → R (b.quantum s n) e (field0 d b s n) := by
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
  let Lst : QuantumChart × CallerEndpoints → Prop := fun x => x ∈ A ∧ DenseList x.2
  have hκ : ∀ᵐ x ∂ρ, ∀ᵐ e ∂κ x, Lst (x, e) := by
    filter_upwards [hρC] with x hx
    have : IsFiniteMeasure (rim x) := by unfold rim; infer_instance
    exact (hl x hx.2).and (endpoint_good (ENNReal.toReal_pos hx.1 (measure_ne_top _ _)) hx.2.length)
  let lam : Measure (QuantumChart × CallerEndpoints) := ρ ⊗ₘ κ
  have hlam : ∀ {B : Set (QuantumChart × CallerEndpoints)}, MeasurableSet B → lam B = ∫⁻ x, κ x (Prod.mk x ⁻¹' B) ∂ρ := fun hB =>
    Measure.compProd_apply hB
  have hfin : IsFiniteMeasure lam := by show IsFiniteMeasure (ρ ⊗ₘ κ); infer_instance
  have hlst : ∀ᵐ e ∂lam, Lst e := by
    refine Measure.ae_compProd_of_ae_ae (hA.inter (measurable_snd measurable_denseList)) hκ
  have hfan := ae_prod_finite (gffLaw dWin (fun _ => 0)) (p := Lst)
    (r := fun w => R w.1.1 w.1.2 w.2) (fun μ hμ hp => hR μ hμ hp) lam hlst
  obtain ⟨N, hNs, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hfan)
  let φ : QuantumChart × Fld dWin → ℝ≥0∞ := fun x => κ x.1 {e | ((x.1, e), x.2) ∈ N}
  have hφ : Measurable φ :=
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst)
      (t := {y : (QuantumChart × Fld dWin) × CallerEndpoints | ((y.1.1, y.2), y.1.2) ∈ N})
      (((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd) hN)
  let W : Set (QuantumChart × Fld dWin) := {x | φ x ≠ 0}
  have hW : MeasurableSet W := hφ (measurableSet_singleton 0).compl
  have hsec : ∀ h : Fld dWin, MeasurableSet {e : QuantumChart × CallerEndpoints | (e, h) ∈ N} := fun h =>
    measurable_prodMk_right hN
  have hW0 : (ρ.prod (gffLaw dWin (fun _ => 0))) W = 0 := by
    rw [Measure.prod_apply_symm hW]
    rw [Measure.prod_apply_symm hN, lintegral_eq_zero_iff
      (measurable_measure_prodMk_right hN)] at hN0
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hN0] with h hh
    have h1 : lam {e | (e, h) ∈ N} = 0 := hh
    exact ((Measure.ae_ae_of_ae_compProd (measure_eq_zero_iff_ae_notMem.1 h1)).mono fun x hx => (measure_eq_zero_iff_ae_notMem.2 hx : φ (x, h) = 0))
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
    {x | φ (x.1.quantum s n, f x.1) = 0} ∩ {x | ((x.1.quantum s n, x.2), f x.1) ∈ N}
  have hN3 : MeasurableSet N3 :=
    ((hφ.comp ((hq.prodMk hfm).comp measurable_fst)) (measurableSet_singleton 0)).inter
      ((((hq.comp measurable_fst).prodMk measurable_snd).prodMk (hfm.comp measurable_fst)) hN)
  refine ⟨N3, hN3, fun b => ?_, ?_⟩
  · by_cases hb : φ (b.quantum s n, f b) = 0
    · have h4 : endpointLaw 0 (rim (b.quantum s n)) {e | ((b.quantum s n, e), f b) ∈ N} = 0 := hb
      exact (measure_eq_zero_iff_ae_notMem.1 h4).mono fun e he hh => he hh.2
    · exact ae_of_all _ fun e hh => hb hh.1
  · filter_upwards [hbase, ae_imp_of_ae_restrict hlen] with b a3 a1 hpres hwG
    obtain ⟨e1, e2⟩ := a3 hpres
    refine ⟨a1 hpres hwG, fun e he => ?_⟩
    have hnot : ((b.quantum s n, e), f b) ∉ N := fun hh => he ⟨e2 hwG, hh⟩
    rw [e1]
    by_contra hn
    exact hnot (hNs hn)

theorem sampledQ (h44 : S04.L4_4_limit) {R : QuantumChart → CallerEndpoints → Fld dWin → Prop} {A : Set (QuantumChart × CallerEndpoints)} (hA : MeasurableSet A)
    (hR : FreshQ A R) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) (s n : ℕ)
    (hl : ∀ x : QuantumChart, P228.CircleGood (rim x) → ∀ᵐ e ∂endpointLaw 0 (rim x), (x, e) ∈ A) :
    ∀ᵐ w ∂Q, Present d w.1 s n → ‖(w.2 s n).2 0‖ = 1 → R (w.1.quantum s n) (w.2 s n) (field0 d w.1 s n) := by
  obtain ⟨N, hN, h1, h2⟩ := sampledQ_null h44 hA hR hP s n hl
  filter_upwards [ae_base hQ h2, ae_caller hQ s n hN (ae_of_all _ h1), ae_positive hQ s n]
    with w a1 a2 a3 hp hn
  exact (a1 hp (a3 hn)).2 _ a2

/-- The place of the pole. -/
def pl (q : QuantumChart) : ℂ := P223.inv' (q, pole)
theorem measurable_pl : Measurable pl := P223.measurable_inv'.comp (measurable_id.prodMk measurable_const)

/-- The ends are not at the pole. -/
def Far : Set (QuantumChart × CallerEndpoints) := {x | x.2.1 ≠ pl x.1 ∧ ∀ k, x.2.2 k ≠ pl x.1}

theorem measurable_far : MeasurableSet Far := by
  have m : Measurable fun x : QuantumChart × CallerEndpoints => pl x.1 := measurable_pl.comp measurable_fst
  have e : Far = {x | x.2.1 = pl x.1}ᶜ ∩ ⋂ k, {x | x.2.2 k = pl x.1}ᶜ := by ext x; simp [Far]
  rw [e]
  exact (measurableSet_eq_fun measurable_snd.fst m).compl.inter
    (MeasurableSet.iInter fun k => (measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd.snd) m).compl)

theorem far_ae (x : QuantumChart) (hx : P228.CircleGood (rim x)) : ∀ᵐ e ∂endpointLaw 0 (rim x), (x, e) ∈ Far := by
  have : IsFiniteMeasure (rim x) := by unfold rim; infer_instance
  have hpos : 0 < rim x univ := hx.2.2 univ isOpen_univ ⟨1, trivial, by simp [S04.boundaryCircle]⟩
  have hz : seedLaw 0 (rim x) {pl x} = 0 := by
    rw [seedLaw, ite_eq_left ⟨hpos, measure_lt_top _ _⟩]
    unfold lengthSampling
    rw [Measure.smul_apply, hx.2.1, smul_zero]
  have h1 : ∀ᵐ z ∂seedLaw 0 (rim x), z ≠ pl x := measure_eq_zero_iff_ae_notMem.1 hz
  unfold endpointLaw
  have h2 : ∀ᵐ e ∂densePoolLaw 0 (rim x), ∀ k, e k ≠ pl x := ae_all_iff.2 fun k => by
    unfold densePoolLaw
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw (0 : ℂ) (rim x)) k).quasiMeasurePreserving.ae h1
  have := seed_prob (0 : ℂ) (rim x)
  have : IsProbabilityMeasure (densePoolLaw (0 : ℂ) (rim x)) := by unfold densePoolLaw; infer_instance
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)

theorem measurable_mem_joint : MeasurableSet {x : ℂ × S10.Layer | x.1 ∈ x.2.trace} := by
  have hb := TopologicalSpace.isBasis_countableBasis ℂ
  have e : {x : ℂ × S10.Layer | x.1 ∈ x.2.trace} = ⋂ O ∈ TopologicalSpace.countableBasis ℂ, {x | x.1 ∈ O}ᶜ ∪ {x | (x.2.trace ∩ O).Nonempty} := by
    ext x
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    refine ⟨fun h O _ => or_iff_not_imp_left.2 fun hh => ⟨x.1, h, not_not.1 hh⟩, fun h => ?_⟩
    have hc : IsClosed x.2.trace := x.2.closed.isClosed
    rw [← hc.closure_eq]
    refine (hb.mem_closure_iff).2 fun O hO hx => ?_
    rw [inter_comm]; exact (h O hO).resolve_left fun hh => hh hx
  rw [e]
  refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun O hO => ?_
  exact (measurable_fst (hb.isOpen hO).measurableSet).compl.union (measurable_snd (P201.meas_hit (hb.isOpen hO)))

/-- What the sampled ends and the field satisfy at the pole. -/
def MissPole (q : QuantumChart) (e : CallerEndpoints) (h : Fld dWin) : Prop :=
  (‖pl q‖ = 1 → AllFan (consList (pl q) e) h) ∧ (‖pl q‖ < 1 → pl q ∉ (S10.halfLayer dWin 0 h).trace)

theorem dense_cons {u : ℂ} {e : CallerEndpoints} (h : DenseList e) (hu : ‖u‖ = 1) (h1 : e.1 ≠ u) (h2 : ∀ k, e.2 k ≠ u) : DenseList (consList u e) := by
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h
  refine ⟨⟨a1, fun i j hij => ?_, fun i => ?_⟩, fun O hO hn => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exact absurd hij.symm (h2 j)
    · exact absurd hij (h2 i)
    · exact congrArg _ (a2 hij)
  · rcases i with _ | i
    · exact ⟨hu, h1.symm⟩
    · exact a3 i
  · obtain ⟨i, hi⟩ := a4 O hO hn; exact ⟨i + 1, hi⟩

theorem fresh_miss (h1 : S10.U6_1a) (h65 : S10.L6_5_crosscuts) (h65i : S10.L6_5_identification) (h65p : S10.L6_5_point) : FreshQ Far MissPole := by
  intro μ hμ hd
  have hF : S10.TwoValuedMap dWin 0 S10.heightGap S10.heightGap (S10.halfLayer dWin 0) := by
    have := P212.half_map h1 disk_dirichlet 0
    rwa [zero_mul] at this
  have hprob : IsProbabilityMeasure (gffLaw dWin (fun _ => (0 : ℝ))) :=
    N25_2.isProbabilityMeasure_gffLaw P226.adm_disk' (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)
  have mp : Measurable fun x : QuantumChart × CallerEndpoints => pl x.1 := measurable_pl.comp measurable_fst
  -- the pole on the rim
  let S : Set (QuantumChart × CallerEndpoints) := {x | ‖pl x.1‖ = 1}
  have hS : MeasurableSet S := measurableSet_eq_fun mp.norm measurable_const
  let c : QuantumChart × CallerEndpoints → CallerEndpoints := fun x => consList (pl x.1) x.2
  have hc : Measurable c := measurable_consList.comp (measurable_snd.prodMk mp)
  have k1 : ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), ‖pl w.1.1‖ = 1 → AllFan (consList (pl w.1.1) w.1.2) w.2 := by
    let ν := (μ.restrict S).map c
    have hd' : ∀ᵐ e ∂ν, DenseList e := by
      refine (ae_map_iff hc.aemeasurable measurable_denseList).2 ?_
      filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem hS] with x a b
      exact dense_cons a.2 b a.1.1 a.1.2
    have h2 := ae_prod_finite (gffLaw dWin (fun _ => 0)) (p := DenseList) (r := fun w => AllFan w.1 w.2) (fun ρ hρ hp => fresh_all h65 h65i h65p ρ hρ hp) ν hd'
    have e : ν.prod (gffLaw dWin (fun _ => 0)) = ((μ.restrict S).prod (gffLaw dWin (fun _ => 0))).map (Prod.map c id) := by
      rw [← Measure.map_prod_map _ _ hc measurable_id, Measure.map_id]
    rw [e] at h2
    have h3 := ae_of_ae_map (hc.prodMap measurable_id).aemeasurable h2
    have e2 : (μ.restrict S).prod (gffLaw dWin (fun _ => (0 : ℝ))) = (μ.prod (gffLaw dWin (fun _ => 0))).restrict (S ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e2] at h3
    exact (ae_imp_of_ae_restrict h3).mono fun w hw hn => hw ⟨hn, trivial⟩
  -- the pole inside
  have k2 : ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), ‖pl w.1.1‖ < 1 → pl w.1.1 ∉ (S10.halfLayer dWin 0 w.2).trace := by
    have mT : MeasurableSet {w : (QuantumChart × CallerEndpoints) × Fld dWin | ‖pl w.1.1‖ < 1 → pl w.1.1 ∉ (S10.halfLayer dWin 0 w.2).trace} := by
      have m1 : MeasurableSet {w : (QuantumChart × CallerEndpoints) × Fld dWin | ‖pl w.1.1‖ < 1} := measurableSet_lt (mp.comp measurable_fst).norm measurable_const
      have m2 : MeasurableSet {w : (QuantumChart × CallerEndpoints) × Fld dWin | pl w.1.1 ∈ (S10.halfLayer dWin 0 w.2).trace} :=
        ((mp.comp measurable_fst).prodMk (hF.1.comp measurable_snd)) measurable_mem_joint
      exact m1.imp m2.compl
    refine (Measure.ae_prod_iff_ae_ae mT).2 (ae_of_all _ fun x => ?_)
    by_cases hx : ‖pl x.1‖ < 1
    · have hm : pl x.1 ∈ dWin := by
        have : pl x.1 ∈ points dWin := P88.mem_disk.2 hx
        exact this
      have h3 := P201.point_null P201.bd_dWin S10.heightGap_pos S10.heightGap_pos hF.2 hm
      have h4 := ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable h3
      exact h4.mono fun h hh _ => hh
    · exact ae_of_all _ fun h hh => absurd hh hx
  filter_upwards [k1, k2] with w a b using ⟨a, b⟩

/-- **The sampled paths miss the pole.** -/
theorem miss_pole (I : Inp) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → ∀ k, pole ∉ ((slotFan ∅ d w s n).P (targetPoint w s n k)).trace := by
  have h1 : ∀ᵐ w ∂Q, ∀ s n, (Present d w.1 s n → ‖(w.2 s n).2 0‖ = 1 → MissPole (w.1.quantum s n) (w.2 s n) (field0 d w.1 s n)) ∧
      (Present d w.1 s n → ‖(w.2 s n).2 0‖ = 1 → FanLayer (w.2 s n) (field0 d w.1 s n)) ∧
      (w.1, w.2 s n) ∉ {x : ComparisonBase × CallerEndpoints | P228.CircleGood (rim (x.1.quantum s n)) ∧ (x.1.quantum s n, x.2) ∉ Far} :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n =>
    (sampledQ I.li measurable_far (fresh_miss I.a I.cr I.id I.pt) hP hQ s n far_ae).and ((sampled I.li (fresh_layer I.cr I.id) hP hQ s n).and
      (ae_caller hQ s n (by
        have m := measurable_quantum s n
        have m1 : MeasurableSet {x : ComparisonBase × CallerEndpoints | P228.CircleGood (rim (x.1.quantum s n))} :=
          (measurable_disk.snd.snd.comp (m.comp measurable_fst)) P228.measurableSet_circleGood
        have m2 : MeasurableSet {x : ComparisonBase × CallerEndpoints | (x.1.quantum s n, x.2) ∈ Far} := ((m.comp measurable_fst).prodMk measurable_snd) measurable_far
        exact m1.inter m2.compl) (ae_of_all _ fun b => by
        by_cases hb : P228.CircleGood (rim (b.quantum s n))
        · exact (far_ae _ hb).mono fun e he hh => hh.2 he
        · exact ae_of_all _ fun e hh => hb hh.1)))
  filter_upwards [h1, slot_ae I hP hQ] with w g1 g2 s n hp k hk
  have H := (g2 s n hp).all.ok
  have hF := callerMap H.valid
  have h0 : ‖(w.2 s n).2 0‖ = 1 := (H.disc.dense.1.2.2 0).1
  obtain ⟨a1, a2, a3⟩ := g1 s n
  have hfar : (w.1.quantum s n, w.2 s n) ∈ Far := by_contra fun hh => a3 ⟨H.rim, hh⟩
  have fk := path_facts H.disc (test_good (w.2 s n) (field0 d w.1 s n) k)
  rw [test_path H k] at hk
  obtain ⟨z, hz, e⟩ := (map_trace' hF fk.2.2.2.1).subset hk
  have hzc := fk.2.2.2.1 hz
  rw [N78Ray.closure_disc] at hzc
  obtain ⟨v, hv, rfl⟩ := hzc
  have hv1 : ‖v‖ ≤ 1 := by simpa using hv
  have hpl : pl (w.1.quantum s n) = v := by
    unfold pl
    rw [← e]
    exact P223.inv'_embed H.valid.2.1 (by rw [show closure IGBlueprint.D = Metric.closedBall 0 1 from P223.cB_eq, mem_closedBall_zero_iff]; exact hv1)
  rcases hv1.lt_or_eq with h | h
  · obtain ⟨g, hg, hgz⟩ := disc_onE H.disc (test_good _ _ k) hz ⟨v, mem_ball_zero_iff.2 h, rfl⟩
    have h5 : pt v ∈ openFan (fan0 (w.2 s n) (field0 d w.1 s n)) := ⟨g, hg, hgz⟩
    rw [show openFan _ = _ from a2 hp h0] at h5
    obtain ⟨v', hv', e'⟩ := h5
    have h6 := (a1 hp h0).2 (by rw [hpl]; exact h)
    rw [hpl] at h6
    exact h6 (OnePoint.coe_injective e' ▸ hv'.1)
  · have h6 := (a1 hp h0).1 (by rw [hpl]; exact h)
    rw [hpl] at h6
    exact disc_off H.disc (Or.inr h6) (test_good _ _ k) (fun e5 => hfar.2 k (by rw [hpl]; exact e5.symm)) hz

end CriticalFK.P227
#print axioms CriticalFK.P227.miss_pole
