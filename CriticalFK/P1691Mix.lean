import CriticalFK.P1691Volume

/-! P1691: joint law of the volume of a disk and of what the root shows; one independent piece makes a prescribed volume rare. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1691
open I01 S48 P798 P960 P480

/-- One coordinate of a product law, drawn again. -/
theorem redraw {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (e : ℕ) :
    Measurable (fun p : X × (ℕ → X) => Function.update p.2 e p.1) ∧
    Measure.infinitePi μ = ((μ e).prod (Measure.infinitePi μ)).map (fun p => Function.update p.2 e p.1) := by
  have hF : Measurable (fun p : X × (ℕ → X) => Function.update p.2 e p.1) := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = e
    · subst h; simpa using measurable_fst
    · have e : (fun p : X × (ℕ → X) => Function.update p.2 e p.1 i) = fun p => p.2 i := funext fun p => Function.update_of_ne h _ _
      rw [e]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hF, ?_⟩
  symm
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpre : (fun p : X × (ℕ → X) => Function.update p.2 e p.1) ⁻¹' (Set.pi ↑s t) =
      (if e ∈ s then t e else univ) ×ˢ Set.pi ↑(s.erase e) t := by
    ext ⟨x, Y⟩
    simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · split_ifs with h0
        · simpa using h e h0
        · trivial
      · simpa [Function.update_of_ne hi.1] using h i hi.2
    · rintro ⟨h0, h1⟩ i hi
      by_cases hii : i = e
      · subst hii; simpa [hi] using h0
      · simpa [Function.update_of_ne hii] using h1 i ⟨hii, hi⟩
  rw [Measure.map_apply hF (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i)]
  by_cases h0 : e ∈ s
  · rw [ite_eq_left h0, ← Finset.mul_prod_erase s _ h0]
  · rw [ite_eq_right h0, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

theorem total_measurable (w : List F14.Step) : Measurable (total w) := by
  unfold total
  exact measurable_const.add (Finset.measurable_sum _ fun i _ => (Measurable.of_discrete (f := vol)).comp (measurable_pi_apply i))

/-- One independent piece makes a prescribed total volume rare. -/
theorem piece_bound {w : List F14.Step} {b : S08.SideLengths} {e : ℕ} (he : e < w.length) {M : ℝ≥0∞} (h0 : M ≠ ⊤)
    {v : ℕ} (hM : ∀ j ≤ v, crit ((S08.childPerimeters b w)[e]?.getD 0) {D | vol D = j} ≤ M) {C : Set (ℕ → S08.Filling)} (mC : MeasurableSet C)
    (hC : ∀ f D, Function.update f e D ∈ C ↔ f ∈ C) :
    Measure.infinitePi (fillLaw b w) {f | total w f = v ∧ f ∈ C} ≤ M * Measure.infinitePi (fillLaw b w) C := by
  obtain ⟨hF, h⟩ := redraw (fillLaw b w) e
  have m1 : MeasurableSet {f | total w f = v ∧ f ∈ C} := (total_measurable w (measurableSet_singleton v)).inter mC
  have hl : fillLaw b w e = crit ((S08.childPerimeters b w)[e]?.getD 0) := by unfold fillLaw; rw [ite_eq_right he.ne]
  conv_lhs => rw [h]
  rw [Measure.map_apply hF m1, Measure.prod_apply_symm (hF m1), ← setLIntegral_one, ← lintegral_indicator mC, ← lintegral_const_mul' _ _ h0]
  refine lintegral_mono fun f => ?_
  by_cases hf : f ∈ C
  · rw [indicator_of_mem hf, mul_one, hl]
    let r := (w.map opened).sum + ∑ i ∈ (Finset.range (w.length + 1)).erase e, vol (f i)
    refine (measure_mono (t := {D | vol D = v - r}) ?_).trans (hM (v - r) (Nat.sub_le _ _))
    intro D hD
    have h1 : total w (Function.update f e D) = v := hD.1
    have h2 : total w (Function.update f e D) = r + vol D := by
      unfold total
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 (by omega : e < w.length + 1)), Function.update_self, ← add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    change vol D = v - r
    omega
  · rw [indicator_of_notMem hf]
    have h2 : (fun x : S08.Filling => (x, f)) ⁻¹' ((fun p : S08.Filling × (ℕ → S08.Filling) => Function.update p.2 e p.1) ⁻¹' {f | total w f = v ∧ f ∈ C}) = ∅ :=
      eq_empty_of_forall_notMem fun D hD => hf ((hC f D).1 hD.2)
    rw [h2, measure_empty]; exact zero_le

/-- Volume, word and pieces at fixed root numbers. -/
theorem route_volume (h : P800.PhysicalRouteLaw) {k s t : ℕ} (hk : 2 ≤ k) (hs : s < k) (ht : t < k) (hst : s ≠ t) (z : Numbers)
    {A : Set (P800.Observation × P800.Fillings)} (hA : MeasurableSet A) (S : Set ℕ) :
    ∫⁻ D, {D : S03.Disk k | S03.diskVolume D ∈ S}.indicator (fun D => seedsLaw {u | glue k s t z (P800.routeReadout ⟨k,D⟩ s t u) ∈ A}) D ∂S03.criticalDisk k =
      runLaw (P800.canonicalSplit k s t) {y | total y.1 y.2 ∈ S ∧ glue k s t z (P800.dropSurvivor y) ∈ A} := by
  have hp := canonicalSplit_perimeter hs ht hst
  have hglue : Measurable (glue k s t z) := (glue_measurable k s t).comp measurable_prodMk_left
  have hC : MeasurableSet (glue k s t z ⁻¹' A) := hglue hA
  set b := P800.canonicalSplit k s t with hb
  let g : S03.Disk k → ℝ≥0∞ := fun E => {D : S03.Disk k | S03.diskVolume D ∈ S}.indicator
    (fun E => P480.seqLaw {v | P800.detachedEx b (⟨k,E⟩,v) ∈ glue k s t z ⁻¹' A}) E
  have h1 (D : S03.Disk k) : {D : S03.Disk k | S03.diskVolume D ∈ S}.indicator (fun D => seedsLaw {u | glue k s t z (P800.routeReadout ⟨k,D⟩ s t u) ∈ A}) D =
      g ((reroot D s).getD D) := by
    have hv : S03.diskVolume ((reroot D s).getD D) = S03.diskVolume D := rer_volume (P651.reroot_spec D s)
    have hm : Measurable (fun v => P800.detachedEx (P800.canonicalSplit k s t) (P800.rerootF ⟨k,D⟩ s,v)) :=
      (P800.detachedEx_measurable _).comp measurable_prodMk_left
    have h2 := Measure.map_apply (μ := seedsLaw) (P800.routeReadout_measurable ⟨k,D⟩ s t) hC
    rw [h k hk D s t hs ht hst,Measure.map_apply hm hC] at h2
    by_cases hD : S03.diskVolume D ∈ S
    · rw [indicator_of_mem (show D ∈ {D : S03.Disk k | S03.diskVolume D ∈ S} from hD)]
      dsimp only [g]
      rw [indicator_of_mem (show (reroot D s).getD D ∈ {D : S03.Disk k | S03.diskVolume D ∈ S} from by change S03.diskVolume _ ∈ S; rw [hv]; exact hD)]
      exact h2.symm
    · rw [indicator_of_notMem (show D ∉ {D : S03.Disk k | S03.diskVolume D ∈ S} from hD)]
      dsimp only [g]
      rw [indicator_of_notMem (show (reroot D s).getD D ∉ {D : S03.Disk k | S03.diskVolume D ∈ S} from by change S03.diskVolume _ ∉ S; rw [hv]; exact hD)]
  let T : Set Sample := {x | vol x.1 ∈ S ∧ P800.detachedEx b x ∈ glue k s t z ⁻¹' A}
  have mT : MeasurableSet T := (measurable_fst (MeasurableSet.of_discrete (s := {D : S08.Filling | vol D ∈ S}))).inter (P800.detachedEx_measurable b hC)
  let R : Set (List F14.Step × P800.Fillings) := {y | total y.1 y.2 ∈ S ∧ glue k s t z (P800.dropSurvivor y) ∈ A}
  have mt : Measurable fun y : List F14.Step × P800.Fillings => total y.1 y.2 := measurable_from_prod_countable_right fun w => total_measurable w
  have mR : MeasurableSet R := (mt (MeasurableSet.of_discrete (s := S))).inter (P800.dropSurvivor_measurable hC)
  calc
    _ = ∫⁻ D, g ((reroot D s).getD D) ∂S03.criticalDisk k := lintegral_congr h1
    _ = ∫⁻ D, g D ∂S03.criticalDisk k := by
      conv_rhs => rw [← P651.RootsFree_of.1 k s]
      rw [lintegral_map (measurable_of_countable g) (measurable_of_countable _)]
    _ = P480.sampleLaw k T := by
      rw [P480.sampleLaw,Measure.prod_apply mT,P480.crit, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
      refine lintegral_congr fun D => ?_
      dsimp only [g]
      by_cases hD : S03.diskVolume D ∈ S
      · rw [indicator_of_mem (show D ∈ {D : S03.Disk k | S03.diskVolume D ∈ S} from hD)]
        congr 1; ext v; exact (and_iff_right hD).symm
      · rw [indicator_of_notMem (show D ∉ {D : S03.Disk k | S03.diskVolume D ∈ S} from hD)]
        exact (measure_mono_null (t := ∅) (fun v hv => hD hv.1) measure_empty).symm
    _ = runLaw b R := by
      rw [← P480.core b, Measure.map_apply (measurable_of_countable _) mR, Measure.map_apply (ex_measurable b) .of_discrete, hp]
      refine measure_congr ?_
      filter_upwards [sample_per k] with x hx
      have hf := ex_full (b := b) (x := x) (by rw [hx, hp])
      obtain ⟨h3, h4⟩ := full_volume hf
      have h5 : total (asSeq (ex b x)).1 (asSeq (ex b x)).2 = vol x.1 := by
        rw [h3]; exact total_seq h4
      apply propext
      change (vol x.1 ∈ S ∧ P800.dropSurvivor (asSeq (ex b x)) ∈ _) ↔ (total (asSeq (ex b x)).1 (asSeq (ex b x)).2 ∈ S ∧ _)
      rw [h5]; rfl

/-- **Volume and root together.** -/
theorem fan_volume (h : P800.PhysicalRouteLaw) {k : ℕ} (hk : 2 ≤ k) {w : P657.Window} (hw : P657.ValidWindow k w)
    {A : Set (P800.Observation × P800.Fillings)} (hA : MeasurableSet A) (S : Set ℕ) :
    fanLaw k {x | vol x.1 ∈ S ∧ (P800.observation w x,P657.fillings w x) ∈ A} = ∫⁻ z,
      runLaw (P800.canonicalSplit k (sourceSlot k w z) (targetSlot k w z)) {y | total y.1 y.2 ∈ S ∧
        glue k (sourceSlot k w z) (targetSlot k w z) z (P800.dropSurvivor y) ∈ A} ∂numbersLaw := by
  have hf := (P800.observation_measurable w).prodMk (P800.fillings_measurable w)
  have mE : MeasurableSet {x : FanInput | vol x.1 ∈ S ∧ (P800.observation w x,P657.fillings w x) ∈ A} :=
    (measurable_fst (MeasurableSet.of_discrete (s := {D : S08.Filling | vol D ∈ S}))).inter (hf hA)
  rw [fanLaw,Measure.prod_apply mE, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  let F : S03.Disk k → Numbers → ℝ≥0∞ := fun D z => {D : S03.Disk k | S03.diskVolume D ∈ S}.indicator (fun D => seedsLaw {u | shown k w ⟨k,D⟩ z u ∈ A}) D
  have mF : ∀ D, Measurable (F D) := fun D => by
    by_cases hD : D ∈ {D : S03.Disk k | S03.diskVolume D ∈ S}
    · simp only [F, indicator_of_mem hD]; exact section_measurable ⟨k,D⟩ hA
    · simp only [F, indicator_of_notMem hD]; exact measurable_const
  calc
    _ = ∫⁻ D, ∫⁻ z, F D z ∂numbersLaw ∂S03.criticalDisk k := by
      refine lintegral_congr fun D => ?_
      by_cases hD : D ∈ {D : S03.Disk k | S03.diskVolume D ∈ S}
      · simp only [F, indicator_of_mem hD]
        rw [← fibre hk hw D hA]
        congr 1; ext u; exact and_iff_right hD
      · simp only [F, indicator_of_notMem hD, lintegral_zero]
        exact measure_mono_null (t := ∅) (fun u hu => hD hu.1) measure_empty
    _ = ∫⁻ z, ∫⁻ D, F D z ∂S03.criticalDisk k ∂numbersLaw := by
      apply lintegral_lintegral_swap
      exact (measurable_from_prod_countable_right mF).aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [good_ae hk hw] with z hz
      obtain ⟨h1,h2,h3⟩ := targetSlot_spec hz
      exact route_volume h hk h1 h2 h3 z hA S

/-- **A prescribed volume is rare**, whatever the root shows without the filling number e, if this filling has a perimeter in the set `P`. -/
theorem root_bound (h : P800.PhysicalRouteLaw) {k : ℕ} (hk : 2 ≤ k) {w : P657.Window} (hw : P657.ValidWindow k w) (e : P657.Word → ℕ) {P : Set ℕ}
    {M : ℝ≥0∞} (h0 : M ≠ ⊤) {v : ℕ} (hM : ∀ p ∈ P, ∀ j ≤ v, crit p {D | vol D = j} ≤ M) {G : Set (P800.Observation × P800.Fillings)} (mG : MeasurableSet G)
    (h1 : ∀ q f, (q, f) ∈ G → e q.1 < q.1.2.length ∧ (S08.childPerimeters q.1.1 q.1.2)[e q.1]?.getD 0 ∈ P)
    (h2 : ∀ q f D, (q, Function.update f (e q.1) D) ∈ G ↔ (q, f) ∈ G) :
    fanLaw k {x | vol x.1 = v ∧ (P800.observation w x,P657.fillings w x) ∈ G} ≤
      M * fanLaw k {x | (P800.observation w x,P657.fillings w x) ∈ G} := by
  have e1 := fan_volume h hk hw mG {v}
  have e2 := fan_volume h hk hw mG univ
  simp only [mem_univ, true_and, mem_singleton_iff] at e1 e2
  rw [e1, e2, ← lintegral_const_mul' _ _ h0]
  refine lintegral_mono fun z => ?_
  set s := sourceSlot k w z
  set t := targetSlot k w z
  set b := P800.canonicalSplit k s t
  have hglue : Measurable (glue k s t z) := (glue_measurable k s t).comp measurable_prodMk_left
  have mC : MeasurableSet {y | glue k s t z (P800.dropSurvivor y) ∈ G} := P800.dropSurvivor_measurable (hglue mG)
  have mt : Measurable fun y : List F14.Step × P800.Fillings => total y.1 y.2 := measurable_from_prod_countable_right fun w => total_measurable w
  have mE : MeasurableSet {y : List F14.Step × P800.Fillings | total y.1 y.2 = v ∧ glue k s t z (P800.dropSurvivor y) ∈ G} := (mt (measurableSet_singleton v)).inter mC
  rw [runLaw, Measure.bind_apply mE (measurable_of_countable _).aemeasurable,
    Measure.bind_apply mC (measurable_of_countable _).aemeasurable, ← lintegral_const_mul' _ _ h0]
  refine lintegral_mono fun l => ?_
  rw [Measure.map_apply measurable_prodMk_left mE, Measure.map_apply measurable_prodMk_left mC]
  set C : Set P800.Fillings := Prod.mk l ⁻¹' {y | glue k s t z (P800.dropSurvivor y) ∈ G}
  by_cases hC0 : C = ∅
  · refine (measure_mono_null (t := C) (fun f hf => hf.2) (by rw [hC0]; exact measure_empty)).le.trans zero_le
  obtain ⟨f0, hf0⟩ := nonempty_iff_ne_empty.2 hC0
  obtain ⟨h3, h4⟩ := h1 _ _ hf0
  have h3 : e (b, l) < l.length := h3
  refine piece_bound h3 h0 (hM _ h4) (measurable_prodMk_left mC) (fun f D => ?_)
  have h5 : P800.pad l.length (Function.update f (e (b, l)) D) = Function.update (P800.pad l.length f) (e (b, l)) D := by
    funext i
    unfold P800.pad
    by_cases hi : i = e (b, l)
    · subst hi; simp [h3]
    · simp [Function.update_of_ne hi]
  change ((((b, l), z), P800.pad l.length (Function.update f (e (b, l)) D)) : P800.Observation × P800.Fillings) ∈ G ↔ (((b, l), z), P800.pad l.length f) ∈ G
  rw [h5]
  exact h2 _ _ _

end CriticalFK.P1691
