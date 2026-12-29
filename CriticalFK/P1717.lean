import CriticalFK.P1717Main

/-! P1717, part 3: **`P650.Gap1`**: path and classes of the pieces are measurable, and given the path the classes are independent classes of critical
disks of length 1. Rectangles: the labels are split into used and unused ones; used labels by `pay_int`, unused labels have the spare disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1717
open S07 (CornerPath MatchedJumps)
open P475 (lbl lpick)
open P650 (clsLaw inpLaw extLaw law Smp Ext path pc rt)

theorem fst_ae {p : P650.Inp → Prop} (h : ∀ᵐ v ∂inpLaw, p v) : ∀ᵐ w ∂law, p w.1 := P650.pres_inp.quasiMeasurePreserving.ae h

/-- The test at the class of the piece `k`. -/
def ind (t : ℕ → Set S05.D) (k : ℕ) (w : Smp) : ℝ≥0∞ := (t k).indicator 1 (rt w k)
/-- The test at the spare disk `k`. -/
def spare (t : ℕ → Set S05.D) (k : ℕ) (x : Ext) : ℝ≥0∞ := (t k).indicator 1 (P107.root 2 (x k).1)

theorem meas_cl (k : ℕ) : Measurable fun x : Ext => P107.root 2 (x k).1 := (P107.measurable_root 2).comp (measurable_pi_apply k).fst

theorem meas_spare {t : ℕ → Set S05.D} (mt : ∀ k, MeasurableSet (t k)) (k : ℕ) : Measurable (spare t k) :=
  (measurable_one.indicator (mt k)).comp (meas_cl k)

theorem prod_ind (T : Finset ℕ) (t : ℕ → Set S05.D) (y : ℕ → S05.D) :
    ∏ k ∈ T, (t k).indicator (1 : S05.D → ℝ≥0∞) (y k) = (Set.pi (T : Set ℕ) t).indicator 1 y := by
  by_cases h : y ∈ Set.pi (T : Set ℕ) t
  · rw [indicator_of_mem h]
    exact Finset.prod_eq_one fun k hk => indicator_of_mem (h k hk) _
  · rw [indicator_of_notMem h]
    obtain ⟨k, hk, hn⟩ : ∃ k ∈ T, y k ∉ t k := by
      by_contra hc; push Not at hc; exact h fun k hk => hc k hk
    exact Finset.prod_eq_zero hk (indicator_of_notMem hn _)

/-- **Unused labels.** -/
theorem spare_int {t : ℕ → Set S05.D} (mt : ∀ k, MeasurableSet (t k)) (T : Finset ℕ) :
    ∫⁻ x, ∏ k ∈ T, spare t k x ∂extLaw = ∏ k ∈ T, clsLaw (t k) := by
  have q : MeasurePreserving (fun x : Ext => fun k => P107.root 2 (x k).1) extLaw (Measure.infinitePi fun _ : ℕ => clsLaw) := by
    refine ⟨Measurable.of_eval meas_cl, ?_⟩
    have m : Measurable fun z : S05.D × (unitInterval × Fld dWin) => P107.root 2 z.1 := (P107.measurable_root 2).comp measurable_fst
    refine (Measure.infinitePi_map_pi (μ := fun _ : ℕ => (S05.K 2 1).prod ((volume : Measure unitInterval).prod (S44.levelLaw 0)))
      (f := fun _ => fun z => P107.root 2 z.1) fun _ => m).trans (congrArg _ (funext fun _ => ?_))
    exact (Measure.map_map (P107.measurable_root 2) measurable_fst).symm.trans (congrArg (Measure.map (P107.root 2)) measurePreserving_fst.map_eq)
  have mS : MeasurableSet (Set.pi (T : Set ℕ) t) := MeasurableSet.pi T.countable_toSet fun k _ => mt k
  have e : ∀ x : Ext, ∏ k ∈ T, spare t k x = (Set.pi (T : Set ℕ) t).indicator (1 : (ℕ → S05.D) → ℝ≥0∞) fun k => P107.root 2 (x k).1 := fun x =>
    prod_ind T t fun k => P107.root 2 (x k).1
  simp only [e]
  rw [q.lintegral_comp (measurable_one.indicator mS), lintegral_indicator_one mS, Measure.infinitePi_pi _ fun k _ => mt k]

theorem ind_meas (I : P475.Inp) (hc : S44.Q17_clock) {t : ℕ → Set S05.D} (mt : ∀ k, MeasurableSet (t k)) (k : ℕ) : AEMeasurable (ind t k) law := by
  have h1 := (pay_meas I mt {k} (P475.meas_lbl k) fun v hv j hj => by rw [Finset.mem_singleton.1 hj]; exact hv).comp_quasiMeasurePreserving
    P650.pres_inp.quasiMeasurePreserving
  have h2 : AEMeasurable (fun w : Smp => (lbl k)ᶜ.indicator (1 : CornerPath → ℝ≥0∞) (pI w.1)) law :=
    ((measurable_one.indicator (P475.meas_lbl k).compl).comp_aemeasurable (pI_meas I hc)).comp_quasiMeasurePreserving
      P650.pres_inp.quasiMeasurePreserving
  have h3 : AEMeasurable (fun w : Smp => spare t k w.2) law := ((meas_spare mt k).comp measurable_snd).aemeasurable
  refine (h1.add (h2.mul h3)).congr ?_
  filter_upwards [fst_ae (reg_ae hc)] with w hw
  show (pI ⁻¹' lbl k).indicator (fun v => ∏ j ∈ {k}, pay t j v) w.1 + (lbl k)ᶜ.indicator (1 : CornerPath → ℝ≥0∞) (pI w.1) * spare t k w.2 = ind t k w
  by_cases h : pI w.1 ∈ lbl k
  · rw [indicator_of_mem (show w.1 ∈ pI ⁻¹' lbl k from h), indicator_of_notMem (show pI w.1 ∉ (lbl k)ᶜ from fun h' => h' h), zero_mul, add_zero, Finset.prod_singleton]
    exact (pay_eq hw.1 h).symm
  · rw [indicator_of_notMem (show w.1 ∉ pI ⁻¹' lbl k from h), indicator_of_mem (show pI w.1 ∈ (lbl k)ᶜ from h), zero_add, Pi.one_apply, one_mul]
    unfold ind; rw [unused_eq h]; rfl

theorem rt_meas (I : P475.Inp) (hc : S44.Q17_clock) (k : ℕ) : AEMeasurable (fun w => rt w k) law := by
  have := P650.standard_D
  refine NullMeasurable.aemeasurable fun A mA => ?_
  have h := (ind_meas I hc (t := fun _ => A) (fun _ => mA) k).nullMeasurableSet_preimage (measurableSet_singleton 1)
  convert h using 1
  ext w
  show rt w k ∈ A ↔ A.indicator (1 : S05.D → ℝ≥0∞) (rt w k) = 1
  by_cases hw : rt w k ∈ A <;> simp [hw]

/-- The integral of the tests with labels in `s` over an event of the path. -/
def J (t : ℕ → Set S05.D) (s : Finset ℕ) (B : Set CornerPath) : ℝ≥0∞ := ∫⁻ w, B.indicator 1 (pI w.1) * ∏ k ∈ s, ind t k w ∂law

theorem J_meas (I : P475.Inp) (hc : S44.Q17_clock) {t : ℕ → Set S05.D} (mt : ∀ k, MeasurableSet (t k)) (s : Finset ℕ) {B : Set CornerPath}
    (mB : MeasurableSet B) : AEMeasurable (fun w : Smp => B.indicator (1 : CornerPath → ℝ≥0∞) (pI w.1) * ∏ k ∈ s, ind t k w) law :=
  (((measurable_one.indicator mB).comp_aemeasurable (pI_meas I hc)).comp_quasiMeasurePreserving P650.pres_inp.quasiMeasurePreserving).mul
    (Finset.aemeasurable_fun_prod s fun k _ => ind_meas I hc mt k)

/-- All labels are decided on `B`. -/
theorem J_decided (I : P475.Inp) (hc : S44.Q17_clock) {t : ℕ → Set S05.D} (mt : ∀ k, MeasurableSet (t k)) (s : Finset ℕ) {B : Set CornerPath}
    (mB : MeasurableSet B) (h : ∀ k ∈ s, B ⊆ lbl k ∨ B ⊆ (lbl k)ᶜ) : J t s B = inpLaw (pI ⁻¹' B) * ∏ k ∈ s, clsLaw (t k) := by
  set S := s.filter fun k => B ⊆ lbl k
  set T := s.filter fun k => ¬ B ⊆ lbl k
  have uS : B ⊆ used S := fun v hv k hk => (Finset.mem_filter.1 hk).2 hv
  have e : ∀ᵐ w ∂law, B.indicator (1 : CornerPath → ℝ≥0∞) (pI w.1) * ∏ k ∈ s, ind t k w =
      (pI ⁻¹' B).indicator (fun v => ∏ k ∈ S, pay t k v) w.1 * ∏ k ∈ T, spare t k w.2 := by
    filter_upwards [fst_ae (reg_ae hc)] with w hw
    by_cases hv : pI w.1 ∈ B
    · rw [indicator_of_mem hv, indicator_of_mem (show w.1 ∈ pI ⁻¹' B from hv), Pi.one_apply, one_mul,
        ← Finset.prod_filter_mul_prod_filter_not s fun k => B ⊆ lbl k]
      congr 1
      · exact Finset.prod_congr rfl fun k hk => pay_eq hw.1 (uS hv k hk)
      · refine Finset.prod_congr rfl fun k hk => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
        unfold ind; rw [unused_eq ((h k h1).resolve_left h2 hv)]; rfl
    · rw [indicator_of_notMem hv, indicator_of_notMem (show w.1 ∉ pI ⁻¹' B from hv), zero_mul, zero_mul]
  unfold J
  rw [lintegral_congr_ae e]
  unfold law
  rw [lintegral_prod_mul (pay_meas I mt S mB uS) (Finset.measurable_fun_prod T fun k _ => meas_spare mt k).aemeasurable, pay_int I hc mt S mB uS,
    spare_int mt T, mul_assoc, Finset.prod_filter_mul_prod_filter_not s fun k => B ⊆ lbl k]

/-- **Rectangles.** Induction on the labels `u` which are not decided on `B`. -/
theorem J_eq (I : P475.Inp) (hc : S44.Q17_clock) {t : ℕ → Set S05.D} (mt : ∀ k, MeasurableSet (t k)) (s : Finset ℕ) (u : Finset ℕ) :
    ∀ {B : Set CornerPath}, MeasurableSet B → (∀ k ∈ s, k ∉ u → B ⊆ lbl k ∨ B ⊆ (lbl k)ᶜ) → J t s B = inpLaw (pI ⁻¹' B) * ∏ k ∈ s, clsLaw (t k) := by
  induction u using Finset.induction_on with
  | empty => exact fun mB h => J_decided I hc mt s mB fun k hk => h k hk (Finset.notMem_empty k)
  | insert a u _ ih =>
    intro B mB h
    have m1 := mB.inter (P475.meas_lbl a)
    have m2 := mB.diff (P475.meas_lbl a)
    have h1 := ih m1 fun k hk hu => by
      by_cases ha : k = a
      · exact .inl (ha ▸ inter_subset_right)
      · exact (h k hk (by simp [ha, hu])).imp inter_subset_left.trans inter_subset_left.trans
    have h2 := ih m2 fun k hk hu => by
      by_cases ha : k = a
      · exact .inr (ha ▸ fun _ hv => hv.2)
      · exact (h k hk (by simp [ha, hu])).imp sdiff_subset.trans sdiff_subset.trans
    have e : J t s B = J t s (B ∩ lbl a) + J t s (B \ lbl a) := by
      unfold J
      rw [← lintegral_add_left' (J_meas I hc mt s m1)]
      refine lintegral_congr fun w => ?_
      rw [← add_mul]
      congr 1
      by_cases b1 : pI w.1 ∈ B <;> by_cases b2 : pI w.1 ∈ lbl a <;> simp [b1, b2]
    have nl : NullMeasurableSet (pI ⁻¹' lbl a) inpLaw := (pI_meas I hc).nullMeasurableSet_preimage (P475.meas_lbl a)
    rw [e, h1, h2, ← add_mul]
    congr 1
    exact measure_inter_add_sdiff₀ (pI ⁻¹' B) nl

theorem roots_law (I : P475.Inp) (hc : S44.Q17_clock) :
    law.map (fun w => (path w, rt w)) = (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => clsLaw) := by
  have aP : AEMeasurable pI inpLaw := pI_meas I hc
  have aQ : AEMeasurable (fun w : Smp => pI w.1) law := aP.comp_quasiMeasurePreserving P650.pres_inp.quasiMeasurePreserving
  have aR : AEMeasurable (fun w : Smp => (pI w.1, rt w)) law := aQ.prodMk (AEMeasurable.of_eval (rt_meas I hc))
  rw [← pI_law I hc]
  have pX : IsProbabilityMeasure (inpLaw.map pI) := (Measure.isProbabilityMeasure_map_iff aP).2 inferInstance
  show law.map (fun w => (pI w.1, rt w)) = _
  have key : ∀ (B : Set CornerPath), MeasurableSet B → ∀ (s : Finset ℕ) (t : ℕ → Set S05.D), (∀ k, MeasurableSet (t k)) →
      law.map (fun w => (pI w.1, rt w)) (B ×ˢ Set.pi (s : Set ℕ) t) = inpLaw.map pI B * ∏ k ∈ s, clsLaw (t k) := by
    intro B mB s t mt
    have mS : MeasurableSet (B ×ˢ Set.pi (s : Set ℕ) t) := mB.prod (MeasurableSet.pi s.countable_toSet fun k _ => mt k)
    rw [Measure.map_apply_of_aemeasurable aP mB, ← J_eq I hc mt s s mB fun k hk hn => absurd hk hn, Measure.map_apply_of_aemeasurable aR mS,
      ← lintegral_indicator_one₀ (aR.nullMeasurableSet_preimage mS)]
    refine lintegral_congr fun w => ?_
    show _ = _ * ∏ k ∈ s, (t k).indicator (1 : S05.D → ℝ≥0∞) (rt w k)
    rw [prod_ind]
    by_cases b1 : pI w.1 ∈ B <;> by_cases b2 : rt w ∈ Set.pi (s : Set ℕ) t <;> simp only [indicator, mem_preimage, mem_prod, b1, b2] <;> simp
  symm
  refine Measure.prod_eq fun B C mB mC => ?_
  by_cases h0 : inpLaw.map pI B = 0
  · rw [h0, zero_mul]
    have h1 := key B mB ∅ (fun _ => univ) fun _ => MeasurableSet.univ
    rw [h0, zero_mul] at h1
    exact measure_mono_null (prod_mono_right fun _ _ => by simp) h1
  · -- the law of the classes on the event `B`, normalized
    have hT : inpLaw.map pI B ≠ ⊤ := measure_ne_top _ _
    let N : Measure (ℕ → S05.D) := (inpLaw.map pI B)⁻¹ • ((law.map fun w => (pI w.1, rt w)).restrict (B ×ˢ univ)).map Prod.snd
    have hN : ∀ {A : Set (ℕ → S05.D)}, MeasurableSet A → N A = (inpLaw.map pI B)⁻¹ * law.map (fun w => (pI w.1, rt w)) (B ×ˢ A) := by
      intro A mA
      show (inpLaw.map pI B)⁻¹ * (((law.map fun w => (pI w.1, rt w)).restrict (B ×ˢ univ)).map Prod.snd) A = _
      rw [Measure.map_apply measurable_snd mA, Measure.restrict_apply (measurable_snd mA)]
      congr 2
      ext z; simp [and_comm]
    have e : N = Measure.infinitePi fun _ : ℕ => clsLaw := by
      refine Measure.eq_infinitePi (μ := fun _ : ℕ => clsLaw) fun s t mt => ?_
      rw [hN (MeasurableSet.pi s.countable_toSet fun k _ => mt k), key B mB s t mt, ← mul_assoc, ENNReal.inv_mul_cancel h0 hT, one_mul]
    rw [← e, hN mC, ← mul_assoc, ENNReal.mul_inv_cancel h0 hT, one_mul]

/-- **`P650.Gap1`**: path and classes of the pieces. -/
theorem Gap1_of (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.TourUnique) (h3 : CriticalFK.S44.Q13_fresh) (h4 : CriticalFK.S44.Q17_return)
    (h5 : CriticalFK.S44.Q17_clock) : CriticalFK.P650.Gap1 := by
  have I := inp_of h1 h2 h3 h4
  exact ⟨(pI_meas I h5).comp_quasiMeasurePreserving P650.pres_inp.quasiMeasurePreserving, rt_meas I h5, roots_law I h5⟩

end CriticalFK.P1717
