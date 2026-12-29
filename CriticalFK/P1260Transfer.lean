import CriticalFK.P1259Transfer

/-! P1260: the transfer of P1259 (from the finite sphere with a central start to one critical
disk) for an arbitrary set `Z` of codes. Proofs as in P1259Start and P1259Transfer. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1260
open I01 hiding centralFlags CentralFlag centralStart
open S03 F14
open P1259 (side side_cut loopOf tape startOf centralFlags CentralFlag pick window_mono weights_bounded
  ring_integral startOf_measurable window_measurable seed_tape sum_getD B_nonneg)

/-- Probability over the tape that the disk has more than `M` codes with property `Q`. -/
def bad (Z : Set DiskCode) (D : S08.Filling) : ℝ≥0∞ :=
  directionLaw {τ | (diskCode D.2 τ) ∈ Z}

/-- Read a cut in a window of perimeters. -/
def badCut (Z : Set DiskCode) (a b : ℝ) (n : ℕ) (j : Bool) (c : P191.CutCode) : ℝ≥0∞ :=
  if S19.PerimeterWindow a b n c.1.1 ∧ S19.PerimeterWindow a b n c.1.2 then
    bad Z (pick j c) else 0

/-- One loop: the sum over its starts is the averaged cut law. -/
theorem loop_average (Z : Set DiskCode) (a b : ℝ) {n : ℕ} (N : ℕ) (j : Bool)
    (c : ST1.F (ST4.size n))
    (L : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2)
    (h1 : S19.PerimeterWindow a b N (bluePerimeter (ST1.representative c) L))
    (h2 : S19.PerimeterWindow a b N (redPerimeter (ST1.representative c) L)) :
    ∑ t ∈ P85.starts (ST1.representative c) L,
      ((P85.starts (ST1.representative c) L).card : ℝ≥0∞)⁻¹ * bad Z (side j (loopOf c t)) =
    ∫⁻ x, badCut Z a b N j x ∂P191.cutLaw c L := by
  have hpos : 0 < bluePerimeter (ST1.representative c) L + redPerimeter (ST1.representative c) L :=
    Nat.add_pos_left h1.1 _
  have hw : ENNReal.ofReal (1 / (bluePerimeter (ST1.representative c) L +
      redPerimeter (ST1.representative c) L : ℕ)) =
      ((P85.starts (ST1.representative c) L).card : ℝ≥0∞)⁻¹ := by
    rw [P85.starts_card, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hpos),
      ENNReal.ofReal_natCast]
  rw [P191.cutLaw, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul, hw,
    ← Finset.mul_sum]
  congr 1
  rw [P85.starts, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold P191.cutDirac
  by_cases H : (ST1.interfaceGraph (ST1.representative c).1.val
      (ST1.representative c).2).connectedComponentMk t = L ∧ t.2 = false
  · rw [ite_eq_left H, dite_eq_left H]
    obtain ⟨rfl, hb⟩ := H
    obtain ⟨q, hq, e1, e2⟩ := side_cut (loopOf c t) hb
    have e3 : ∫⁻ x, badCut Z a b N j x ∂P191.cutPoint _ _ (selectedCut (loopOf c t)
        (bluePerimeter (ST1.representative (loopOf c t).map) (loopOf c t).loop)
        (redPerimeter (ST1.representative (loopOf c t).map) (loopOf c t).loop)) =
        bad Z (side j (loopOf c t)) := by
      rw [hq]
      change ∫⁻ x, _ ∂Measure.dirac _ = _
      rw [lintegral_dirac, badCut, ite_eq_left ⟨h1, h2⟩]
      cases j
      · rw [e2]; rfl
      · rw [e1]; rfl
    exact e3.symm
  · rw [ite_eq_right H, dite_eq_right H]; simp

theorem bad_measurable (Z : Set DiskCode) (D : S08.Filling) :
    MeasurableSet {τ : ℕ → Bool | (diskCode D.2 τ) ∈ Z} := by
  have h : Measurable fun τ : ℕ → Bool => diskCode D.2 τ :=
    (P504.code_measurable P503.DiskEncoding_of D.1).comp measurable_prodMk_left
  exact h (MeasurableSet.of_discrete (s := {d | d ∈ Z}))

/-- The uniform start in the first nonempty window costs at most the averages of all loops. -/
theorem start_bound (Z : Set DiskCode) {n : ℕ} (j : Bool) (c : ST1.F (ST4.size n)) (m : ℕ)
    (hm : centralFlags c m ≠ []) :
    seedsLaw {u | (diskCode (side j (loopOf c (startOf c u))).2 (tape j u)) ∈ Z} ≤
      ∑ L, ∫⁻ x, badCut Z (1 / (m+1 : ℝ)) (m+1) (n+1) j x ∂P191.cutLaw c L := by
  have h : ∃ m, centralFlags c m ≠ [] := ⟨m, hm⟩
  set m₀ := Nat.find h with hm₀
  have hle : m₀ ≤ m := Nat.find_min' h hm
  set F : Finset (ST1.Flag (ST4.size n)) := Finset.univ.filter (CentralFlag c m₀) with hF
  set l := centralFlags c m₀ with hl
  have hlen : l.length = F.card := Finset.length_toList F
  have hpos : 0 < l.length := List.length_pos_iff.2 (Nat.find_spec h)
  have hst : ∀ u, startOf c u = l.getD ⌊u (3,[],1) * l.length⌋₊ (ST1.root _,false) := fun u => by
    unfold startOf; rw [dite_eq_left h]
  let A : ST1.Flag (ST4.size n) → Set (ℕ → Bool) := fun t =>
    {τ | (diskCode (side j (loopOf c t)).2 τ) ∈ Z}
  have mφ : Measurable (fun u : Seeds => (u (3,[],1), tape j u)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun i =>
      P659.coin_measurable.comp (measurable_pi_apply (5,[0, if j then 0 else 1],i)))
  have hsub : {u | (diskCode (side j (loopOf c (startOf c u))).2 (tape j u)) ∈ Z} ⊆
      (fun u : Seeds => (u (3,[],1), tape j u)) ⁻¹' ((Ico (0:ℝ) 1)ᶜ ×ˢ univ ∪
        ⋃ i ∈ Finset.range l.length, {r : ℝ | P798.slot l.length r = i} ×ˢ
          A (l.getD i (ST1.root _,false))) := by
    intro u hu
    by_cases h1 : u (3,[],1) ∈ Ico (0:ℝ) 1
    · right
      have hr : (0:ℝ) < l.length := by exact_mod_cast hpos
      have h2 : ⌊u (3,[],1) * l.length⌋₊ < l.length := by
        rw [Nat.floor_lt (mul_nonneg h1.1 hr.le)]
        nlinarith [h1.2]
      simp only [mem_iUnion]
      refine ⟨⌊u (3,[],1) * l.length⌋₊, Finset.mem_range.2 h2, ?_, ?_⟩
      · exact Nat.mod_eq_of_lt h2
      · change _ ∈ Z
        rw [← hst]; exact hu
    · left; exact ⟨h1, trivial⟩
  have := P659.seed_probability
  have h0 : seedLaw (Ico (0:ℝ) 1)ᶜ = 0 := by
    rw [seedLaw, Measure.restrict_apply measurableSet_Ico.compl]; simp
  have e1 : seedsLaw {u | (diskCode (side j (loopOf c (startOf c u))).2 (tape j u)) ∈ Z} ≤
      ∑ t ∈ F, (F.card : ℝ≥0∞)⁻¹ * bad Z (side j (loopOf c t)) := by
    refine (measure_mono hsub).trans ((Measure.le_map_apply mφ.aemeasurable _).trans ?_)
    rw [seed_tape]
    refine (measure_union_le _ _).trans ?_
    rw [Measure.prod_prod, h0, zero_mul, zero_add]
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range l.length, (F.card : ℝ≥0∞)⁻¹ *
          bad Z (side j (loopOf c (l.getD i (ST1.root _,false)))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Measure.prod_prod, P954.slot_law (Finset.mem_range.1 hi), ← hlen, one_div,
            ENNReal.ofReal_inv_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast]
          rfl
      _ = (l.map fun t => (F.card : ℝ≥0∞)⁻¹ * bad Z (side j (loopOf c t))).sum :=
          sum_getD _ (fun t => (F.card : ℝ≥0∞)⁻¹ * bad Z (side j (loopOf c t))) l
      _ = _ := Finset.sum_map_toList F _
      _ ≤ _ := le_rfl
  refine e1.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.univ)
    (g := fun t => (ST1.interfaceGraph (ST1.representative c).1.val
      (ST1.representative c).2).connectedComponentMk t) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_le_sum fun L _ => ?_
  rcases Finset.eq_empty_or_nonempty (F.filter fun t => (ST1.interfaceGraph
    (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk t = L) with he | ⟨t₀, ht₀⟩
  · rw [he]; simp
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht₀
    obtain ⟨-, h3, h4⟩ := (Finset.mem_filter.1 h1).2
    rw [h2] at h3 h4
    have es : (F.filter fun t => (ST1.interfaceGraph (ST1.representative c).1.val
        (ST1.representative c).2).connectedComponentMk t = L) = P85.starts (ST1.representative c) L := by
      ext t
      simp only [hF, P85.starts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h5, h6⟩; exact ⟨h6, h5.1⟩
      · rintro ⟨h5, h6⟩
        subst h5
        exact ⟨⟨h6, h3, h4⟩, rfl⟩
    rw [es, ← loop_average Z _ _ (n+1) j c L (window_mono hle h3) (window_mono hle h4)]
    refine Finset.sum_le_sum fun t _ => ?_
    gcongr
    rw [← es]; exact Finset.filter_subset _ _

theorem bad_integral (Z : Set DiskCode) (k : ℕ) :
    ∫⁻ D, bad Z ⟨k, D⟩ ∂criticalDisk k = diskLaw k {x | (diskCode x.1 x.2) ∈ Z} := by
  have h : MeasurableSet {x : Disk k × (ℕ → Bool) | (diskCode x.1 x.2) ∈ Z} :=
    P504.code_measurable P503.DiskEncoding_of k (MeasurableSet.of_discrete (s := {d | d ∈ Z}))
  rw [diskLaw, Measure.prod_apply h]
  rfl

/-- **Transfer.** In a window the bad cuts have intensity at most `W C ε`. -/
theorem cut_transfer (hL : S19.L10_7) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, ∀ (Z : Set DiskCode) (j : Bool) (ε : ℝ≥0∞),
      (∀ p, S19.PerimeterWindow a b n p →
        diskLaw p {x | (diskCode x.1 x.2) ∈ Z} ≤ ε) →
      ∫⁻ c, badCut Z a b n j c ∂P191.fillingIntensity n ≤ ENNReal.ofReal R * ε := by
  obtain ⟨C, hC, h1⟩ := hL.1 a b ha hab
  obtain ⟨W, hW, h2⟩ := weights_bounded ha hab
  refine ⟨W * C, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2 Z j ε hε
  rw [P191.fillingIntensity, lintegral_sum_measure, ENNReal.ofReal_mul hW.le, mul_assoc]
  refine le_trans ?_ (mul_le_mul_left h2 _)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  obtain ⟨k, l⟩ := p
  by_cases hw : S19.PerimeterWindow a b n k ∧ S19.PerimeterWindow a b n l
  swap
  · have : ∀ q : RingWord k l × (Disk k × Disk l), badCut Z a b n j ⟨(k,l), q⟩ = 0 :=
      fun q => ite_eq_right hw
    split_ifs
    all_goals first
      | (rw [lintegral_smul_measure, lintegral_map .of_discrete .of_discrete]; simp [this])
      | simp
  have hB : 0 < S03.B n := by
    have h3 : (0 : ℝ) < k := by exact_mod_cast hw.1.1
    rcases (B_nonneg n).lt_or_eq with h | h
    · exact h
    · have := hw.1.2.2; rw [← h] at this; linarith
  have hs : scaleWindow a b n k := ⟨(le_div_iff₀ hB).2 hw.1.2.1, (div_le_iff₀ hB).2 hw.1.2.2⟩
  rw [ite_eq_left (show 0 < (k,l).1 + (k,l).2 from Nat.add_pos_left hw.1.1 _), ite_eq_left hs,
    lintegral_smul_measure, lintegral_map .of_discrete .of_discrete, smul_eq_mul]
  have e : ∀ q : RingWord k l × (Disk k × Disk l), badCut Z a b n j ⟨(k,l), q⟩ =
      (fun D : Disk k × Disk l => bad Z (if j then ⟨k, D.1⟩ else ⟨l, D.2⟩)) q.2 :=
    fun q => ite_eq_left hw
  simp_rw [e]
  have e' := ring_integral n k l
    (fun D : Disk k × Disk l => bad Z (if j then ⟨k, D.1⟩ else ⟨l, D.2⟩))
  rw [e', P191.prefactor_eq, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, mul_comm (n : ℝ≥0∞), mul_assoc]
  refine mul_le_mul_right ?_ _
  obtain ⟨h3, h4⟩ := h1 k l hw.1 hw.2
  cases j
  · refine (h4 (fun D => bad Z ⟨l, D⟩) .of_discrete).trans ?_
    rw [bad_integral]; exact mul_le_mul_right (hε l hw.2) _
  · refine (h3 (fun D => bad Z ⟨k, D⟩) .of_discrete).trans ?_
    rw [bad_integral]; exact mul_le_mul_right (hε k hw.1) _

/-- The root codes of the repaired recursion. -/
def rootCode {n : ℕ} (j : Bool) (c : ST1.F (ST4.size n)) (u : Seeds) : DiskCode :=
  (diskCode (side j (loopOf c (startOf c u))).2 (tape j u))

theorem rootCode_measurable (Z : Set DiskCode) {n : ℕ} (j : Bool) :
    MeasurableSet {x : FiniteSample n | rootCode j x.1.1 x.2 ∈ Z} := by
  have hc : Measurable (fun s : ST1.Sample (ST4.size n) => s.1) :=
    P508.measurable_sigma fun _ => measurable_const
  have hs : MeasurableSet {p : ST1.F (ST4.size n) × Seeds | rootCode j p.1 p.2 ∈ Z} := by
    have hf : Measurable (fun p : ST1.F (ST4.size n) × Seeds => (rootCode j p.1 p.2 ∈ Z : Prop)) := by
      apply measurable_from_prod_countable_right
      intro c
      refine measurable_to_prop ?_
      let _ : MeasurableSpace (ST1.Flag (ST4.size n)) := ⊤
      have e : (fun u : Seeds => (rootCode j c u ∈ Z : Prop)) ⁻¹' {True} =
          ⋃ t : ST1.Flag (ST4.size n), startOf c ⁻¹' {t} ∩
            tape j ⁻¹' {τ | (diskCode (side j (loopOf c t)).2 τ) ∈ Z} := by
        ext u; simp [rootCode]
      rw [e]
      refine MeasurableSet.iUnion fun t => ((startOf_measurable c) trivial).inter ?_
      exact (measurable_pi_iff.2 fun i => P659.coin_measurable.comp
        (measurable_pi_apply (5,[0, if j then 0 else 1],i)) : Measurable (tape j))
        (bad_measurable Z _)
    exact hf.setOf
  exact ((hc.comp measurable_fst).prodMk measurable_snd) hs

/-- One root of the actual sample, on the event of a central loop in the window `m`. -/
theorem root_bound (Z : Set DiskCode) {n : ℕ} (j : Bool) (m : ℕ) :
    finiteLaw n {x | centralFlags x.1.1 m ≠ [] ∧ rootCode j x.1.1 x.2 ∈ Z} ≤
      ∫⁻ c, badCut Z (1 / (m+1 : ℝ)) (m+1) (n+1) j c ∂P191.fillingIntensity (n+1) := by
  have := P502.seedsLaw_probability
  have hS : MeasurableSet {x : FiniteSample n | centralFlags x.1.1 m ≠ [] ∧
      rootCode j x.1.1 x.2 ∈ Z} :=
    (measurable_fst (window_measurable fun c => centralFlags c m ≠ [])).inter
      (rootCode_measurable Z j)
  rw [finiteLaw, Measure.prod_apply hS]
  have hi := P191.cut_intensity (n := ST4.size n) P505.ring_law
  change _ ≤ ∫⁻ c, _ ∂P191.fillingIntensity (ST4.size n)
  rw [← hi, Measure.lintegral_bind
    (P191.measurable_class fun c => ∑ L, P191.cutLaw c L).aemeasurable
    Measurable.of_discrete.aemeasurable]
  refine lintegral_mono fun y => ?_
  rw [lintegral_finsetSum_measure]
  by_cases hm : centralFlags y.1 m ≠ []
  · exact (measure_mono fun u hu => hu.2).trans (start_bound Z j y.1 m hm)
  · have : Prod.mk y ⁻¹' {x : FiniteSample n | centralFlags x.1.1 m ≠ [] ∧
        rootCode j x.1.1 x.2 ∈ Z} = ∅ := by
      ext u; simp only [mem_preimage, mem_empty_iff_false, iff_false]; exact fun h => hm h.1
    rw [this, measure_empty]; exact zero_le

end CriticalFK.P1260
