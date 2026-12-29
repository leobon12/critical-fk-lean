import CriticalFK.P1662Disk

/-! P1662: integration over the critical disk and summation over the words. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P657 P659 F14 P842 P957 P959 P480

theorem fan_le (k : ℕ) (S : Set FanInput) : fanLaw k S ≤ ∫⁻ D, seedsLaw {u | (D,u) ∈ S} ∂crit k := by
  let S' : Set FanInput := {x | x.2 ∈ toMeasurable seedsLaw {u | (x.1,u) ∈ S}}
  have hS' : MeasurableSet S' := countable_fst_measurable fun D => measurableSet_toMeasurable seedsLaw {u | (D,u) ∈ S}
  refine (measure_mono (t := S') fun x hx => subset_toMeasurable seedsLaw {u | (x.1,u) ∈ S} hx).trans (le_of_eq ?_)
  change ((crit k).prod seedsLaw) S' = _
  rw [Measure.prod_apply hS']
  exact lintegral_congr fun D => measure_toMeasurable (μ := seedsLaw) {u | (D,u) ∈ S}

theorem fan_ge (k : ℕ) (S : Set FanInput) : ∫⁻ D, seedsLaw {u | (D,u) ∈ S} ∂crit k ≤ fanLaw k S := by
  rw [← measure_toMeasurable S]
  change _ ≤ ((crit k).prod seedsLaw) _
  rw [Measure.prod_apply (measurableSet_toMeasurable _ _)]
  exact lintegral_mono fun D => measure_mono fun u hu => subset_toMeasurable (fanLaw k) S hu

/-- The hypothesis on the set of records. -/
def Bounded (A : Set (SideLengths × List Step)) (t : ℝ≥0∞) : Prop :=
  ∀ b, peelingSequenceLaw b {s | (b,stopWord s) ∈ A} ≤ t

def StartBound (M : ℕ) (a : List ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ (k ρ s : ℕ) (Z : Set ℕ) (r : ℕ → ℝ), s < k → DenseList r → ∀ A t, Bounded A t →
    fanLaw k {x | ∃ J, joinedDisk x.1.2 = some J ∧ Hit M A (seeded J (put J.interior.key r x.2)) (start J ρ s Z) a} ≤ C * t

def BirthBound (M : ℕ) (a : List ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ (k : ℕ) (A : Set (SideLengths × List Step)) (t : ℝ≥0∞), Bounded A t →
    fanLaw k {x | ∃ J, joinedDisk x.1.2 = some J ∧
      Hit M A (seeded J x.2) (freshCaller (seeded J x.2) J.interior true) a} ≤ C * t

theorem VF_bound {M : ℕ} {a : List ℕ} {C : ℝ≥0∞} (h : BirthBound M a C) (p : ℕ) {A t} (hA : Bounded A t) :
    ∫⁻ F, seedsLaw (VF M A a F) ∂crit p ≤ C * t := by
  refine le_trans (lintegral_mono fun F => ?_) ((fan_ge p _).trans (h p A t hA))
  refine measure_mono_ae ?_
  filter_upwards [dense_ae] with u hu hv
  exact hv hu

theorem VS_bound {M : ℕ} {a : List ℕ} {C : ℝ≥0∞} (h : StartBound M a C) {p : ℕ} (ρ : ℕ) {s : ℕ} (hs : s < p ∨ p = 0) (Z : Set ℕ)
    {r : ℕ → ℝ} (hr : DenseList r) {A t} (hA : Bounded A t) : ∫⁻ F, seedsLaw (VS M A a ρ s Z r F) ∂crit p ≤ C * t := by
  have h1 : ∀ F, seedsLaw (VS M A a ρ s Z r F) ≤ seedsLaw {u | ((F,u) : FanInput) ∈ {x : FanInput | ∃ J, joinedDisk x.1.2 = some J ∧
      Hit M A (seeded J (put J.interior.key r x.2)) (start J ρ s Z) a}} := fun F => by
    refine measure_mono_ae ?_
    filter_upwards [dense_ae] with u hu hv
    exact hv hu
  rcases hs with hs | rfl
  · exact (lintegral_mono h1).trans ((fan_ge p _).trans (h p ρ s Z r hs hr A t hA))
  · refine le_trans (le_of_eq ?_) zero_le
    rw [lintegral_eq_zero_iff (measurable_of_countable _)]
    filter_upwards [crit_per 0] with F hF
    refine le_antisymm ((h1 F).trans (le_of_eq ?_)) zero_le
    have : {u | ((F,u) : FanInput) ∈ {x : FanInput | ∃ J, joinedDisk x.1.2 = some J ∧
        Hit M A (seeded J (put J.interior.key r x.2)) (start J ρ s Z) a}} = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro u ⟨J,-,hh⟩
      have := hit_perimeter (start_valid (put J.interior.key r u) (.inr hF)) hh
      exact absurd this (by change ¬ 0 < F.1; omega)
    rw [this,measure_empty]; rfl

/-- Largest inverse halting probability of a survivor of perimeter at most `M`. -/
def haltCost (M : ℕ) : ℝ≥0∞ :=
  ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), (oneLaw ⟨p.1,p.2⟩ (haltSet ⟨p.1,p.2⟩))⁻¹

theorem haltCost_ne (M : ℕ) : haltCost M ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.inv_ne_top.2 (halt_pos _)

theorem haltCost_ge {M : ℕ} {c : SideLengths} (h : c.perimeter ≤ M) : (oneLaw c (haltSet c))⁻¹ ≤ haltCost M := by
  have h' : c.left + c.right + 2 ≤ M := h
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => (oneLaw ⟨p.1,p.2⟩ (haltSet ⟨p.1,p.2⟩))⁻¹) (fun _ _ => zero_le)
    (a := (c.left,c.right)) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp only; omega),Finset.mem_range.2 (by dsimp only; omega)⟩)

def stepCost (M : ℕ) (C C' : ℝ≥0∞) : ℝ≥0∞ := C + C' + haltCost M * (M * C')

theorem chance_bound {M : ℕ} {a : List ℕ} {C C' : ℝ≥0∞} (h : BirthBound M a C) (h' : StartBound M a C') (k ρ s g : ℕ) (Z : Set ℕ)
    {r : ℕ → ℝ} (w : List Step) (i : ℕ) {A t} (hA : Bounded A t) :
    ∫⁻ F, chance M A a k ρ s g Z r w i F ∂fillLaw (P800.canonicalSplit k s g) w i ≤ stepCost M C C' * t := by
  unfold chance
  by_cases hi : i < w.length
  · simp only [ite_eq_left hi]
    rw [fillLaw,ite_eq_right (by omega),lintegral_add_left (measurable_of_countable _)]
    refine (add_le_add (VF_bound h _ hA) (VS_bound h' 0 (Nat.eq_zero_or_pos _).symm _ (listOf_dense _ _ _ _ _) hA)).trans ?_
    rw [← add_mul,stepCost]
    exact mul_le_mul' le_self_add le_rfl
  · simp only [ite_eq_right hi]
    by_cases hw : i = w.length ∧ ((runLengths (P800.canonicalSplit k s g) w).getD ⟨0,0⟩).perimeter ≤ M
    · simp only [ite_eq_left hw]
      rw [fillLaw,ite_eq_left hw.1]
      generalize (runLengths (P800.canonicalSplit k s g) w).getD ⟨0,0⟩ = c at hw ⊢
      refine (halt_le_crit c _).trans ?_
      rw [lintegral_finsetSum _ (fun _ _ => measurable_of_countable _)]
      have h1 : ∀ q ∈ Finset.range c.perimeter, ∫⁻ F, seedsLaw (VS M A a 0 q (zone (lastLabels k s g w q) (Z \ {g}))
          (listOf k ρ (Z \ {g}) r (lastLabels k s g w q)) (unroot q F)) ∂crit c.perimeter ≤ C' * t := by
        intro q hq
        rw [← lintegral_map (f := fun F => seedsLaw (VS M A a 0 q (zone (lastLabels k s g w q) (Z \ {g}))
          (listOf k ρ (Z \ {g}) r (lastLabels k s g w q)) F)) (measurable_of_countable _) (measurable_of_countable _),crit_unroot]
        exact VS_bound h' 0 (.inl (Finset.mem_range.1 hq)) _ (listOf_dense _ _ _ _ _) hA
      refine (mul_le_mul' (haltCost_ge hw.2) ((Finset.sum_le_sum h1).trans (?_ : _ ≤ (M * C') * t))).trans ?_
      · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]
        gcongr
        exact hw.2
      · rw [← mul_assoc,stepCost]
        gcongr
        exact le_add_self
    · simp only [ite_eq_right hw,lintegral_zero]
      exact zero_le

theorem readout_run {D : Filling} {J : JoinedDisk D.1 D.2} (hJD : joinedDisk D.2 = some J) {ρ s g : ℕ} {Z : Set ℕ} {r : ℕ → ℝ}
    {u : Seeds} {l z} (R : Run J ρ s g Z r u l z) : (P800.routeReadout D s g u).1 =
      callerSteps (seeded J (put J.interior.key r u)) (start J ρ s Z) := by
  have h := trace_of_chain R.chain R.stop (6 * (J.index + 1) + 1) (P952.start_fuel J)
  rw [callerSteps,R.trace]
  simp only [P800.routeReadout,hJD]
  exact congrArg (List.map (·.step)) h

theorem exact_disk {k : ℕ} (hk : 0 < k) : ∀ᵐ D ∂crit k, D.1 = k ∧ ∃ J, joinedDisk D.2 = some J ∧ Located J.interior := by
  filter_upwards [crit_per k] with D hD
  obtain ⟨J,hJ,hE⟩ := joinedDisk_spec D.2 (P481.CapSphere_of D (by omega)).1
  exact ⟨hD,J,hJ,cap_located hE⟩

theorem sum_words (b : SideLengths) : ∑' w : List Step, stopLaw b {w} = 1 := by
  have h := lintegral_countable' (μ := stopLaw b) (fun _ : List Step => (1 : ℝ≥0∞))
  simpa using h.symm

theorem no_target {M A} {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (h : c.target x = none) (a : List ℕ) :
    ¬ Hit M A x c a := by
  cases a with
  | nil => rw [Hit,h]; simp
  | cons i a =>
    rintro ⟨d,hd,-⟩
    simp [kids,callerTrace,terminalCaller,h] at hd

/-- The end of an address. -/
theorem start_nil (M : ℕ) : StartBound M [] 1 := by
  intro k ρ s Z r hs hr A t hA
  have hk : 0 < k := by omega
  refine (fan_le k _).trans ?_
  cases hg : aim k ρ s Z r with
  | none =>
    refine le_trans (le_of_eq ?_) zero_le
    rw [lintegral_eq_zero_iff (measurable_of_countable _)]
    filter_upwards [crit_per k] with D hD
    refine (measure_mono_null (t := ∅) ?_ measure_empty)
    rintro u ⟨J,-,hh⟩
    exact no_target (by rw [start_target (by omega),show aim D.1 ρ s Z r = none from hD ▸ hg]; rfl) _ hh
  | some g =>
    obtain ⟨-,hgs,hgk⟩ := aim_spec hg hk
    set b := P800.canonicalSplit k s g with hb
    calc ∫⁻ D, seedsLaw {u | ((D,u) : FanInput) ∈ {x : FanInput | ∃ J, joinedDisk x.1.2 = some J ∧
            Hit M A (seeded J (put J.interior.key r x.2)) (start J ρ s Z) []}} ∂crit k
        ≤ ∫⁻ D, ∑' w : List Step, (if (b,w) ∈ A then 1 else 0) * (seedsLaw {u | (P800.routeReadout D s g u).1 = w} *
            (fun _ => 1) (pieceOf (P800.rerootF D s) b w 0)) ∂crit k := by
          refine lintegral_mono_ae ?_
          filter_upwards [exact_disk hk] with D hD
          obtain ⟨rfl,J,hJ,hloc⟩ := hD
          refine (measure_mono (t := ⋃ w : List Step, {u | (b,w) ∈ A ∧ (P800.routeReadout D s g u).1 = w}) ?_).trans
            ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun w => ?_))
          · rintro u ⟨J',hJ',hh⟩
            obtain ⟨-,l,z,-,-,-,R⟩ := start_run (J := J') hs hg u
            refine mem_iUnion.2 ⟨_,?_,readout_run hJ' R⟩
            have h := hh.2
            rwa [R.split] at h
          · by_cases hw : (b,w) ∈ A
            · simp [hw]
            · simp [hw]
      _ = ∑' w : List Step, (if (b,w) ∈ A then 1 else 0) * stopLaw b {w} := by
          rw [lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
          refine tsum_congr fun w => ?_
          rw [lintegral_const_mul _ (measurable_of_countable _),pieces_law (by omega) hs hgk hgs.symm w 0 (fun _ => 1)]
          simp [← hb]
      _ = stopLaw b {w | (b,w) ∈ A} := by
          have h := lintegral_countable' (μ := stopLaw b) ({w | (b,w) ∈ A}.indicator 1)
          rw [lintegral_indicator_one .of_discrete] at h
          rw [h]
          refine tsum_congr fun w => ?_
          by_cases hw : (b,w) ∈ A <;> simp [hw]
      _ ≤ 1 * t := by
          rw [one_mul,stopLaw,Measure.map_apply stopWord_measurable .of_discrete]
          exact hA b

/-- **One generation.** -/
theorem start_cons {M : ℕ} {a : List ℕ} {C C' : ℝ≥0∞} (h : BirthBound M a C) (h' : StartBound M a C') (i : ℕ) :
    StartBound M (i :: a) (4 * stepCost M C C') := by
  intro k ρ s Z r hs hr A t hA
  have hk : 0 < k := by omega
  refine (fan_le k _).trans ?_
  cases hg : aim k ρ s Z r with
  | none =>
    refine le_trans (le_of_eq ?_) zero_le
    rw [lintegral_eq_zero_iff (measurable_of_countable _)]
    filter_upwards [crit_per k] with D hD
    refine (measure_mono_null (t := ∅) ?_ measure_empty)
    rintro u ⟨J,-,hh⟩
    exact no_target (by rw [start_target (by omega),show aim D.1 ρ s Z r = none from hD ▸ hg]; rfl) _ hh
  | some g =>
    obtain ⟨-,hgs,hgk⟩ := aim_spec hg hk
    set b := P800.canonicalSplit k s g with hb
    let ι : List Step × Bool → ℕ := fun q => P910.sel (persOf b q.1 q.2) i
    calc ∫⁻ D, seedsLaw {u | ((D,u) : FanInput) ∈ {x : FanInput | ∃ J, joinedDisk x.1.2 = some J ∧
            Hit M A (seeded J (put J.interior.key r x.2)) (start J ρ s Z) (i :: a)}} ∂crit k
        ≤ ∫⁻ D, ∑' q : List Step × Bool, 2 * (seedsLaw {u | (P800.routeReadout D s g u).1 = q.1} *
            chance M A a k ρ s g Z r q.1 (ι q) (pieceOf (P800.rerootF D s) b q.1 (ι q))) ∂crit k := by
          refine lintegral_mono_ae ?_
          filter_upwards [exact_disk hk] with D hD
          obtain ⟨rfl,J,hJ,hloc⟩ := hD
          refine (measure_mono (t := ⋃ q : List Step × Bool, Ev J M A a ρ s Z r q.1 (ι q)) ?_).trans
            ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun q => disk_bound hJ hloc M A a hr hs hg q.1 (ι q)))
          rintro u ⟨J',hJ',hh⟩
          obtain rfl : J = J' := Option.some.inj (hJ.symm.trans hJ')
          obtain ⟨w,τ,hw⟩ := hit_word hloc hs hg hh
          exact mem_iUnion.2 ⟨(w,τ),hw⟩
      _ = ∑' q : List Step × Bool, 2 * (stopLaw b {q.1} * ∫⁻ F, chance M A a k ρ s g Z r q.1 (ι q) F ∂fillLaw b q.1 (ι q)) := by
          rw [lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
          refine tsum_congr fun q => ?_
          rw [lintegral_const_mul _ (measurable_of_countable _),pieces_law (by omega) hs hgk hgs.symm]
      _ ≤ ∑' q : List Step × Bool, 2 * (stopLaw b {q.1} * (stepCost M C C' * t)) :=
          ENNReal.tsum_le_tsum fun q => by
            gcongr
            exact chance_bound h h' k ρ s g Z q.1 (ι q) hA
      _ = 4 * stepCost M C C' * t := by
          rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ENNReal.tsum_prod']
          simp only [tsum_bool]
          rw [ENNReal.tsum_add,sum_words]
          ring

end CriticalFK.P1662
