import CriticalFK.P1131

/-! P1187: the integer shift may be added to the flags of an admissible pair.
On every interior window both exterior records see a test in the overlap, hence the shift. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1187
open S10 P801

/-- A test with integral one in an open set of the overlap. -/
theorem exists_probe {O : Window} {S : Set ℂ} (hS : IsOpen S) (hne : S.Nonempty)
    (hO : S ⊆ points O) : ∃ φ : Test O, tsupport φ ⊆ S ∧ ∫ z, φ z = 1 := by
  obtain ⟨i, hi⟩ := P202.denseRange_rationalPoint.exists_mem_open hS hne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hS _ hi
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  have hB := (Metric.closedBall_subset_ball hn).trans hb
  exact ⟨P1074.probe O i n, (P1074.probe_support i n (hB.trans hO)).trans hB,
    P1074.probe_mass i n (hB.trans hO)⟩

/-- The integer read from one test. -/
def readN {Ω : Type} {U V : Window} (h : Ω → Fld U) (k : Ω → Fld V) (G : Set Ω)
    {O : Window} (φ : Test O) (ω : Ω) : ℤ :=
  if ω ∈ G then round ((k ω (asTest V φ) - h ω (asTest U φ)) / commonPeriod) else 0

theorem commonPeriod_pos : 0 < commonPeriod := by
  have := heightGap_pos
  unfold commonPeriod; positivity

theorem readN_eq {Ω : Type} {U V O : Window} {h : Ω → Fld U} {k : Ω → Fld V} {G : Set Ω}
    {φ : Test O} (hφ : ∫ z, φ z = 1) {ω : Ω} (hω : ω ∈ G)
    (a : AlignedRealLift U V O (h ω) (k ω)) : readN h k G φ ω = a.shift := by
  have hU : ⇑(asTest U φ) = ⇑φ := Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans a.left_le)
  have hV : asTest V (asTest U φ) = asTest V φ := by
    unfold asTest at hU ⊢; simp only [hU]
  have h1 := P1131.lift_apply a (asTest U φ) (by rw [hU]; exact φ.tsupport_subset)
  rw [hV, hU, hφ, mul_one] at h1
  rw [readN, ite_eq_left hω, h1, add_sub_cancel_left, mul_div_assoc,
    div_self commonPeriod_pos.ne', mul_one, round_intCast]

theorem measurable_readN {Ω : Type} {ℛ : MeasurableSpace Ω} {U V O : Window} {h : Ω → Fld U}
    {k : Ω → Fld V} {G : Set Ω} (hG : MeasurableSet[ℛ] G) {φ : Test O}
    (h1 : Measurable[ℛ] fun ω => h ω (asTest U φ))
    (h2 : Measurable[ℛ] fun ω => k ω (asTest V φ)) : Measurable[ℛ] (readN h k G φ) := by
  have h3 : Measurable[ℛ] fun ω =>
      (k ω (asTest V φ) - h ω (asTest U φ)) / commonPeriod + 1 / 2 :=
    ((h2.sub h1).div_const _).add_const _
  have h4 := Int.measurable_floor.comp h3
  refine Measurable.ite hG ?_ measurable_const
  simp only [round_eq]
  exact h4

theorem exterior_reads {Ω : Type} {U D : Window} (h : Ω → Fld U) (φ : Test U)
    (hd : Disjoint (tsupport φ) (points D)) :
    Measurable[exteriorRecord U D h] fun ω => h ω φ := by
  have : MeasurableSpace.comap (fun ω => h ω φ) inferInstance ≤ exteriorRecord U D h := by
    refine le_trans ?_ (le_iSup _ φ)
    rw [ite_eq_left hd]
  exact (comap_measurable _).mono this le_rfl

/-- Adding a function to the record which the record knows up to a null set. -/
theorem fullRecordOn_add {Ω : Type} {ℛ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {V : Window} {G : Set Ω} {h g : Ω → Fld V} {O : Ω → Window}
    (hr : FullRecordOn ℛ P V G h g O) {N N' : Ω → ℤ} (hN : Measurable N)
    (hN' : Measurable[ℛ] N') (he : N =ᵐ[P] N') :
    FullRecordOn (ℛ ⊔ MeasurableSpace.comap N ⊤) P V G h g O where
  le := sup_le hr.le hN.comap_le
  hm := hr.hm
  gm := hr.gm.mono le_sup_left le_rfl
  om := hr.om.mono le_sup_left le_rfl
  success := (le_sup_left : ℛ ≤ _) _ hr.success
  sub := hr.sub
  cond := by
    intro E hE hEG φ
    have hle : ℛ ⊔ MeasurableSpace.comap N ⊤ ≤ eventuallyMeasurableSpace ℛ (ae P) := by
      refine sup_le (le_eventuallyMeasurableSpace) ?_
      rintro _ ⟨B, hB, rfl⟩
      refine ⟨N' ⁻¹' B, hN' hB, ?_⟩
      filter_upwards [he] with ω hω
      exact congrArg (· ∈ B) hω
    obtain ⟨E', hE', hEE⟩ := hle _ hE
    have h2 : E =ᵐ[P] (E' ∩ G : Set Ω) := by
      filter_upwards [hEE] with ω hω
      refine propext ⟨fun k => ⟨hω.mp k, hEG k⟩, fun k => hω.mpr k.1⟩
    rw [setIntegral_congr_set h2, setIntegral_congr_set h2]
    exact hr.cond _ (MeasurableSet.inter hE' hr.success) inter_subset_right φ

/-- The enlarged pair is admissible. -/
theorem admissible_add {Ω : Type} {𝒢 𝒦 flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {U V O : Window} (hb : Bornology.IsBounded (points U)) {c d : ℝ}
    {h : Ω → Fld U} {k : Ω → Fld V} {T R : Ω → Hierarchy} {G : Set Ω}
    (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G)
    (hOU : O ≤ U) (hOV : O ≤ V) (hne : (points O).Nonempty)
    {φ : Test O} (hφ : ∫ z, φ z = 1) :
    AdmissiblePair 𝒢 𝒦 (flags ⊔ MeasurableSpace.comap (readN h k G φ) ⊤)
      P U V O c d h k T R G := by
  have hN : Measurable (readN h k G φ) := measurable_readN (hp.flags_le _ hp.success)
    ((LQGMetric.measurable_distOn_apply _).comp hp.left.1)
    ((LQGMetric.measurable_distOn_apply _).comp hp.right.1)
  refine { hp with
    flags_le := sup_le hp.flags_le hN.comap_le
    success := (le_sup_left : flags ≤ _) _ hp.success
    markov := ?_ }
  intro D hD hDO
  obtain ⟨g, hg, hh⟩ := hp.markov D hD hDO
  refine ⟨g, ?_, hh⟩
  have hopen : IsOpen (points O \ closure (points D)) := O.isOpen.sdiff isClosed_closure
  have hne' : (points O \ closure (points D)).Nonempty := by
    by_contra hc
    have he : points O = closure (points D) :=
      (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 hc)).antisymm hDO
    have hcl : IsClopen (points O) := ⟨he ▸ isClosed_closure, O.isOpen⟩
    have hu := hcl.eq_univ hne
    exact NormedSpace.unbounded_univ ℝ ℂ (hu ▸ hb.subset hOU)
  obtain ⟨ψ, hψ, hψ1⟩ := exists_probe hopen hne' sdiff_subset
  have hd : ∀ W : Window, O ≤ W → Disjoint (tsupport (asTest W ψ)) (points D) := by
    intro W hW
    have e : ⇑(asTest W ψ) = ⇑ψ := Lib.N2_3.coe_asTest ψ (ψ.tsupport_subset.trans hW)
    rw [e]
    exact Set.disjoint_left.2 fun z hz hzD => (hψ hz).2 (subset_closure hzD)
  have l1 : flags ≤ flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k :=
    le_sup_of_le_left le_sup_left
  have l2 : exteriorRecord U D h ≤ flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k :=
    le_sup_of_le_left le_sup_right
  have l3 : exteriorRecord V D k ≤ flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k :=
    le_sup_right
  have hN' : Measurable[flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k]
      (readN h k G ψ) :=
    measurable_readN (l1 _ hp.success) ((exterior_reads h _ (hd U hOU)).mono l2 le_rfl)
      ((exterior_reads k _ (hd V hOV)).mono l3 le_rfl)
  have he : readN h k G φ =ᵐ[P] readN h k G ψ := by
    filter_upwards [hp.aligned] with ω ha
    by_cases hω : ω ∈ G
    · obtain ⟨a⟩ := ha hω
      rw [readN_eq hφ hω a, readN_eq hψ1 hω a]
    · rw [readN, readN, ite_eq_right hω, ite_eq_right hω]
  have := fullRecordOn_add hg hN hN' he
  have e : flags ⊔ MeasurableSpace.comap (readN h k G φ) ⊤ ⊔ exteriorRecord U D h ⊔
      exteriorRecord V D k = flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k ⊔
        MeasurableSpace.comap (readN h k G φ) ⊤ := by ac_rfl
  rw [e]
  exact this

end CriticalFK.P1187
