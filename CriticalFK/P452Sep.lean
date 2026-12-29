import CriticalFK.P452Chain
import IGBlueprint.Lib.N79_1Standard

/-! P452, part 2: the σ-algebra of ordered chains. It is a quotient one; on the good chains (finite trunk, different marks) it is read from
countably many events, so kernels are determined almost everywhere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P452

/-- Every bead has a positive trunk length, the trunk is finite, different beads have different lengths. -/
structure Good (r : S42.LChain) : Prop where
  pos : ∀ n p, r n = some p → 0 < p.2.2
  fin : S42.trunk r < ⊤
  ne : ∀ n m p q, r n = some p → r m = some q → p.2 = q.2 → n = m

def marks (r : S42.LChain) : Set L := {x | ∃ n p, r n = some p ∧ p.2 = x}
/-- Pairs of marks in the order of the labels. -/
def ords (r : S42.LChain) : Set (L × L) := {x | ∃ n m p q, r n = some p ∧ r m = some q ∧ p.1 < q.1 ∧ (p.2, q.2) = x}

theorem marks_le {r s : S42.LChain} (h : SameChain r s) : marks r ⊆ marks s := by
  obtain ⟨φ, h1, -, -⟩ := same_iff h
  rintro _ ⟨n, p, hp, rfl⟩
  obtain ⟨q, hq, e⟩ := h1 n p hp
  exact ⟨_, q, hq, e⟩

theorem ords_le {r s : S42.LChain} (h : SameChain r s) : ords r ⊆ ords s := by
  obtain ⟨φ, h1, h2, -⟩ := same_iff h
  rintro _ ⟨n, m, p, p', hp, hp', hl, rfl⟩
  obtain ⟨q, hq, e⟩ := h1 n p hp
  obtain ⟨q', hq', e'⟩ := h1 m p' hp'
  exact ⟨_, _, q, q', hq, hq', (h2 _ _ _ _ _ _ hp hp' hq hq').1 hl, by rw [e, e']⟩

theorem Good.same {r s : S42.LChain} (h : SameChain r s) (hs : Good s) : Good r := by
  obtain ⟨φ, h1, -, h3⟩ := same_iff h
  refine ⟨fun n p hp => ?_, ?_, fun n m p p' hp hp' e => ?_⟩
  · obtain ⟨q, hq, e⟩ := h1 n p hp
    rw [← e]; exact hs.pos _ _ hq
  · have := sum_same h fun x : L => ENNReal.ofReal x.2
    exact lt_of_eq_of_lt this hs.fin
  · obtain ⟨q, hq, e1⟩ := h1 n p hp
    obtain ⟨q', hq', e2⟩ := h1 m p' hp'
    exact h3 _ _ _ _ hp hp' (hs.ne _ _ _ _ hq hq' (by rw [e1, e2, e]))

theorem same_of_sets {r s : S42.LChain} (hr : Good r) (hs : Good s) (h1 : marks r = marks s) (h2 : ords r = ords s) : SameChain r s := by
  have ex : ∀ n : {n // (r n).isSome}, ∃ m : {n // (s n).isSome}, ((r n).get n.2).2 = ((s m).get m.2).2 := fun n => by
    have : ((r n).get n.2).2 ∈ marks s := h1 ▸ ⟨n.1, (r n).get n.2, by simp, rfl⟩
    obtain ⟨m, q, hq, e⟩ := this
    refine ⟨⟨m, by rw [hq]; rfl⟩, ?_⟩
    simp only [hq, Option.get_some]; exact e.symm
  choose f hf using ex
  have nr : ∀ n m : {n // (r n).isSome}, ((r n).get n.2).2 = ((r m).get m.2).2 → n = m := fun n m e =>
    Subtype.ext (hr.ne n.1 m.1 ((r n).get n.2) ((r m).get m.2) (by simp) (by simp) e)
  have ns : ∀ n m : {n // (s n).isSome}, ((s n).get n.2).2 = ((s m).get m.2).2 → n = m := fun n m e =>
    Subtype.ext (hs.ne n.1 m.1 ((s n).get n.2) ((s m).get m.2) (by simp) (by simp) e)
  have bij : Function.Bijective f := by
    refine ⟨fun n m e => nr n m (by rw [hf n, hf m, e]), fun m => ?_⟩
    have : ((s m).get m.2).2 ∈ marks r := h1 ▸ ⟨m.1, (s m).get m.2, by simp, rfl⟩
    obtain ⟨n, q, hq, e⟩ := this
    refine ⟨⟨n, by rw [hq]; rfl⟩, ns _ _ ?_⟩
    rw [← hf]; simp only [hq, Option.get_some]; exact e
  have or : ∀ {t : S42.LChain}, Good t → ∀ n m : {n // (t n).isSome}, ((t n).get n.2).1 < ((t m).get m.2).1 ↔
      (((t n).get n.2).2, ((t m).get m.2).2) ∈ ords t := fun {t} ht n m => by
    refine ⟨fun h => ⟨n.1, m.1, (t n).get n.2, (t m).get m.2, by simp, by simp, h, rfl⟩, ?_⟩
    rintro ⟨n', m', p, q, hp, hq, hl, e⟩
    obtain rfl := ht.ne n' n.1 p ((t n).get n.2) hp (by simp) (congrArg (fun z : L × L => z.1) e)
    obtain rfl := ht.ne m' m.1 q ((t m).get m.2) hq (by simp) (congrArg (fun z : L × L => z.2) e)
    simpa only [hp, hq, Option.get_some] using hl
  refine ⟨Equiv.ofBijective f bij, hf, fun n m => ?_⟩
  rw [or hr, h2, hf n, hf m, ← or hs]; rfl

/-! ## The sets are read from countably many events -/

theorem sep {T : Type} [TopologicalSpace T] [T1Space T] [SecondCountableTopology T] {P P' : Set T}
    (h : ∀ C ∈ TopologicalSpace.countableBasis T, (P ∩ C).Nonempty → (P' ∩ C).Nonempty) {z : T} (hz : z ∈ P) {U : Set T} (hU : IsOpen U)
    (hzU : z ∈ U) (hf : (P' ∩ U).Finite) : z ∈ P' := by
  by_contra hn
  have h1 : IsOpen (U \ (P' ∩ U)) := hU.sdiff hf.isClosed
  have h2 : z ∈ U \ (P' ∩ U) := ⟨hzU, fun h => hn h.1⟩
  obtain ⟨C, hC, hzC, hCU⟩ := (TopologicalSpace.isBasis_countableBasis T).exists_subset_of_mem_open h2 h1
  obtain ⟨y, hy, hyC⟩ := h C hC ⟨z, hz, hzC⟩
  exact (hCU hyC).2 ⟨hy, (hCU hyC).1⟩

theorem Good.finite {r : S42.LChain} (h : Good r) {ε : ℝ} (hε : 0 < ε) : (marks r ∩ {x | ε < x.2}).Finite := by
  have h1 := ENNReal.finite_const_le_of_tsum_ne_top (a := fun n => (r n).elim 0 fun p : ℝ × L => ENNReal.ofReal p.2.2) h.fin.ne (ENNReal.ofReal_pos.2 hε).ne'
  refine (h1.image fun n => ((r n).map Prod.snd).getD (0, 0)).subset ?_
  rintro _ ⟨⟨n, p, hp, rfl⟩, h2⟩
  have h3 : ENNReal.ofReal ε ≤ (r n).elim 0 fun p : ℝ × L => ENNReal.ofReal p.2.2 := by
    rw [hp]; exact ENNReal.ofReal_le_ofReal (le_of_lt h2)
  exact (mem_image _ _ _).2 ⟨n, h3, by simp [hp]⟩

abbrev Cb (T : Type) [TopologicalSpace T] [SecondCountableTopology T] : Type := TopologicalSpace.countableBasis T
instance (T : Type) [TopologicalSpace T] [SecondCountableTopology T] : Countable (Cb T) := (TopologicalSpace.countable_countableBasis T).to_subtype

abbrev Z : Type := (Cb L → Bool) × (Cb (L × L) → Bool)

def obs (r : S42.LChain) : Z := (fun C => decide (marks r ∩ C.1).Nonempty, fun C => decide (ords r ∩ C.1).Nonempty)

theorem obs_same {r s : S42.LChain} (h : SameChain r s) : obs r = obs s := by
  unfold obs
  rw [(marks_le h).antisymm (marks_le h.symm), (ords_le h).antisymm (ords_le h.symm)]

theorem sets_le {r s : S42.LChain} (hr : Good r) (hs : Good s) (h : obs r = obs s) : marks r ⊆ marks s ∧ ords r ⊆ ords s := by
  have h1 : ∀ C ∈ TopologicalSpace.countableBasis L, (marks r ∩ C).Nonempty → (marks s ∩ C).Nonempty := fun C hC h2 => by
    have := congrFun (congrArg Prod.fst h) ⟨C, hC⟩
    simp only [obs, decide_eq_decide] at this
    exact this.1 h2
  have h2 : ∀ C ∈ TopologicalSpace.countableBasis (L × L), (ords r ∩ C).Nonempty → (ords s ∩ C).Nonempty := fun C hC h2 => by
    have := congrFun (congrArg Prod.snd h) ⟨C, hC⟩
    simp only [obs, decide_eq_decide] at this
    exact this.1 h2
  have op : ∀ ε : ℝ, IsOpen {x : L | ε < x.2} := fun ε => isOpen_lt continuous_const continuous_snd
  constructor
  · rintro x hx
    obtain ⟨n, p, hp, e⟩ := id hx
    have hx0 : 0 < x.2 := e ▸ hr.pos n p hp
    exact sep h1 hx (op (x.2 / 2)) (by simp only [mem_ofPred_eq]; linarith) (hs.finite (by linarith))
  · rintro x hx
    obtain ⟨n, m, p, q, hp, hq, -, e⟩ := id hx
    have hx1 : 0 < x.1.2 := e ▸ hr.pos n p hp
    have hx2 : 0 < x.2.2 := e ▸ hr.pos m q hq
    refine sep h2 hx ((op (x.1.2 / 2)).prod (op (x.2.2 / 2))) ⟨?_, ?_⟩
      (((hs.finite (show 0 < x.1.2 / 2 by linarith)).prod (hs.finite (show 0 < x.2.2 / 2 by linarith))).subset ?_)
    · simp only [mem_ofPred_eq]; linarith
    · simp only [mem_ofPred_eq]; linarith
    · rintro _ ⟨⟨n, m, p, q, hp, hq, -, rfl⟩, h3, h4⟩
      exact ⟨⟨⟨n, p, hp, rfl⟩, h3⟩, ⟨⟨m, q, hq, rfl⟩, h4⟩⟩

theorem same_of_obs {r s : S42.LChain} (hr : Good r) (hs : Good s) (h : obs r = obs s) : SameChain r s :=
  same_of_sets hr hs ((sets_le hr hs h).1.antisymm (sets_le hs hr h.symm).1) ((sets_le hr hs h).2.antisymm (sets_le hs hr h.symm).2)

/-! ## Measurability -/

theorem meas_entry (n : ℕ) {A : Set (ℝ × L)} (hA : MeasurableSet A) : MeasurableSet {r : S42.LChain | ∃ p, r n = some p ∧ p ∈ A} := by
  have e : {r : S42.LChain | ∃ p, r n = some p ∧ p ∈ A} = (fun r : S42.LChain => r n) ⁻¹' (some '' A) := by
    ext r; simp only [mem_ofPred_eq, mem_preimage, mem_image]
    exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h2, h1.symm⟩, fun ⟨p, h1, h2⟩ => ⟨p, h2.symm, h1⟩⟩
  rw [e]
  exact measurable_pi_apply n (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩))

theorem meas_some (n : ℕ) : MeasurableSet {r : S42.LChain | (r n).isSome} := by
  have e : {r : S42.LChain | (r n).isSome} = {r | ∃ p, r n = some p ∧ p ∈ (univ : Set (ℝ × L))} := by
    ext r; simp [Option.isSome_iff_exists]
  rw [e]; exact meas_entry n MeasurableSet.univ

theorem meas_mark (n : ℕ) : Measurable fun r : S42.LChain => (r n).elim ((0, 0) : L) Prod.snd :=
  (S04J0.measurable_elim _ measurable_snd).comp (measurable_pi_apply n)

theorem measurable_obs : Measurable obs := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun C => ?_) (measurable_pi_iff.2 fun C => ?_)
  · refine measurable_to_bool ?_
    have mC : MeasurableSet C.1 := (TopologicalSpace.isOpen_of_mem_countableBasis C.2).measurableSet
    have e : (fun r : S42.LChain => decide (marks r ∩ C.1).Nonempty) ⁻¹' {true} = ⋃ n, {r | ∃ p, r n = some p ∧ p ∈ Prod.snd ⁻¹' C.1} := by
      ext r
      simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨n, p, hp, rfl⟩, h⟩ => ⟨n, p, hp, h⟩, fun ⟨n, p, hp, h⟩ => ⟨_, ⟨n, p, hp, rfl⟩, h⟩⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => meas_entry n (measurable_snd mC)
  · refine measurable_to_bool ?_
    have mC : MeasurableSet C.1 := (TopologicalSpace.isOpen_of_mem_countableBasis C.2).measurableSet
    have e : (fun r : S42.LChain => decide (ords r ∩ C.1).Nonempty) ⁻¹' {true} = ⋃ n, ⋃ m, ({r : S42.LChain | (r n).isSome} ∩ {r | (r m).isSome}) ∩
        ({r | lab r n < lab r m} ∩ {r | ((r n).elim ((0, 0) : L) Prod.snd, (r m).elim ((0, 0) : L) Prod.snd) ∈ C.1}) := by
      ext r
      simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_iUnion, mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨_, ⟨n, m, p, q, hp, hq, hl, rfl⟩, h⟩
        exact ⟨n, m, ⟨by rw [hp]; rfl, by rw [hq]; rfl⟩, by rw [lab_some hp, lab_some hq]; exact hl, by rw [hp, hq]; exact h⟩
      · rintro ⟨n, m, ⟨hn, hm⟩, hl, h⟩
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hm
        rw [lab_some hp, lab_some hq] at hl
        rw [hp, hq] at h
        exact ⟨_, ⟨n, m, p, q, hp, hq, hl, rfl⟩, h⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => ((meas_some n).inter (meas_some m)).inter
      ((measurableSet_lt (measurable_lab n) (measurable_lab m)).inter (((meas_mark n).prodMk (meas_mark m)) mC))

theorem measurableSet_good : MeasurableSet {r | Good r} := by
  have e : {r | Good r} = ((⋂ n, {r : S42.LChain | ∃ p, r n = some p ∧ p ∈ {p : ℝ × L | p.2.2 ≤ 0}}ᶜ) ∩ {r | S42.trunk r < ⊤}) ∩
      ⋂ n, ⋂ m, ⋂ (_ : n ≠ m), (({r : S42.LChain | (r n).isSome} ∩ {r | (r m).isSome}) ∩
        {r | (r n).elim ((0, 0) : L) Prod.snd = (r m).elim ((0, 0) : L) Prod.snd})ᶜ := by
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · refine fun h => ⟨⟨fun n ⟨p, hp, h2⟩ => absurd (h.pos n p hp) (not_lt.2 h2), h.fin⟩, fun n m hnm ⟨⟨hn, hm⟩, h2⟩ => ?_⟩
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hm
      rw [hp, hq] at h2
      exact hnm (h.ne n m p q hp hq h2)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun n p hp => lt_of_not_ge fun h => h1 n ⟨p, hp, h⟩, h2, fun n m p q hp hq e => by_contra fun hnm => h3 n m hnm ⟨⟨by rw [hp]; rfl, by rw [hq]; rfl⟩, ?_⟩⟩
      rw [hp, hq]; exact e
  rw [e]
  refine ((MeasurableSet.iInter fun n => (meas_entry n (measurableSet_le measurable_snd.snd measurable_const)).compl).inter
    (measurableSet_lt measurable_trunk measurable_const)).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      (((meas_some n).inter (meas_some m)).inter (measurableSet_eq_fun (meas_mark n) (meas_mark m))).compl)

/-! ## Chains -/

def obsC : Chain L → Z := Quotient.lift obs fun _ _ h => obs_same h
def goodC : Set (Chain L) := {y | Quotient.lift Good (fun _ _ h => propext ⟨fun g => g.same (SameChain.symm h), fun g => g.same h⟩) y}

theorem obsC_mk (r : S42.LChain) : obsC (Chain.mk r) = obs r := rfl
theorem goodC_mk {r : S42.LChain} : Chain.mk r ∈ goodC ↔ Good r := Iff.rfl
theorem measurable_obsC : Measurable obsC := measurable_from_quotient.2 measurable_obs
theorem measurableSet_goodC : MeasurableSet goodC := measurableSet_quotient.2 measurableSet_good

/-- On the good chains every event is read from the observations. -/
theorem exists_borel {A : Set (Chain L)} (hA : MeasurableSet A) : ∃ V : Set Z, MeasurableSet V ∧ ∀ y ∈ goodC, y ∈ A ↔ obsC y ∈ V := by
  have : StandardBorelSpace (Option (ℝ × L)) := IGBlueprint.Lib.N79_1Std.option_standard
  have hT : MeasurableSet ((Chain.mk : S42.LChain → Chain L) ⁻¹' A) := Chain.measurable_mk hA
  have a1 : AnalyticSet (obs '' (Chain.mk ⁻¹' A ∩ {r | Good r})) := (hT.inter measurableSet_good).analyticSet_image measurable_obs
  have a2 : AnalyticSet (obs '' ((Chain.mk ⁻¹' A)ᶜ ∩ {r | Good r})) := (hT.compl.inter measurableSet_good).analyticSet_image measurable_obs
  have hd : Disjoint (obs '' (Chain.mk ⁻¹' A ∩ {r | Good r})) (obs '' ((Chain.mk ⁻¹' A)ᶜ ∩ {r | Good r})) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩ ⟨s, ⟨hs, hs'⟩, h⟩
    refine hs ?_
    have : Chain.mk s = Chain.mk r := mk_eq.2 (same_of_obs hs' hr' h)
    rw [mem_preimage, this]; exact hr
  obtain ⟨V, h1, h2, hV⟩ := a1.measurablySeparable a2 hd
  refine ⟨V, hV, fun y => Quotient.inductionOn y fun r (hr : Good r) => ⟨fun h => h1 ⟨r, ⟨h, hr⟩, rfl⟩, fun h => ?_⟩⟩
  by_contra h3
  exact Set.disjoint_left.1 h2 ⟨r, ⟨h3, hr⟩, rfl⟩ h

theorem ext_good {P P' : Measure (Chain L)} (h1 : P goodCᶜ = 0) (h2 : P' goodCᶜ = 0) (h : P.map obsC = P'.map obsC) : P = P' := by
  refine Measure.ext fun A hA => ?_
  obtain ⟨V, hV, h3⟩ := exists_borel hA
  have e : ∀ {m : Measure (Chain L)}, m goodCᶜ = 0 → m A = m.map obsC V := fun {m} hR => by
    rw [Measure.map_apply measurable_obsC hV]
    refine measure_congr ?_
    have : ∀ᵐ y ∂m, y ∈ goodC := by rw [ae_iff]; exact hR
    exact this.mono fun y hy => propext (h3 y hy)
  rw [e h1, e h2, h]

/-- **Kernels on the good chains are determined almost everywhere by the tests.** -/
theorem ae_ext {T : Type} [MeasurableSpace T] {μ : Measure T} {Q Q' : T → Measure (Chain L)} (hQ : ∀ p, IsProbabilityMeasure (Q p))
    (hQ' : ∀ p, IsProbabilityMeasure (Q' p)) (h1 : ∀ᵐ p ∂μ, Q p goodCᶜ = 0) (h2 : ∀ᵐ p ∂μ, Q' p goodCᶜ = 0)
    (h : ∀ A, MeasurableSet A → ∀ᵐ p ∂μ, Q' p A = Q p A) : ∀ᵐ p ∂μ, Q' p = Q p := by
  have h3 : ∀ᵐ p ∂μ, ∀ C : S04J1.alg Z, Q' p (obsC ⁻¹' C.1) = Q p (obsC ⁻¹' C.1) :=
    ae_all_iff.2 fun C => h _ (measurable_obsC (S04J1.measurableSet_alg C))
  filter_upwards [h1, h2, h3] with p g1 g2 g3
  have hA : IsSetAlgebra (S04J1.alg Z) := isSetAlgebra_generateSetAlgebra
  have : IsProbabilityMeasure ((Q' p).map obsC) := ⟨by rw [Measure.map_apply measurable_obsC MeasurableSet.univ]; exact (hQ' p).measure_univ⟩
  have : IsProbabilityMeasure ((Q p).map obsC) := ⟨by rw [Measure.map_apply measurable_obsC MeasurableSet.univ]; exact (hQ p).measure_univ⟩
  refine ext_good g2 g1 (ext_of_generate_finite (S04J1.alg Z) S04J1.gen_alg (fun s hs t ht _ => hA.inter_mem hs ht) (fun s hs => ?_) (by simp))
  have ms := S04J1.measurableSet_alg ⟨s, hs⟩
  rw [Measure.map_apply measurable_obsC ms, Measure.map_apply measurable_obsC ms]
  exact g3 ⟨s, hs⟩

end CriticalFK.P452
