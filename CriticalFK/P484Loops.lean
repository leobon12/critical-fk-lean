import CriticalFK.P484LengthMeas
import CriticalFK.P484Tree
import CriticalFK.P158Glue

/-! P484: nearness of the loops: open in the parametrizations, and an event for fixed ones. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S48

variable {D : S08.Filling}

/-- `LoopsNear` for any parametrizations. -/
def LoopsBody (ε : ℝ) (𝒦 : Set (Set ℂ)) (J : I01.JoinedDisk D.1 D.2)
    (t : S09.SourceLoop (capSample J) → ST3.ParametrizedLoop) (y : LoopDisk) : Prop :=
  ∃ (A : Set (S09.SourceLoop (capSample J))) (B : Set (ST3.Occurrence y.2)) (e : A ≃ B),
    capLoop J ∉ A ∧
    (∀ i : A, ST3.dLoop (ST3.loopOf (t i.val)) (ST3.occurrenceLoop (e i).val) < ε ∧
      |(S03.bluePerimeter (ST1.representative J.sample.1) i.val : ℝ) / D.1 -
        cutLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
      |(S03.redPerimeter (ST1.representative J.sample.1) i.val : ℝ) / D.1 -
        cutLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
    (∀ i, i ∉ A → i ≠ capLoop J →
      (ST3.loopOf (t i)).diameter < ε ∨ InsideOne ε 𝒦 (range (t i))) ∧
    ∀ j, j ∉ B → (ST3.occurrenceLoop j).diameter < ε ∨ InsideOne ε 𝒦 (ST3.occurrenceLoop j).trace

theorem isOpen_loops (ε : ℝ) (𝒦 : Set (Set ℂ)) (J : I01.JoinedDisk D.1 D.2) (y : LoopDisk) :
    IsOpen {t | LoopsBody ε 𝒦 J t y} := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨A, B, e, h1, h2, h3, h4⟩
  have hev : ∀ i, Continuous fun t' : S09.SourceLoop (capSample J) → ST3.ParametrizedLoop => t' i :=
    fun i => continuous_apply i
  have hdi : Continuous ST3.Loop.diameter :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun a b => ST3.diameter_lipschitz a b).continuous
  have a1 : ∀ᶠ t' : S09.SourceLoop (capSample J) → ST3.ParametrizedLoop in 𝓝 t, ∀ i : A,
      ST3.dLoop (ST3.loopOf (t' i.val)) (ST3.occurrenceLoop (e i).val) < ε := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun t' : S09.SourceLoop (capSample J) → ST3.ParametrizedLoop =>
        dist (ST3.loopOf (t' i.val)) (ST3.occurrenceLoop (e i).val) :=
      (ST3.loopOf_continuous.comp (hev _)).dist continuous_const
    exact hc.continuousAt.eventually_lt_const (h2 i).1
  have a2 : ∀ᶠ t' : S09.SourceLoop (capSample J) → ST3.ParametrizedLoop in 𝓝 t, ∀ i, i ∉ A → i ≠ capLoop J →
      (ST3.loopOf (t' i)).diameter < ε ∨ InsideOne ε 𝒦 (range (t' i)) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ∉ A ∧ i ≠ capLoop J
    · rcases h3 i hi.1 hi.2 with h | h
      · have hc : Continuous fun t' : S09.SourceLoop (capSample J) → ST3.ParametrizedLoop =>
            (ST3.loopOf (t' i)).diameter :=
          hdi.comp (ST3.loopOf_continuous.comp (hev _))
        exact (hc.continuousAt.eventually_lt_const h).mono fun _ h _ _ => .inl h
      · have ho := ((isOpen_inside (K := ST3.LoopCircle) ε 𝒦 isCompact_univ).preimage (hev i)).mem_nhds (x := t) (by
            simpa only [mem_preimage, mem_ofPred_eq, image_univ] using h)
        filter_upwards [ho] with t' h' _ _
        simp only [mem_preimage, mem_ofPred_eq, image_univ] at h'
        exact .inr h'
    · exact .of_forall fun _ h h' => absurd ⟨h, h'⟩ hi
  filter_upwards [a1, a2] with t' b1 b2
  exact ⟨A, B, e, h1, fun i => ⟨b1 i, (h2 i).2⟩, b2, h4⟩

/-! ### The loops of the disk as a sequence -/

def noLoop : ST3.Loop := ST3.loopOf (ContinuousMap.const _ OnePoint.infty)

/-- The loop number `n`, a constant loop if there is none. -/
def loopNo (Γ : ST3.LoopCollection) (n : ℕ) : ST3.Loop := (S07.loopEnumerator Γ n).elim noLoop fun p => p.1.1

theorem measurable_loopNo (n : ℕ) : Measurable fun Γ => loopNo Γ n := by
  have hg : Measurable fun o : Option (ST3.NonconstantLoop × ℕ) => o.elim noLoop fun p => p.1.1 :=
    P158.opt_meas (measurable_subtype_coe.comp measurable_fst)
  exact hg.comp ((measurable_pi_apply n).comp P140.LoopEnumeration_exists_of.1)

theorem measurable_present (n : ℕ) : MeasurableSet {Γ | (S07.loopEnumerator Γ n).isSome} := by
  have hg : Measurable fun o : Option (ST3.NonconstantLoop × ℕ) => o.isSome :=
    P158.opt_meas (by simp)
  exact (hg.comp ((measurable_pi_apply n).comp P140.LoopEnumeration_exists_of.1)) (measurableSet_singleton true)

/-- The occurrences are the numbers of the loops which are present. -/
theorem exists_number {Γ : ST3.LoopCollection} (j : ST3.Occurrence Γ) :
    ∃ n, S07.loopEnumerator Γ n = some j.val := ((P140.LoopEnumeration_exists_of.2 Γ).1 _).1 j.2

theorem loopNo_eq {Γ : ST3.LoopCollection} {j : ST3.Occurrence Γ} {n : ℕ} (h : S07.loopEnumerator Γ n = some j.val) :
    loopNo Γ n = ST3.occurrenceLoop j := by rw [loopNo, h]; rfl

theorem exists_occurrence {Γ : ST3.LoopCollection} {n : ℕ} (h : (S07.loopEnumerator Γ n).isSome) :
    ∃ j : ST3.Occurrence Γ, S07.loopEnumerator Γ n = some j.val := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  exact ⟨⟨p, ((P140.LoopEnumeration_exists_of.2 Γ).1 _).2 ⟨n, hp⟩⟩, hp⟩

/-- `LoopsBody` coded by finitely many numbers; `L` is a reading of the lengths, `I` the unresolved sets. -/
def LoopsCode (ε : ℝ) (I : Set ST3.Sphere → Prop) (L : ST3.Loop → ℝ) (J : I01.JoinedDisk D.1 D.2)
    (t : S09.SourceLoop (capSample J) → ST3.ParametrizedLoop) (Γ : ST3.LoopCollection)
    (A : Finset (S09.SourceLoop (capSample J))) (g : S09.SourceLoop (capSample J) → ℕ) : Prop :=
  (capLoop J ∉ A ∧ ∀ i ∈ A, ∀ i' ∈ A, g i = g i' → i = i') ∧
  (∀ i, i ∈ A → (S07.loopEnumerator Γ (g i)).isSome ∧ ST3.dLoop (ST3.loopOf (t i)) (loopNo Γ (g i)) < ε ∧
      |(S03.bluePerimeter (ST1.representative J.sample.1) i : ℝ) / D.1 - L (loopNo Γ (g i))| < ε ∧
      |(S03.redPerimeter (ST1.representative J.sample.1) i : ℝ) / D.1 - L (loopNo Γ (g i))| < ε) ∧
  (∀ i, i ∉ A → i ≠ capLoop J → (ST3.loopOf (t i)).diameter < ε ∨ I (range (t i))) ∧
  ∀ n, (∀ i ∈ A, g i ≠ n) → (S07.loopEnumerator Γ n).isSome → (loopNo Γ n).diameter < ε ∨ I (loopNo Γ n).trace

theorem loops_iff {ε : ℝ} {𝒦 : Set (Set ℂ)} {J : I01.JoinedDisk D.1 D.2}
    {t : S09.SourceLoop (capSample J) → ST3.ParametrizedLoop} {y : LoopDisk} {I : Set ST3.Sphere → Prop}
    {L : ST3.Loop → ℝ} (hI : ∀ S, InsideOne ε 𝒦 S ↔ I S)
    (hL : ∀ j : ST3.Occurrence y.2, cutLength y.1.1 (ST3.occurrenceLoop j) = L (ST3.occurrenceLoop j)) :
    LoopsBody ε 𝒦 J t y ↔ ∃ A g, LoopsCode ε I L J t y.2 A g := by
  have hinj := (P140.LoopEnumeration_exists_of.2 y.2).2
  constructor
  · rintro ⟨A, B, e, h1, h2, h3, h4⟩
    choose f hf using fun j : ST3.Occurrence y.2 => exists_number j
    let g : S09.SourceLoop (capSample J) → ℕ := fun i => if h : i ∈ A then f (e ⟨i, h⟩).val else 0
    have hg : ∀ i (h : i ∈ A), g i = f (e ⟨i, h⟩).val := fun i h => dite_eq_left h
    have hm : ∀ i, i ∈ A.toFinite.toFinset ↔ i ∈ A := fun i => Set.Finite.mem_toFinset _
    refine ⟨A.toFinite.toFinset, g, ⟨fun h => h1 ((hm _).1 h), fun i hi i' hi' h => ?_⟩, fun i hi => ?_, fun i hi hi' => ?_,
      fun n hn hs => ?_⟩
    · rw [hm] at hi hi'
      rw [hg i hi, hg i' hi'] at h
      have h5 := hf (e ⟨i, hi⟩).val
      rw [h, hf (e ⟨i', hi'⟩).val] at h5
      have := e.injective (Subtype.ext (Subtype.ext (Option.some.inj h5)))
      exact (congrArg Subtype.val this).symm
    · rw [hm] at hi
      rw [hg i hi, loopNo_eq (hf _), ← hL]
      exact ⟨by rw [hf]; rfl, h2 ⟨i, hi⟩⟩
    · rw [← hI]; exact h3 i (fun h => hi ((hm i).2 h)) hi'
    · obtain ⟨j, hj⟩ := exists_occurrence hs
      rw [loopNo_eq hj, ← hI]
      refine h4 j fun hB => ?_
      have hi := (e.symm ⟨j, hB⟩).2
      refine hn _ ((hm _).2 hi) ?_
      rw [hg _ hi]
      refine hinj _ _ j.val ?_ hj
      rw [hf]; simp
  · rintro ⟨A, g, ⟨h1, h2⟩, h3, h4, h5⟩
    choose o ho using fun i : (A : Set (S09.SourceLoop (capSample J))) => exists_occurrence (h3 i.1 i.2).1
    have hoi : Function.Injective o := fun i i' h => by
      refine Subtype.ext (h2 _ i.2 _ i'.2 (hinj _ _ (o i).val (ho i) ?_))
      rw [h]; exact ho i'
    refine ⟨A, range o, Equiv.ofInjective o hoi, h1, fun i => ?_, fun i hi hi' => (or_congr_right (hI _)).2 (h4 i hi hi'), fun j hj => ?_⟩
    · have := (h3 i.1 i.2).2
      rw [loopNo_eq (ho i), ← hL] at this
      exact this
    · obtain ⟨n, hn⟩ := exists_number j
      rw [hI, ← loopNo_eq hn]
      refine h5 n (fun i hi h => hj ⟨⟨i, hi⟩, ?_⟩) (by rw [hn]; rfl)
      apply Subtype.ext
      have := ho ⟨i, hi⟩
      rw [show g (⟨i, hi⟩ : (A : Set (S09.SourceLoop (capSample J)))).1 = n from h, hn] at this
      exact (Option.some.inj this).symm

variable {Ω : Type} [MeasurableSpace Ω]

theorem measurable_trace_no (T : TreeSpace Ω) (hT : IsDiskTree T) (n : ℕ) :
    MeasurableSet {p : Ω × ST3.Sphere | p.2 ∈ (loopNo (T.disk p.1).2 n).trace} :=
  P39.trace_membership_measurable.preimage
    (((measurable_loopNo n).comp (hT.2.1.snd.comp measurable_fst)).prodMk measurable_snd)

/-- For fixed parametrizations nearness of the loops is an event up to null sets. -/
theorem null_loops {T : TreeSpace Ω} (hT : IsDiskTree T) {ε : ℝ} (J : I01.JoinedDisk D.1 D.2)
    (t : S09.SourceLoop (capSample J) → ST3.ParametrizedLoop) (d : ℕ) :
    NullMeasurableSet {ω | LoopsBody ε (cells T d ω) J t (T.disk ω)} T.law := by
  have := hT.1
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_length
  have hid : NiceView fun _ : Ω => (id : ℂ → ℂ) := ⟨fun _ => continuous_id, fun u => measurable_const⟩
  have ml : ∀ n, Measurable fun ω => loopNo (T.disk ω).2 n := fun n => (measurable_loopNo n).comp hT.2.1.snd
  have mL : ∀ n, Measurable fun ω => Λ ((T.disk ω).1.1.1, loopNo (T.disk ω).2 n) := fun n =>
    hΛ.comp (hT.2.1.fst.fst.fst.prodMk (ml n))
  have mp : ∀ n, MeasurableSet {ω | (S07.loopEnumerator (T.disk ω).2 n).isSome} := fun n =>
    hT.2.1.snd (measurable_present n)
  have key : NullMeasurableSet {ω | ∃ A g, LoopsCode ε (InsideView T ε d ω id) (fun η => Λ ((T.disk ω).1.1.1, η)) J t
      (T.disk ω).2 A g} T.law := by
    refine null_ex fun A => null_ex fun g => (null_const _).inter ((null_all fun i => null_all fun _ => ?_).inter
      ((null_all fun i => null_all fun _ => null_all fun _ => (null_const _).union
        (null_inside hT T.law (A := fun _ => range (t i)) (measurable_snd (isCompact_range (t i).continuous).measurableSet) d
          measurable_id hid)).inter (null_all fun n => null_all fun _ => null_imp (mp n) (NullMeasurableSet.union ?_
            (null_inside hT T.law (measurable_trace_no T hT n) d measurable_id hid)))))
    · have hc : Measurable fun η : ST3.Loop => ST3.dLoop (ST3.loopOf (t i)) η :=
        (continuous_const.dist continuous_id : Continuous fun η : ST3.Loop => dist (ST3.loopOf (t i)) η).measurable
      exact ((mp _).inter ((measurableSet_lt (hc.comp (ml _)) measurable_const).inter
        ((measurableSet_lt (measurable_const.sub (mL _)).abs measurable_const).inter
          (measurableSet_lt (measurable_const.sub (mL _)).abs measurable_const)))).nullMeasurableSet
    · exact (measurableSet_lt (P39.diameter_measurable.comp (ml n)) measurable_const).nullMeasurableSet
  refine key.congr ?_
  filter_upwards [ae_her hT d, ae_her hT 1] with ω h1 h2
  obtain ⟨⟨h3, -⟩, -⟩ := h2
  refine propext (loops_iff (fun S => insideOne_iff h1 S) fun j => ?_).symm
  exact hΛ' _ _ (h3.2.2.2.2.1.1 j) (h3.2.2.2.2.2 j)

end CriticalFK.P484
