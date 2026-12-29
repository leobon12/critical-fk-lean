import CriticalFK.P1691Mix
import CriticalFK.P1691Joint
import CriticalFK.P1691Hset
import CriticalFK.P910Branch

/-! P1691: **the hole bound.** The volume of a critical disk is spread out, whatever the fan shows below its child i, as soon as another child has
a large perimeter: the volume of this other child is independent of everything else. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P1691
open I01 S48 P657 P842 P910

abbrev wordAt (w : Window) (x : FanInput) : Word := P800.wordOf (rootRecord w x)
abbrev pick (q : Word) (i : ℕ) : ℕ := pickOf q.1 q.2 i

/-- The children i and i' are detached disks of different perimeters, the perimeter of the second one lies in `P`. -/
def Pair (i i' : ℕ) (P : Set ℕ) (q : Word) : Prop :=
  i < q.2.length ∧ pick q i' < q.2.length ∧ size q.1 q.2 (pick q i') ∈ P ∧ size q.1 q.2 (pick q i) ≠ size q.1 q.2 (pick q i') ∧
    rest q.1 q.2 < size q.1 q.2 (pick q i)

theorem word_eq {w : Window} {x : FanInput} {J : JoinedDisk x.1.1 x.1.2} (hJ : joinedDisk x.1.2 = some J) :
    wordAt w x = (callerSplit (seeded J x.2) (startCaller J x.2 w), callerSteps (seeded J x.2) (startCaller J x.2 w)) := by
  simp only [wordAt, P800.wordOf, rootRecord, hJ]

/-- One generation of the walk, read in the copy of the detached disk. -/
theorem walk_split {win : Windows} {w : Window} {x : FanInput} {v : ℕ → FanInput} (hm : BranchSeedMatch win w (x, v)) {A : Set ℕ} {i i' : ℕ}
    {a : List ℕ} {P : Set ℕ} (hg : Pair i i' P (wordAt w x)) :
    x ∈ Walks w A (i :: a) ↔ v (pick (wordAt w x) i) ∈ Walks (win w (wordAt w x) (pick (wordAt w x) i)) A a := by
  obtain ⟨J, hJ, hc⟩ := hm
  have hq := word_eq (w := w) hJ
  set c := startCaller J x.2 w with hcd
  have hv : P656.CallerValid c := P656.fan_valid x.1 J x.2 w [] rfl
  obtain ⟨h1, -, -, -, h5⟩ := hg
  set e := pick (wordAt w x) i with he
  have hl : (wordAt w x).2.length = (callerTrace (seeded J x.2) c).length := by rw [hq]; exact steps_length (x := seeded J x.2) c
  have hne : callerTrace (seeded J x.2) c ≠ [] := by
    intro h0; rw [hl, h0] at h1; simp at h1
  have hes : e = sel (cut (seeded J x.2) c) i := by rw [he, pick, pickOf, hq, cut_eq hne]
  have hlt : e < (callerTrace (seeded J x.2) c).length := by
    by_contra h
    rw [← hl] at h
    unfold size at h5
    rw [ite_eq_right h] at h5; omega
  obtain ⟨ev, hev⟩ : ∃ ev, (callerTrace (seeded J x.2) c)[e]? = some ev := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hsz : size (wordAt w x).1 (wordAt w x).2 e = ev.child.filling.1 := by rw [hq]; exact size_eq hev
  rw [hsz, hq] at h5
  have h6 : rest (callerSplit (seeded J x.2) c) (callerSteps (seeded J x.2) c) < (detachedCaller (seeded J x.2) c ev).disk.filling.1 := by
    rw [detached_disk]; exact h5
  obtain ⟨J', hJ', φ, hs⟩ := hc e ev hev ((Nat.zero_le _).trans_lt h5)
  have hw := seed_way (A := A) hs a
  have hchild := child_iff hv (i := i) h6
  rw [hl] at h1
  constructor
  · rintro ⟨J1, hJ1, d, h7, h8, h9⟩
    obtain rfl := Option.some.inj (hJ.symm.trans hJ1)
    obtain ⟨-, ev', h10, rfl⟩ := (child_iff hv h8).1 h7
    rw [← hes, hev] at h10
    obtain rfl := Option.some.inj h10
    exact ⟨J', hJ', hw.1 h9⟩
  · rintro ⟨J1, hJ1, h7⟩
    obtain rfl := Option.some.inj (hJ'.symm.trans hJ1)
    exact ⟨J, hJ, _, hchild.2 ⟨h1, ev, by rw [← hes]; exact hev, rfl⟩, h6, hw.2 h7⟩

/-- The event below child i, read from word, fillings and tapes. -/
def Below (win : Windows) (w : Window) (A : Set ℕ) (i i' : ℕ) (a : List ℕ) (P : Set ℕ) : Set ((Word × P800.Fillings) × Tapes) :=
  {p | Pair i i' P p.1.1 ∧ (p.1.2 (pick p.1.1 i), p.2 (pick p.1.1 i)) ∈ Walks (win w p.1.1 (pick p.1.1 i)) A a}

theorem below_measurable (win w A i i' a P) : MeasurableSet (Below win w A i i' a P) := by
  have e : Below win w A i i' a P = ⋃ q : Word, {p : (Word × P800.Fillings) × Tapes | p.1.1 = q} ∩ ({_p | Pair i i' P q} ∩
      {p | (p.1.2 (pick q i), p.2 (pick q i)) ∈ Walks (win w q (pick q i)) A a}) := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
    rfl
  rw [e]
  refine .iUnion fun q => .inter (measurable_fst.fst (MeasurableSet.of_discrete (s := {q}))) (.inter (.const _) ?_)
  exact (((measurable_pi_apply _).comp measurable_fst.snd).prodMk ((measurable_pi_apply _).comp measurable_snd)) (walks_measurable _ A a)

theorem fresh_tapes {k : ℕ} (hk : 2 ≤ k) {w : Window} (hw : ValidWindow k w) {N : Set ((Word × P800.Fillings) × Tapes)} (mN : MeasurableSet N)
    (S : Set ℕ) : ((fanLaw k).prod tapesLaw) {v | vol v.1.1 ∈ S ∧ ((wordAt w v.1, fillings w v.1), childTapes w v.1 (rawTapes w v)) ∈ N} =
      ∫⁻ T, fanLaw k {x | vol x.1 ∈ S ∧ ((wordAt w x, fillings w x), T) ∈ N} ∂tapesLaw := by
  have hr := P798.Gap1_of.1 w
  have hf := P800.fillings_measurable w
  have hR := raw_of hk hw
  have hdf : Measurable fun x : FanInput => (x.1, P956.recFill w x) := measurable_fst.prodMk (P956.recFill_measurable w hr hf)
  have hct := (P956.childTapes_measurable w hR.1).comp (measurable_fst.prodMk hR.2.1)
  have hj := joint_disk w P841.Gap4_of (by omega) hR hr hf
  have mw : Measurable P800.wordOf := measurable_fst.prodMk measurable_snd.fst
  let N' : Set ((S08.Filling × (Record × (ℕ → S08.Filling))) × Tapes) := {p | vol p.1.1 ∈ S ∧ ((P800.wordOf p.1.2.1, p.1.2.2), p.2) ∈ N}
  have mN' : MeasurableSet N' := (measurable_fst.fst (MeasurableSet.of_discrete (s := {D : S08.Filling | vol D ∈ S}))).inter
    ((((mw.comp measurable_fst.snd.fst).prodMk measurable_fst.snd.snd).prodMk measurable_snd) mN)
  have : IsProbabilityMeasure ((fanLaw k).map fun x => (x.1, P956.recFill w x)) :=
    (Measure.isProbabilityMeasure_map_iff hdf.aemeasurable).2 inferInstance
  have h1 := congrArg (fun μ => μ N') hj
  beta_reduce at h1
  have hv : Measurable fun v : FanInput × Tapes => ((v.1.1, P956.recFill w v.1), childTapes w v.1 (rawTapes w v)) :=
    (hdf.comp measurable_fst).prodMk hct
  rw [Measure.map_apply hv mN', Measure.prod_apply_symm mN'] at h1
  refine h1.trans (lintegral_congr fun T => ?_)
  rw [Measure.map_apply hdf (measurable_prodMk_right mN')]
  rfl

/-- **The hole bound.** -/
theorem hole_bound {i i' : ℕ} {a : List ℕ} {A P : Set ℕ} {M : ℝ≥0∞} (h0 : M ≠ ⊤) {v : ℕ} (hM : ∀ p ∈ P, ∀ j ≤ v, P480.crit p {D | vol D = j} ≤ M)
    {k : ℕ} (hk : 2 ≤ k) :
    fanLaw k {x | vol x.1 = v ∧ Pair i i' P (wordAt none x) ∧ x ∈ Walks none A (i :: a)} ≤ M * fanLaw k (Walks none A (i :: a)) := by
  obtain ⟨win, hwin⟩ := P799.Gap2_of
  have hw : ValidWindow k none := by intro p hp; cases hp
  have mN := below_measurable win none A i i' a P
  have hmatch := match_ae hwin hk hw
  have mpf : MeasurePreserving Prod.fst ((fanLaw k).prod tapesLaw) (fanLaw k) := measurePreserving_fst
  have mW := walks_measurable none A (i :: a)
  have hr := P798.Gap1_of.1 none
  have mw : Measurable (wordAt none) := (measurable_fst.prodMk measurable_snd.fst : Measurable P800.wordOf).comp hr
  have mL : MeasurableSet {x : FanInput | vol x.1 = v ∧ Pair i i' P (wordAt none x) ∧ x ∈ Walks none A (i :: a)} :=
    (measurable_fst (MeasurableSet.of_discrete (s := {D : S08.Filling | vol D = v}))).inter
      ((mw (MeasurableSet.of_discrete (s := {q | Pair i i' P q}))).inter mW)
  have e1 := fresh_tapes hk hw mN {v}
  have e2 := fresh_tapes hk hw mN univ
  simp only [mem_univ, true_and, mem_singleton_iff] at e1 e2
  have key : ∀ᵐ y ∂(fanLaw k).prod tapesLaw, (((wordAt none y.1, fillings none y.1), childTapes none y.1 (rawTapes none y)) ∈ Below win none A i i' a P ↔
      Pair i i' P (wordAt none y.1) ∧ y.1 ∈ Walks none A (i :: a)) := by
    filter_upwards [hmatch] with y hy
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (walk_split hy h1).2 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (walk_split hy h1).1 h2⟩
  calc _ = ((fanLaw k).prod tapesLaw) {y | vol y.1.1 = v ∧ ((wordAt none y.1, fillings none y.1), childTapes none y.1 (rawTapes none y)) ∈ Below win none A i i' a P} := by
        rw [← mpf.measure_preimage mL.nullMeasurableSet]
        refine measure_congr ?_
        filter_upwards [key] with y hy
        exact propext (and_congr_right fun _ => hy.symm)
    _ = _ := e1
    _ ≤ ∫⁻ T, M * fanLaw k {x | ((wordAt none x, fillings none x), T) ∈ Below win none A i i' a P} ∂tapesLaw := by
        refine lintegral_mono fun T => ?_
        let G : Set (P800.Observation × P800.Fillings) := {p | ((p.1.1, p.2), T) ∈ Below win none A i i' a P}
        have mG : MeasurableSet G := ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_const) mN
        have hsz : ∀ q : Word, pick q i' < q.2.length → size q.1 q.2 (pick q i') = (S08.childPerimeters q.1 q.2)[pick q i']?.getD 0 := fun q h => ite_eq_left h
        refine root_bound P959.PhysicalRouteLaw_of hk hw (fun q => pick q i') h0 hM mG ?_ ?_
        · rintro q f ⟨⟨-, h1, h2, -⟩, -⟩
          exact ⟨h1, by rw [← hsz _ h1]; exact h2⟩
        · intro q f D
          refine and_congr_right fun h1 => ?_
          have h2 : pick q.1 i ≠ pick q.1 i' := fun h => h1.2.2.2.1 (by rw [h])
          change (Function.update f (pick q.1 i') D (pick q.1 i), _) ∈ _ ↔ _
          rw [Function.update_of_ne h2]
    _ = M * ((fanLaw k).prod tapesLaw) {y | ((wordAt none y.1, fillings none y.1), childTapes none y.1 (rawTapes none y)) ∈ Below win none A i i' a P} := by
        rw [e2, lintegral_const_mul' _ _ h0]
    _ ≤ M * ((fanLaw k).prod tapesLaw) (Prod.fst ⁻¹' Walks none A (i :: a)) := by
        refine mul_le_mul_right (measure_mono_ae ?_) _
        filter_upwards [key] with y hy h using (hy.1 h).2
    _ = _ := by rw [mpf.measure_preimage mW.nullMeasurableSet]

end CriticalFK.P1691
