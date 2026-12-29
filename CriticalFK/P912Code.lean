import CriticalFK.P658Contracts
import CriticalFK.P912Seeds
import CriticalFK.P492Tape

/-! P912: at a fixed finite disk, nearness to a limit fan sees of the seeds only a countable code and finitely many numbers. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P912
open S48 I01

/-- The addresses which are compared. -/
def small (d : ℕ) (ε : ℝ) : Set (List ℕ) := {a | a.length ≤ d ∧ ∀ i ∈ a, (i : ℝ) < 1 / ε}

/-- The number of the labels and list entries which are compared. -/
def top (ε : ℝ) : ℕ := ⌈1 / ε⌉₊

theorem lt_top_iff {ε : ℝ} {j : ℕ} : j < top ε ↔ (j : ℝ) < 1 / ε := Nat.lt_ceil

theorem small_finite (d : ℕ) (ε : ℝ) : (small d ε).Finite := by
  refine ((List.finite_length_le (Fin (top ε)) d).image (List.map Fin.val)).subset ?_
  rintro a ⟨h1, h2⟩
  refine ⟨a.pmap (fun i hi => ⟨i, hi⟩) fun i hi => lt_top_iff.2 (h2 i hi), by simpa using h1, ?_⟩
  simp [List.map_pmap]

instance (d : ℕ) (ε : ℝ) : Finite (small d ε) := small_finite d ε

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2)

abbrev JCl := FanCaller (ST1.representative J.sample.1)

/-- The combinatorial part of what is read at one caller. -/
abbrev Rec (N : ℕ) := JCl J × Bool × S08.SideLengths × List F14.Step × (Fin N → Option ℕ)

def record (N : ℕ) (u : Seeds) (c : JCl J) : Rec J N :=
  (c, callerDirection (seeded J u) c, callerSplit (seeded J u) c, callerSteps (seeded J u) c, fun j => c.targetAt (seeded J u) j)

def code (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (u : Seeds) (a : small d ε) : Option (Rec J (top ε)) :=
  (fanFrom J u w a).map (record J (top ε) u)

/-- The numbers read at one caller: source, then list. -/
def numOf (u : Seeds) : Option (JCl J) → ℕ → ℝ
  | none, _ => 0
  | some c, 0 => sourceSeed u c.disk.key
  | some c, j + 1 => targetSeed u c.poolKey j

abbrev Index (d : ℕ) (ε : ℝ) := small d ε × Fin (top ε + 1)

def num (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (u : Seeds) (i : Index d ε) : ℝ := numOf J u (fanFrom J u w i.1) i.2

/-! Measurability in the seeds. -/

theorem fanFrom_measurable (w : Option (ℕ × ℕ)) (a : List ℕ) : Measurable fun u : Seeds => fanFrom J u w a := by
  have h1 : Measurable fun u : Seeds => startCaller J u w := by
    cases w with
    | none => exact freshCaller_measurable J.sample J.interior true
    | some w => exact measurable_const
  exact measurable_varying (B := Option (JCl J)) (f := fun u c => descendCaller (seeded J u) c a)
    (descendCaller_measurable J.sample a) h1

theorem direction_measurable (c : JCl J) : Measurable fun u : Seeds => callerDirection (seeded J u) c :=
  (measurable_of_countable fun b : Bool => c.positive && b).comp (physicalDirection_measurable J.sample c.disk.outerFlag)

theorem measurableSet_record (N : ℕ) (c : JCl J) (r : Rec J N) : MeasurableSet {u : Seeds | record J N u c = r} := by
  obtain ⟨c', b, s, l, t⟩ := r
  have h0 : {u : Seeds | record J N u c = (c', b, s, l, t)} = {_u : Seeds | c = c'} ∩ ({u | callerDirection (seeded J u) c = b} ∩
      ({u | callerSplit (seeded J u) c = s} ∩ ({u | callerSteps (seeded J u) c = l} ∩
        ⋂ j : Fin N, {u | c.targetAt (seeded J u) j = t j}))) := by
    ext u; simp [record, funext_iff]
  rw [h0]
  refine (MeasurableSet.const _).inter ((direction_measurable J c (measurableSet_singleton b)).inter (.inter ?_ (.inter ?_ (.iInter fun j => ?_))))
  · exact target_measurable J.sample c (MeasurableSet.of_discrete (s := {o : Option ℕ |
      (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf (o.getD c.active))).lengths = s}))
  · exact callerTrace_measurable J.sample c (MeasurableSet.of_discrete (s := {o : List (Ev J.sample) | o.map (·.step) = l}))
  · exact targetAt_measurable J.sample c j (MeasurableSet.of_discrete (s := {t j}))

theorem measurableSet_code (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (κ : small d ε → Option (Rec J (top ε))) :
    MeasurableSet {u | code J w d ε u = κ} := by
  have h0 : {u | code J w d ε u = κ} = ⋂ a : small d ε, ⋃ o : Option (JCl J), {u | fanFrom J u w a = o} ∩
      {u | o.map (record J (top ε) u) = κ a} := by
    ext u; simp [code, funext_iff]
  rw [h0]
  refine .iInter fun a => .iUnion fun o => (fanFrom_measurable J w a (MeasurableSet.of_discrete (s := {o}))).inter ?_
  cases o with
  | none => simp
  | some c =>
    cases h : κ a with
    | none => simp
    | some r => simpa using measurableSet_record J (top ε) c r

theorem num_measurable (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (i : Index d ε) : Measurable fun u => num J w d ε u i := by
  refine measurable_varying (f := fun u o => numOf J u o i.2) (fun o => ?_) (fanFrom_measurable J w i.1)
  cases o with
  | none => exact measurable_const
  | some c =>
    cases (i.2 : ℕ) with
    | zero => exact measurable_pi_apply _
    | succ j => exact measurable_pi_apply _

/-! What nearness reads. -/

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z)

def limOf (z : Z) (a : List ℕ) : ℕ → ℝ
  | 0 => Φ.marks z a 0
  | j + 1 => Φ.marks z (Φ.rim z a).birth (j + 1)

/-- The comparisons which vary continuously with the seeds. -/
def Box (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (u : Seeds) (z : Z) : Prop :=
  ∀ i : Index d ε, |num J w d ε u i - limOf Φ z i.1 i.2| < ε

theorem box_of_near {w : Option (ℕ × ℕ)} {d : ℕ} {ε : ℝ} {u : Seeds} {F : Frame D} {z : Z}
    (h : CallersNear Φ w d ε (D, u) F z) : Box F.cap Φ w d ε u z := by
  rintro ⟨⟨a, ha⟩, j, hj⟩
  obtain ⟨c, hc, hn⟩ := h a ha.1 ha.2
  have hc' : fanFrom F.cap u w a = some c := hc
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := hn
  unfold num
  dsimp only
  rw [hc']
  cases j with
  | zero => exact h7
  | succ j => exact h8 j (lt_top_iff.1 (Nat.lt_of_succ_lt_succ hj))

theorem callers_congr {w : Option (ℕ × ℕ)} {d : ℕ} {ε : ℝ} {u u' : Seeds} {F : Frame D} {z : Z}
    (hcode : code F.cap w d ε u = code F.cap w d ε u') (hbox : Box F.cap Φ w d ε u' z)
    (h : CallersNear Φ w d ε (D, u) F z) : CallersNear Φ w d ε (D, u') F z := by
  intro a h1 h2
  obtain ⟨c, hc, hn⟩ := h a h1 h2
  have hc' : fanFrom F.cap u w a = some c := hc
  have hk := congrFun hcode ⟨a, h1, h2⟩
  unfold code at hk
  dsimp only at hk
  rw [hc', Option.map_some, eq_comm, Option.map_eq_some_iff] at hk
  obtain ⟨c', hc2, hr⟩ := hk
  simp only [record, Prod.mk.injEq] at hr
  obtain ⟨rfl, e1, e2, e3, e4⟩ := hr
  obtain ⟨n1, n2, n3, n4, n5, n6, -, -, n9, n10⟩ := hn
  have hb (j : ℕ) (hj : j < top ε + 1) := hbox (⟨a, h1, h2⟩, ⟨j, hj⟩)
  unfold num at hb
  dsimp only at hb
  rw [hc2] at hb
  refine ⟨c', hc2, n1, n2, n3, n4, n5, fun ha => ?_, hb 0 (Nat.succ_pos _), fun j hj => hb (j + 1) (Nat.succ_lt_succ (lt_top_iff.2 hj)),
    fun j hj hs => ?_, fun hp => ?_⟩
  · exact e1.trans (n6 ha)
  · obtain ⟨t, t1, t2⟩ := n9 j hj hs
    exact ⟨t, (congrFun e4 ⟨j, lt_top_iff.2 hj⟩).trans t1, t2⟩
  · have := n10 hp
    change PathNearLate ε c'.disk.filling.1 (callerSplit (seeded F.cap u') c') (callerSteps (seeded F.cap u') c') _
    rw [e2, e3]
    exact this

variable {J} in
theorem near_congr (hJ : joinedDisk D.2 = some J) {w : Option (ℕ × ℕ)} {d : ℕ} {ε : ℝ} {u u' : Seeds} {z : Z}
    (hcode : code J w d ε u = code J w d ε u') (hbox : Box J Φ w d ε u' z) (h : FanNear Φ w d ε (D, u) z) :
    FanNear Φ w d ε (D, u') z := by
  obtain ⟨F, hF, h1, h2⟩ := h
  obtain rfl : F.cap = J := Option.some.inj (hF.symm.trans hJ)
  exact ⟨F, hF, h1, callers_congr Φ hcode hbox h2⟩

variable {J} in
theorem near_box (hJ : joinedDisk D.2 = some J) {w : Option (ℕ × ℕ)} {d : ℕ} {ε : ℝ} {u : Seeds} {z : Z}
    (h : FanNear Φ w d ε (D, u) z) : Box J Φ w d ε u z := by
  obtain ⟨F, hF, -, h2⟩ := h
  obtain rfl : F.cap = J := Option.some.inj (hF.symm.trans hJ)
  exact box_of_near Φ h2

/-- Countably many seeds with a given code, whose numbers are dense among those of all such seeds. -/
theorem exists_dense (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (κ : small d ε → Option (Rec J (top ε))) :
    ∃ U : Set Seeds, U.Countable ∧ (∀ u ∈ U, code J w d ε u = κ) ∧
      ∀ u, code J w d ε u = κ → num J w d ε u ∈ closure (num J w d ε '' U) := by
  obtain ⟨t, h1, h2, h3⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (num J w d ε '' {u | code J w d ε u = κ})).exists_countable_dense_subset
  choose f hf hf' using fun v : t => h1 v.2
  have := h2.to_subtype
  refine ⟨range f, countable_range f, ?_, fun u hu => ?_⟩
  · rintro _ ⟨v, rfl⟩; exact hf v
  · refine closure_mono ?_ (h3 ⟨u, hu, rfl⟩)
    intro v hv
    exact ⟨f ⟨v, hv⟩, ⟨_, rfl⟩, hf' ⟨v, hv⟩⟩

def sampleSeeds (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (κ : small d ε → Option (Rec J (top ε))) : Set Seeds :=
  (exists_dense J w d ε κ).choose

/-- The part of the event which the limit sees, for a given code. -/
def Shape (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (κ : small d ε → Option (Rec J (top ε))) : Set Z :=
  ⋃ u ∈ sampleSeeds J w d ε κ, {z | FanNear Φ w d ε (D, u) z}

variable {J} in
theorem near_iff (hJ : joinedDisk D.2 = some J) {w : Option (ℕ × ℕ)} {d : ℕ} {ε : ℝ} {u : Seeds} {z : Z} :
    FanNear Φ w d ε (D, u) z ↔ z ∈ Shape J Φ w d ε (code J w d ε u) ∧ Box J Φ w d ε u z := by
  obtain ⟨-, h2, h3⟩ := (exists_dense J w d ε (code J w d ε u)).choose_spec
  constructor
  · intro h
    have hb := near_box Φ hJ h
    have ho : IsOpen {v : Index d ε → ℝ | ∀ i, |v i - limOf Φ z i.1 i.2| < ε} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    obtain ⟨_, hv, u', hu', rfl⟩ := mem_closure_iff.1 (h3 u rfl) _ ho hb
    exact ⟨mem_iUnion₂.2 ⟨u', hu', near_congr Φ hJ (h2 u' hu').symm hv h⟩, hb⟩
  · rintro ⟨h, hb⟩
    obtain ⟨u', hu', h⟩ := mem_iUnion₂.1 h
    exact near_congr Φ hJ (h2 u' hu') hb h

#print axioms near_iff
end CriticalFK.P912
