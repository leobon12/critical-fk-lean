import CriticalFK.P1172Read

/-! P1172: `NearWith` for `DartFine` is an event under every coupling (the scheme of `P912`, with the traces in the code). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1172
open S48 I01 P660 P912
open scoped CriticalFK.P912

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2)

/-- What `CallersNear` and `DartFine` read at one caller. -/
abbrev Rec' (N : ℕ) := Rec J N × Option ℕ × List (Ev J.sample)

def record' (N : ℕ) (u : Seeds) (c : JCl J) : Rec' J N := (record J N u c, c.target (seeded J u), callerTrace (seeded J u) c)

def code' (d : ℕ) (ε : ℝ) (u : Seeds) (a : small d ε) : Option (Rec' J (top ε)) := (fanFrom J u none a).map (record' J (top ε) u)

theorem code_of {d : ℕ} {ε : ℝ} {u u' : Seeds} (h : code' J d ε u = code' J d ε u') : code J none d ε u = code J none d ε u' := by
  funext a
  have := congrArg (Option.map Prod.fst) (congrFun h a)
  simp only [code', Option.map_map] at this
  exact this

theorem measurableSet_record' (N : ℕ) (c : JCl J) (r : Rec' J N) : MeasurableSet {u : Seeds | record' J N u c = r} := by
  obtain ⟨r, t, l⟩ := r
  have h0 : {u : Seeds | record' J N u c = (r, t, l)} = {u | record J N u c = r} ∩ ({u | c.target (seeded J u) = t} ∩ {u | callerTrace (seeded J u) c = l}) := by
    ext u; simp [record']
  rw [h0]
  exact (measurableSet_record J N c r).inter ((target_measurable J.sample c (@MeasurableSet.of_discrete _ IGBlueprint.optionSigma inferInstance {t})).inter
    (callerTrace_measurable J.sample c (MeasurableSet.of_discrete (s := {l}))))

theorem measurableSet_code' (d : ℕ) (ε : ℝ) (κ : small d ε → Option (Rec' J (top ε))) : MeasurableSet {u | code' J d ε u = κ} := by
  have h0 : {u | code' J d ε u = κ} = ⋂ a : small d ε, ⋃ o : Option (JCl J), {u | fanFrom J u none a = o} ∩
      {u | o.map (record' J (top ε) u) = κ a} := by
    ext u; simp [code', funext_iff]
  rw [h0]
  refine .iInter fun a => .iUnion fun o => (fanFrom_measurable J none a (MeasurableSet.of_discrete (s := {o}))).inter ?_
  cases o with
  | none => simp
  | some c =>
    cases h : κ a with
    | none => simp
    | some r => simpa using measurableSet_record' J (top ε) c r

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z)

theorem fineAt_congr {s : Z → List ℕ → ℕ → ℝ} {d : ℕ} {ε : ℝ} {u u' : Seeds} {F : Frame D} {z : Z}
    (hcode : code' F.cap d ε u = code' F.cap d ε u') (h : FineAt DartFine Φ s d ε (D, u) F z) : FineAt DartFine Φ s d ε (D, u') F z := by
  intro a h1 h2 n hn
  obtain ⟨c, hc, H⟩ := h a h1 h2 n hn
  have hc' : fanFrom F.cap u none a = some c := hc
  have hk := congrFun hcode ⟨a, h1.le, h2⟩
  unfold code' at hk
  dsimp only at hk
  rw [hc', Option.map_some, eq_comm, Option.map_eq_some_iff] at hk
  obtain ⟨c', hc2, hr⟩ := hk
  simp only [record', Prod.mk.injEq] at hr
  obtain ⟨hr, e1, e2⟩ := hr
  obtain rfl : c' = c := congrArg Prod.fst hr
  exact ⟨c', hc2, dartFine_congr e1.symm e2.symm H⟩

variable {J} in
theorem nearWith_congr (hJ : joinedDisk D.2 = some J) {s : Z → List ℕ → ℕ → ℝ} {d : ℕ} {ε : ℝ} {u u' : Seeds} {z : Z}
    (hcode : code' J d ε u = code' J d ε u') (hbox : Box J Φ none d ε u' z) (h : NearWith Φ (FineAt DartFine Φ s) d ε (D, u) z) :
    NearWith Φ (FineAt DartFine Φ s) d ε (D, u') z := by
  obtain ⟨F, hF, h1, h2, h3⟩ := h
  obtain rfl : F.cap = J := Option.some.inj (hF.symm.trans hJ)
  exact ⟨F, hF, h1, callers_congr Φ (code_of F.cap hcode) hbox h2, fineAt_congr Φ hcode h3⟩

/-- Countably many seeds with a given code, whose numbers are dense among those of all such seeds. -/
theorem exists_dense' (d : ℕ) (ε : ℝ) (κ : small d ε → Option (Rec' J (top ε))) :
    ∃ U : Set Seeds, U.Countable ∧ (∀ u ∈ U, code' J d ε u = κ) ∧
      ∀ u, code' J d ε u = κ → num J none d ε u ∈ closure (num J none d ε '' U) := by
  obtain ⟨t, h1, h2, h3⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (num J none d ε '' {u | code' J d ε u = κ})).exists_countable_dense_subset
  choose f hf hf' using fun v : t => h1 v.2
  have := h2.to_subtype
  refine ⟨range f, countable_range f, ?_, fun u hu => ?_⟩
  · rintro _ ⟨v, rfl⟩; exact hf v
  · refine closure_mono ?_ (h3 ⟨u, hu, rfl⟩)
    intro v hv
    exact ⟨f ⟨v, hv⟩, ⟨_, rfl⟩, hf' ⟨v, hv⟩⟩

/-- The part of the event which the limit sees, for a given code. -/
def Shape' (s : Z → List ℕ → ℕ → ℝ) (d : ℕ) (ε : ℝ) (κ : small d ε → Option (Rec' J (top ε))) : Set Z :=
  ⋃ u ∈ (exists_dense' J d ε κ).choose, {z | NearWith Φ (FineAt DartFine Φ s) d ε (D, u) z}

variable {J} in
theorem nearWith_iff (hJ : joinedDisk D.2 = some J) {s : Z → List ℕ → ℕ → ℝ} {d : ℕ} {ε : ℝ} {u : Seeds} {z : Z} :
    NearWith Φ (FineAt DartFine Φ s) d ε (D, u) z ↔ z ∈ Shape' J Φ s d ε (code' J d ε u) ∧ Box J Φ none d ε u z := by
  obtain ⟨-, h2, h3⟩ := (exists_dense' J d ε (code' J d ε u)).choose_spec
  constructor
  · intro h
    have hb : Box J Φ none d ε u z := by
      obtain ⟨F, hF, -, hn, -⟩ := h
      obtain rfl : F.cap = J := Option.some.inj (hF.symm.trans hJ)
      exact box_of_near Φ hn
    have ho : IsOpen {v : Index d ε → ℝ | ∀ i, |v i - limOf Φ z i.1 i.2| < ε} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    obtain ⟨_, hv, u', hu', rfl⟩ := mem_closure_iff.1 (h3 u rfl) _ ho hb
    exact ⟨mem_iUnion₂.2 ⟨u', hu', nearWith_congr Φ hJ (h2 u' hu').symm hv h⟩, hb⟩
  · rintro ⟨h, hb⟩
    obtain ⟨u', hu', h⟩ := mem_iUnion₂.1 h
    exact nearWith_congr Φ hJ (h2 u' hu') hb h

variable {Φ} {s : Z → List ℕ → ℕ → ℝ}

theorem event_disk' (h : IsFan Φ) (hs : ∀ a n, AEMeasurable (fun z => s z a n) Φ.law) {W : Type} [MeasurableSpace W] {Q : Measure W}
    {f : W → FanInput} {g : W → Z} (hf : Measurable f) (hg : Measurable g) (hQ : Q.map g = Φ.law) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (D : S08.Filling) :
    NullMeasurableSet {v | NearWith Φ (FineAt DartFine Φ s) d ε (D, (f v).2) (g v)} Q := by
  have hq : Measure.QuasiMeasurePreserving g Q Φ.law := ⟨hg, by rw [hQ]⟩
  cases hJ : joinedDisk D.2 with
  | none =>
    have : {v | NearWith Φ (FineAt DartFine Φ s) d ε (D, (f v).2) (g v)} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨F, hF, -⟩
      exact absurd (hF.symm.trans hJ) (by simp)
    rw [this]; exact .empty
  | some J =>
    have : {v | NearWith Φ (FineAt DartFine Φ s) d ε (D, (f v).2) (g v)} = ⋃ κ : small d ε → Option (Rec' J (top ε)),
        ((fun v => (f v).2) ⁻¹' {u | code' J d ε u = κ} ∩ g ⁻¹' Shape' J Φ s d ε κ) ∩
          ⋂ i : Index d ε, {v | |num J none d ε (f v).2 i - limOf Φ (g v) i.1 i.2| < ε} := by
      ext v
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_iInter]
      rw [nearWith_iff Φ hJ]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨_, ⟨rfl, h1⟩, h2⟩
      · rintro ⟨κ, ⟨rfl, h1⟩, h2⟩; exact ⟨h1, h2⟩
    rw [this]
    refine .iUnion fun κ => .inter (.inter (hf.snd (measurableSet_code' J d ε κ)).nullMeasurableSet
      (NullMeasurableSet.preimage (.biUnion (exists_dense' J d ε κ).choose_spec.1 fun u _ => nearWith_null h hs d hε (D, u)) hq)) (.iInter fun i => ?_)
    have h1 : AEMeasurable (fun v => limOf Φ (g v) i.1 i.2) Q := (limOf_aemeasurable h i.1 i.2).comp_quasiMeasurePreserving hq
    have h2 : AEMeasurable (fun v => |num J none d ε (f v).2 i - limOf Φ (g v) i.1 i.2|) Q :=
      (((num_measurable J none d ε i).comp hf.snd).aemeasurable.sub h1).abs
    exact nullMeasurableSet_lt h2 aemeasurable_const

/-- **Nearness with the estimates is an event under every coupling.** -/
theorem dart_events (h : IsFan Φ) (hs : ∀ a n, AEMeasurable (fun z => s z a n) Φ.law) {W : Type} [MeasurableSpace W] {Q : Measure W}
    {f : W → FanInput} {g : W → Z} (hf : Measurable f) (hg : Measurable g) (hQ : Q.map g = Φ.law) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    NullMeasurableSet {v | NearWith Φ (FineAt DartFine Φ s) d ε (f v) (g v)} Q := by
  have : {v | NearWith Φ (FineAt DartFine Φ s) d ε (f v) (g v)} = ⋃ D : S08.Filling, (fun v => (f v).1) ⁻¹' {D} ∩
      {v | NearWith Φ (FineAt DartFine Φ s) d ε (D, (f v).2) (g v)} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨D, rfl, h⟩; exact h
  rw [this]
  exact .iUnion fun D => (hf.fst (measurableSet_singleton D)).nullMeasurableSet.inter (event_disk' h hs hf hg hQ d hε D)

#print axioms dart_events
end CriticalFK.P1172
