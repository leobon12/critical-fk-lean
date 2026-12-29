import CriticalFK.P2010Caller
import CriticalFK.P1172Events

/-! P2010: `P1172.dart_events` for any property of the frame which reads of the seeds only the code, and is an event at fixed seeds. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2010
open S48 I01 P660 P912 P1172
open scoped CriticalFK.P912

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2)
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z)

/-- The property reads of the seeds only the code. -/
def ByCode (Y : Extra Z) : Prop := ∀ {D : S08.Filling} {d : ℕ} {ε : ℝ} {u u' : Seeds} {F : Frame D} {z : Z},
  code' F.cap d ε u = code' F.cap d ε u' → Y d ε (D, u) F z → Y d ε (D, u') F z

variable {Y : Extra Z}

variable {J} in
theorem nearWith_congr (hY : ByCode Y) (hJ : joinedDisk D.2 = some J) {d : ℕ} {ε : ℝ} {u u' : Seeds} {z : Z}
    (hcode : code' J d ε u = code' J d ε u') (hbox : Box J Φ none d ε u' z) (h : NearWith Φ Y d ε (D, u) z) :
    NearWith Φ Y d ε (D, u') z := by
  obtain ⟨F, hF, h1, h2, h3⟩ := h
  obtain rfl : F.cap = J := Option.some.inj (hF.symm.trans hJ)
  exact ⟨F, hF, h1, callers_congr Φ (code_of F.cap hcode) hbox h2, hY hcode h3⟩

/-- The part of the event which the limit sees, for a given code. -/
def Shape (Y : Extra Z) (d : ℕ) (ε : ℝ) (κ : small d ε → Option (Rec' J (top ε))) : Set Z :=
  ⋃ u ∈ (exists_dense' J d ε κ).choose, {z | NearWith Φ Y d ε (D, u) z}

variable {J} in
theorem nearWith_iff (hY : ByCode Y) (hJ : joinedDisk D.2 = some J) {d : ℕ} {ε : ℝ} {u : Seeds} {z : Z} :
    NearWith Φ Y d ε (D, u) z ↔ z ∈ Shape J Φ Y d ε (code' J d ε u) ∧ Box J Φ none d ε u z := by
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
    exact ⟨mem_iUnion₂.2 ⟨u', hu', nearWith_congr Φ hY hJ (h2 u' hu').symm hv h⟩, hb⟩
  · rintro ⟨h, hb⟩
    obtain ⟨u', hu', h⟩ := mem_iUnion₂.1 h
    exact nearWith_congr Φ hY hJ (h2 u' hu') hb h

variable {Φ}

theorem event_disk (h : IsFan Φ) (hY : ByCode Y) (hs : ∀ d ε, 0 < ε → ∀ x : FanInput, NullMeasurableSet {z | NearWith Φ Y d ε x z} Φ.law) {W : Type} [MeasurableSpace W] {Q : Measure W}
    {f : W → FanInput} {g : W → Z} (hf : Measurable f) (hg : Measurable g) (hQ : Q.map g = Φ.law) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (D : S08.Filling) :
    NullMeasurableSet {v | NearWith Φ Y d ε (D, (f v).2) (g v)} Q := by
  have hq : Measure.QuasiMeasurePreserving g Q Φ.law := ⟨hg, by rw [hQ]⟩
  cases hJ : joinedDisk D.2 with
  | none =>
    have : {v | NearWith Φ Y d ε (D, (f v).2) (g v)} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨F, hF, -⟩
      exact absurd (hF.symm.trans hJ) (by simp)
    rw [this]; exact .empty
  | some J =>
    have : {v | NearWith Φ Y d ε (D, (f v).2) (g v)} = ⋃ κ : small d ε → Option (Rec' J (top ε)),
        ((fun v => (f v).2) ⁻¹' {u | code' J d ε u = κ} ∩ g ⁻¹' Shape J Φ Y d ε κ) ∩
          ⋂ i : Index d ε, {v | |num J none d ε (f v).2 i - limOf Φ (g v) i.1 i.2| < ε} := by
      ext v
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_iInter]
      rw [nearWith_iff Φ hY hJ]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨_, ⟨rfl, h1⟩, h2⟩
      · rintro ⟨κ, ⟨rfl, h1⟩, h2⟩; exact ⟨h1, h2⟩
    rw [this]
    refine .iUnion fun κ => .inter (.inter (hf.snd (measurableSet_code' J d ε κ)).nullMeasurableSet
      (NullMeasurableSet.preimage (.biUnion (exists_dense' J d ε κ).choose_spec.1 fun u _ => hs d ε hε (D, u)) hq)) (.iInter fun i => ?_)
    have h1 : AEMeasurable (fun v => limOf Φ (g v) i.1 i.2) Q := (limOf_aemeasurable h i.1 i.2).comp_quasiMeasurePreserving hq
    have h2 : AEMeasurable (fun v => |num J none d ε (f v).2 i - limOf Φ (g v) i.1 i.2|) Q :=
      (((num_measurable J none d ε i).comp hf.snd).aemeasurable.sub h1).abs
    exact nullMeasurableSet_lt h2 aemeasurable_const

/-- **Nearness with the estimates is an event under every coupling.** -/
theorem events (h : IsFan Φ) (hY : ByCode Y) (hs : ∀ d ε, 0 < ε → ∀ x : FanInput, NullMeasurableSet {z | NearWith Φ Y d ε x z} Φ.law) {W : Type} [MeasurableSpace W] {Q : Measure W}
    {f : W → FanInput} {g : W → Z} (hf : Measurable f) (hg : Measurable g) (hQ : Q.map g = Φ.law) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    NullMeasurableSet {v | NearWith Φ Y d ε (f v) (g v)} Q := by
  have : {v | NearWith Φ Y d ε (f v) (g v)} = ⋃ D : S08.Filling, (fun v => (f v).1) ⁻¹' {D} ∩
      {v | NearWith Φ Y d ε (D, (f v).2) (g v)} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨D, rfl, h⟩; exact h
  rw [this]
  exact .iUnion fun D => (hf.fst (measurableSet_singleton D)).nullMeasurableSet.inter (event_disk h hY hs hf hg hQ d hε D)

end CriticalFK.P2010
