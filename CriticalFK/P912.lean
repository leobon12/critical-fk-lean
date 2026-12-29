import CriticalFK.P912Rim
import CriticalFK.P912Code
import CriticalFK.P658Plan

/-! P912: **nearness to a limit fan is an event under every coupling** (`P658.Gap6`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P912
open S48 I01

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem limOf_aemeasurable (h : IsFan Φ) (a : List ℕ) (j : ℕ) : AEMeasurable (fun z => limOf Φ z a j) Φ.law := by
  cases j with
  | zero => exact ((measurable_pi_apply 0).comp ((measurable_pi_apply a).comp h.2.2.2.2.2.1)).aemeasurable
  | succ j => exact entry_aemeasurable h a (j + 1)

theorem shape_null (hm : S48.FanMeasurable) (h : IsFan Φ) {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Option (ℕ × ℕ)) (d : ℕ) {ε : ℝ}
    (hε : 0 < ε) (κ : small d ε → Option (Rec J (top ε))) : NullMeasurableSet (Shape J Φ w d ε κ) Φ.law :=
  .biUnion (exists_dense J w d ε κ).choose_spec.1 fun u _ => (hm Ω Z T Φ h w d ε hε (D, u)).1

/-- One disk. -/
theorem event_disk (hm : S48.FanMeasurable) (h : IsFan Φ) {W : Type} [MeasurableSpace W] {Q : Measure W} {f : W → FanInput} {g : W → Z}
    (hf : Measurable f) (hg : Measurable g) (hQ : Q.map g = Φ.law) (w : Option (ℕ × ℕ)) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (D : S08.Filling) :
    NullMeasurableSet {v | FanNear Φ w d ε (D, (f v).2) (g v)} Q := by
  have hq : Measure.QuasiMeasurePreserving g Q Φ.law := ⟨hg, by rw [hQ]⟩
  cases hJ : joinedDisk D.2 with
  | none =>
    have : {v | FanNear Φ w d ε (D, (f v).2) (g v)} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨F, hF, -⟩
      exact absurd (hF.symm.trans hJ) (by simp)
    rw [this]; exact .empty
  | some J =>
    have : {v | FanNear Φ w d ε (D, (f v).2) (g v)} = ⋃ κ : small d ε → Option (Rec J (top ε)),
        ((fun v => (f v).2) ⁻¹' {u | code J w d ε u = κ} ∩ g ⁻¹' Shape J Φ w d ε κ) ∩
          ⋂ i : Index d ε, {v | |num J w d ε (f v).2 i - limOf Φ (g v) i.1 i.2| < ε} := by
      ext v
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_iInter]
      rw [near_iff Φ hJ]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨_, ⟨rfl, h1⟩, h2⟩
      · rintro ⟨κ, ⟨rfl, h1⟩, h2⟩; exact ⟨h1, h2⟩
    rw [this]
    refine .iUnion fun κ => .inter (.inter (hf.snd (measurableSet_code J w d ε κ)).nullMeasurableSet
      ((shape_null hm h J w d hε κ).preimage hq)) (.iInter fun i => ?_)
    have h1 : AEMeasurable (fun v => limOf Φ (g v) i.1 i.2) Q :=
      (limOf_aemeasurable h i.1 i.2).comp_quasiMeasurePreserving hq
    have h2 : AEMeasurable (fun v => |num J w d ε (f v).2 i - limOf Φ (g v) i.1 i.2|) Q :=
      (((num_measurable J w d ε i).comp hf.snd).aemeasurable.sub h1).abs
    exact nullMeasurableSet_lt h2 aemeasurable_const

/-- **`P658.Gap6`**, without hypotheses. -/
theorem Gap6_of : CriticalFK.P658.Gap6 := by
  intro hm Ω Z _ _ _ _ T Φ h W _ Q f g hf hg hQ w d ε hε
  have : {v | FanNear Φ w d ε (f v) (g v)} = ⋃ D : S08.Filling, (fun v => (f v).1) ⁻¹' {D} ∩ {v | FanNear Φ w d ε (D, (f v).2) (g v)} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨D, rfl, h⟩; exact h
  rw [this]
  exact .iUnion fun D => (hf.fst (measurableSet_singleton D)).nullMeasurableSet.inter (event_disk hm h hf hg hQ w d hε D)

#print axioms Gap6_of
end CriticalFK.P912
