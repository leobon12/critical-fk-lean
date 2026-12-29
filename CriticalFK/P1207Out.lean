import CriticalFK.P1207Half

/-! The record of the OTHER wall: the base record on success, and the whole
lift on failure. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1207
open S10 P801 P1018 P1065

variable {σ : Measure WallSample} {t : Side} (H : Half σ t)

/-- Constant off the success event. -/
def Half.frozen (x : WallSample) : WallSample := if x ∈ H.B then x else (reduceField commonPeriod 0, fun _ => none)
def Half.rest (x : WallSample) : PlaneField := if x ∈ H.B then 0 else H.K x
def Half.flag (x : WallSample) : Prop := x ∈ H.B

@[instance_reducible] def Half.out : MeasurableSpace WallSample :=
  MeasurableSpace.comap H.flag ⊤ ⊔ (H.𝓑.comap H.frozen ⊔ MeasurableSpace.comap H.rest inferInstance)

theorem Half.leB : H.𝓑 ≤ Prod.instMeasurableSpace := H.le.trans H.leC

theorem Half.mB_out : MeasurableSet[H.out] H.B := by
  have h : MeasurableSet[MeasurableSpace.comap H.flag ⊤] H.B := ⟨{p | p}, trivial, rfl⟩
  exact (le_sup_left : MeasurableSpace.comap H.flag ⊤ ≤ H.out) _ h

theorem Half.mfrozen : Measurable[H.out, H.𝓑] H.frozen := fun _ hA =>
  ((le_sup_left.trans le_sup_right : H.𝓑.comap H.frozen ≤ H.out)) _ ⟨_, hA, rfl⟩

theorem Half.mrest : Measurable[H.out] H.rest := fun _ hA =>
  ((le_sup_right.trans le_sup_right :
    MeasurableSpace.comap H.rest inferInstance ≤ H.out)) _ ⟨_, hA, rfl⟩

theorem Half.out_generated (H : Half σ t) : @MeasurableSpace.CountablyGenerated _ H.out := by
  have h1 : @MeasurableSpace.CountablyGenerated _ (MeasurableSpace.comap H.flag ⊤) :=
    MeasurableSpace.CountablyGenerated.comap _
  have h2 : @MeasurableSpace.CountablyGenerated _ (H.𝓑.comap H.frozen) :=
    @MeasurableSpace.CountablyGenerated.comap _ _ H.𝓑 H.genB _
  have h3 : @MeasurableSpace.CountablyGenerated _
      (MeasurableSpace.comap H.rest (inferInstance : MeasurableSpace PlaneField)) :=
    MeasurableSpace.CountablyGenerated.comap _
  exact @MeasurableSpace.CountablyGenerated.sup _ _ _ h1
    (@MeasurableSpace.CountablyGenerated.sup _ _ _ h2 h3)

theorem Half.out_le : H.out ≤ Prod.instMeasurableSpace := by
  have hB : MeasurableSet H.B := H.leB _ H.mB
  refine sup_le ?_ (sup_le ?_ ?_)
  · exact Measurable.comap_le (measurable_to_prop (by simpa [Half.flag, preimage] using hB))
  · exact (MeasurableSpace.comap_mono H.leB).trans
      (Measurable.ite hB measurable_id measurable_const).comap_le
  · exact (Measurable.ite hB measurable_const H.mK).comap_le

/-- A recorded event inside the success event belongs to the base record. -/
theorem Half.out_success {E : Set WallSample} (hE : MeasurableSet[H.out] E) (hs : E ⊆ H.B) :
    MeasurableSet[H.𝓑] E := by
  let v : H.B → WallSample := Subtype.val
  have h1 : H.out.comap v ≤ H.𝓑.comap v := by
    unfold Half.out
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_sup]
    simp only [MeasurableSpace.comap_comp]
    have e1 : H.flag ∘ v = fun _ => True := funext fun x => eq_true x.2
    have e2 : H.frozen ∘ v = v := funext fun x => if_pos x.2
    have e3 : H.rest ∘ v = fun _ => 0 := funext fun x => if_pos x.2
    rw [e1, e2, e3, MeasurableSpace.comap_const, MeasurableSpace.comap_const]
    simp
  obtain ⟨E', hE', he⟩ := h1 _ ⟨E, hE, rfl⟩
  have h2 : E = E' ∩ H.B := by
    ext x
    refine ⟨fun hx => ⟨?_, hs hx⟩, fun hx => ?_⟩
    · exact (Set.ext_iff.1 he ⟨x, hs hx⟩).2 hx
    · exact (Set.ext_iff.1 he ⟨x, hx.2⟩).1 hx.1
  rw [h2]
  exact @MeasurableSet.inter _ H.𝓑 _ _ hE' H.mB

/-- A recorded variable, constant on failure. -/
def Half.cut {Y : Type} (u : WallSample → Y) (y : Y) (x : WallSample) : Y :=
  if x ∈ H.B then u x else y

theorem Half.mcut {Y : Type} [MeasurableSpace Y] {u : WallSample → Y} (hu : Measurable[H.𝓑] u)
    (y : Y) : Measurable[H.out] (H.cut u y) := by
  have e : H.cut u y = fun x => if x ∈ H.B then u (H.frozen x) else y := by
    funext x
    by_cases h : x ∈ H.B <;> simp [Half.cut, Half.frozen, h]
  rw [e]
  have h1 : Measurable[H.out] (fun x => u (H.frozen x)) := hu.comp H.mfrozen
  have h2 : Measurable[H.out] (fun _ : WallSample => y) := fun A _ =>
    @MeasurableSet.const _ H.out (y ∈ A)
  exact Measurable.ite H.mB_out h1 h2

end CriticalFK.P1207
