import CriticalFK.P227SlotAe
import CriticalFK.P227SameInside
import CriticalFK.P227MatchAe

/-! P227: two slots whose callers have the same picture agree inside the comparison window: the data of their paths,
their regions and their crosscuts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- A present slot with all its almost sure facts. -/
structure Slot (d : DepthReader) (w : ComparisonSample) (s n : ℕ) : Prop where
  pres : Present d w.1 s n
  all : SlotAll d w s n
  pull : (w.1.quantum s n).Pulls 0 (slotCaller d w.1 s n).node.field (unitScalar d w.1 s n)

theorem slot_ae (I : Inp) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) : ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → Slot d w s n := by
  have h1 : ∀ᵐ b ∂P, ∀ s n, Present d b s n → (b.quantum s n).Pulls 0 (slotCaller d b s n).node.field (unitScalar d b s n) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n => (ae_imp_of_ae_restrict (P231.ae_reading (hP.2.2.2.2 s n))).mono fun b hb hp => (hb hp).1
  filter_upwards [slots_ae I.li I.cr I.id I.pt I.a I.b I.h I.f hP hQ, ae_base hQ h1] with w h2 h3 s n hp
  exact ⟨hp, h2 s n hp, h3 s n hp⟩

variable {K₂ : Set ℂ} {U V : Window} {δ : ℝ} {m : ℕ} {A : Balls K₂ U δ m} {O : Fin m → Window} {d : DepthReader} {w : ComparisonSample} {s n s' n' : ℕ}

theorem valid_fits (h : ValidQuantumChart d w.1 s n) : P223.Fits (w.1.quantum s n) (slotCaller d w.1 s n).node.domain := ⟨h.1, h.2.1⟩

/-- Two slots with the same picture. -/
structure SamePic (A : Balls K₂ U δ m) (O : Fin m → Window) (d : DepthReader) (w : ComparisonSample) (s n s' n' : ℕ) : Prop where
  l : Slot d w s n
  r : Slot d w s' n'
  big : A.Big (slotCaller d w.1 s n)
  big' : A.Big (slotCaller d w.1 s' n')
  pic : A.pic O (slotCaller d w.1 s n) = A.pic O (slotCaller d w.1 s' n')

theorem SamePic.symm (H : SamePic A O d w s n s' n') : SamePic A O d w s' n' s n := ⟨H.r, H.l, H.big', H.big, H.pic.symm⟩

theorem SamePic.dom (H : SamePic A O d w s n s' n') (hB : Base d w.1 U A O) (hV : points V ⊆ K₂) :
    points (slotCaller d w.1 s n).node.domain ∩ points V = points (slotCaller d w.1 s' n').node.domain ∩ points V ∧
    (hl (slotCaller d w.1 s n)).trace ∩ (points (slotCaller d w.1 s n).node.domain ∩ points V) =
      (hl (slotCaller d w.1 s' n')).trace ∩ (points (slotCaller d w.1 s' n').node.domain ∩ points V) := by
  obtain ⟨h1, h2⟩ := pic_dom hB H.l.pres.1 H.r.pres.1 H.big H.big' H.pic
  have cut : ∀ {S S' : Set ℂ}, S ∩ K₂ = S' ∩ K₂ → S ∩ points V = S' ∩ points V := fun h => by
    rw [← inter_eq_right.2 hV, ← inter_assoc, h, inter_assoc]
  refine ⟨cut h1, ?_⟩
  have e : ∀ X Y Z : Set ℂ, X ∩ (Y ∩ Z) = (X ∩ Z) ∩ (Y ∩ Z) := fun X Y Z => by
    ext z; exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e, e (hl (slotCaller d w.1 s' n')).trace, cut h1, cut h2]

theorem SamePic.inside (H : SamePic A O d w s n s' n') (hB : Base d w.1 U A O) (hV : points V ⊆ K₂) (hVU : V ≤ U)
    (hne : ((hl (slotCaller d w.1 s n)).trace ∩ K₂).Nonempty) (x x' : ℂ × ℂ) :
    SameInside V (slotData d s n (w.1, x)) (slotData d s' n' (w.1, x')) (unitScalar d w.1 s n) (unitScalar d w.1 s' n') := by
  have hD := (H.dom hB hV).1
  have hm : (slotCaller d w.1 s n).node.mean = (slotCaller d w.1 s' n').node.mean := congrArg (fun x : Pic m => x.2.1) H.pic
  refine same_inside (G := (slotCaller d w.1 s n).node.domain ⊓ V) (valid_fits H.l.all.ok.valid) (valid_fits H.r.all.ok.valid) hD H.l.pull H.r.pull rfl ?_
  have g2 : (slotCaller d w.1 s n).node.domain ⊓ V ≤ (slotCaller d w.1 s' n').node.domain := fun z hz => (hD.subset hz).1
  have h := pic_field hB H.l.pres.1 H.r.pres.1 H.big H.big' H.pic hne (G := (slotCaller d w.1 s n).node.domain ⊓ V) (inf_le_right.trans hVU) inf_le_left g2
  show restrictField _ _ = shift _ (((slotCaller d w.1 s n).node.mean - (slotCaller d w.1 s' n').node.mean) * S10.heightGap)
  rw [h, hm, sub_self, zero_mul]
  ext φ; rw [Lib.N21_2.shift_apply_window]; simp

variable {M : Set Sph}

theorem SamePic.two (H : SamePic A O d w s n s' n') (hB : Base d w.1 U A O) (hV : points V ⊆ K₂) (L : List DirectedPortion)
    (hx : (slotFan M d w s n).x = (slotFan M d w s' n').x ∨ ((slotFan M d w s n).x ∉ onSphere V ∧ (slotFan M d w s' n').x ∉ onSphere V)) :
    Two (slotFan M d w s n) (slotFan M d w s' n') L (onSphere V) := by
  obtain ⟨h1, h2⟩ := H.dom hB hV
  refine ⟨P223.open_on V, ?_, ?_, hx⟩
  · rw [slot_region, slot_region, H.l.all.region V, H.r.all.region V, h1]
  · exact (H.l.all.lay V).trans ((congrArg _ h2).trans (H.r.all.lay V).symm)

end CriticalFK.P227
#print axioms CriticalFK.P227.slot_ae
#print axioms CriticalFK.P227.SamePic.inside
#print axioms CriticalFK.P227.SamePic.two
