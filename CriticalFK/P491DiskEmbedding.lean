import CriticalFK.P491CapLoops

/-! Transport of interior faces and interfaces under disk incidence embeddings. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open Equiv S03 P84 S48

def InnerDart {k : ℕ} (D : Disk k) (a : DiskDart D) : Prop :=
  ∃ b, diskCrossed D b ∧ (dP D).SameCycle b a

lemma inner_of_crossed {k : ℕ} {D : Disk k} {a : DiskDart D} (ha : diskCrossed D a) :
    InnerDart D a := ⟨a, ha, .rfl⟩

lemma inner_next {k : ℕ} {D : Disk k} {a : DiskDart D} (ha : InnerDart D a) :
    InnerDart D (diskNext D a) := by
  obtain ⟨b, hb, hba⟩ := ha
  exact ⟨b, hb, by simpa only [dP_apply] using hba.apply_right⟩

lemma inner_cycle {k : ℕ} {D : Disk k} {a b : DiskDart D} (ha : InnerDart D a)
    (h : (dP D).SameCycle a b) : InnerDart D b := by
  obtain ⟨c, hc, hca⟩ := ha
  exact ⟨c, hc, hca.trans h⟩

lemma inner_not_boundary {k : ℕ} {D : Disk k} {a : DiskDart D} (ha : InnerDart D a)
    (i : ℕ) : boundaryDart D i ≠ some a := by
  rcases disk_cases D with ⟨_, he⟩ | ⟨r, c, hD, hb⟩
  · exact isEmptyElim a
  · intro he
    rw [hb] at he
    obtain rfl := Option.some.inj he
    obtain ⟨b, hbc, hba⟩ := ha
    have hr : (dP D).SameCycle r ((dP D)^[i] r) :=
      ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
    exact hD.bdx b (hr.trans hba.symm) hbc

lemma crossed_flip {k : ℕ} (D : Disk k) (a : DiskDart D) :
    diskCrossed D (diskFlip D a) ↔ diskCrossed D a := by
  cases D with
  | inl _ => exact Fin.elim0 a
  | inr T => rfl

lemma flip_twice {k : ℕ} (D : Disk k) (a : DiskDart D) :
    diskFlip D (diskFlip D a) = a := by
  cases D with
  | inl _ => exact Fin.elim0 a
  | inr T => rcases a with ⟨a, b⟩; cases b <;> rfl

structure DiskEmbedding (D E : S08.Filling) (f : DiskDart D.2 → DiskDart E.2) : Prop where
  inj : Function.Injective f
  flip : ∀ a, f (diskFlip D.2 a) = diskFlip E.2 (f a)
  cross : ∀ a, diskCrossed D.2 a ↔ diskCrossed E.2 (f a)
  next : ∀ a, InnerDart D.2 a → f (diskNext D.2 a) = diskNext E.2 (f a)

namespace DiskEmbedding
variable {D E B : S08.Filling} {f : DiskDart D.2 → DiskDart E.2}
  (h : DiskEmbedding D E f)
include h

lemma cycle {a b : DiskDart D.2} (ha : InnerDart D.2 a) (hab : (dP D.2).SameCycle a b) :
    (dP E.2).SameCycle (f a) (f b) := by
  refine (same_forward (p := dP D.2)
    (fun b => InnerDart D.2 b ∧ (dP E.2).SameCycle (f a) (f b)) ?_ hab ⟨ha, .rfl⟩).2
  intro b hb
  refine ⟨by simpa only [dP_apply] using inner_next hb.1, ?_⟩
  simpa only [dP_apply, h.next b hb.1] using hb.2.apply_right

lemma inner {a : DiskDart D.2} (ha : InnerDart D.2 a) : InnerDart E.2 (f a) := by
  obtain ⟨b, hb, hba⟩ := ha
  exact ⟨f b, (h.cross b).mp hb, h.cycle (inner_of_crossed hb) hba⟩

lemma cycle_lift {a : DiskDart D.2} {b : DiskDart E.2} (ha : InnerDart D.2 a)
    (hab : (dP E.2).SameCycle (f a) b) :
    ∃ c, b = f c ∧ (dP D.2).SameCycle a c := by
  refine same_forward (p := dP E.2)
    (fun b => ∃ c, b = f c ∧ (dP D.2).SameCycle a c) ?_ hab ⟨a, rfl, .rfl⟩
  rintro _ ⟨c, rfl, hc⟩
  refine ⟨dP D.2 c, ?_, hc.apply_right⟩
  simpa only [dP_apply] using (h.next c (inner_cycle ha hc)).symm

lemma rel_lift {a : DiskDart D.2} (ha : diskCrossed D.2 a)
    (b : {b : DiskDart E.2 // diskCrossed E.2 b})
    (hab : LoopRel (dA E.2) (dP E.2) (diskCrossed E.2) ⟨f a, (h.cross a).mp ha⟩ b) :
    ∃ c : {c : DiskDart D.2 // diskCrossed D.2 c},
      b.val = f c.val ∧ LoopRel (dA D.2) (dP D.2) (diskCrossed D.2) ⟨a, ha⟩ c := by
  rcases hab with hab | hab
  · obtain ⟨c, hc, hcycle⟩ := h.cycle_lift (inner_of_crossed ha) hab
    refine ⟨⟨c, (h.cross c).mpr ?_⟩, hc, Or.inl hcycle⟩
    exact hc ▸ b.property
  · refine ⟨⟨diskFlip D.2 a, (crossed_flip D.2 a).mpr ha⟩, ?_, Or.inr (dA_apply D.2 a)⟩
    exact hab.symm.trans ((dA_apply E.2 (f a)).trans (h.flip a).symm)

lemma comp {g : DiskDart E.2 → DiskDart B.2} (hg : DiskEmbedding E B g) :
    DiskEmbedding D B (g ∘ f) :=
  ⟨hg.inj.comp h.inj, fun a => by simp only [Function.comp_apply, h.flip, hg.flip],
    fun a => (h.cross a).trans (hg.cross (f a)),
    fun a ha => by simp only [Function.comp_apply, h.next a ha, hg.next (f a) (h.inner ha)]⟩

def loopMap : DiskLoops D.2 → DiskLoops E.2 :=
  Quot.map (fun a => ⟨f a.val, (h.cross a.val).mp a.property⟩) (by
    intro a b hab
    rcases hab with hab | hab
    · exact Or.inl (h.cycle (inner_of_crossed a.property) hab)
    · exact Or.inr (by simpa only [dA_apply, h.flip] using congrArg f hab))

lemma loopMap_mk (a : DiskDart D.2) (ha : diskCrossed D.2 a) :
    h.loopMap (Quot.mk _ ⟨a, ha⟩) = Quot.mk _ ⟨f a, (h.cross a).mp ha⟩ := rfl

lemma eqv_lift
    {a b : {b : DiskDart E.2 // diskCrossed E.2 b}}
    (hab : Relation.EqvGen (LoopRel (dA E.2) (dP E.2) (diskCrossed E.2)) a b) :
    (∀ c : {c : DiskDart D.2 // diskCrossed D.2 c}, a.val = f c.val →
      ∃ d : {d : DiskDart D.2 // diskCrossed D.2 d},
        b.val = f d.val ∧ Quot.mk _ c = (Quot.mk _ d : DiskLoops D.2)) ∧
    (∀ c : {c : DiskDart D.2 // diskCrossed D.2 c}, b.val = f c.val →
      ∃ d : {d : DiskDart D.2 // diskCrossed D.2 d},
        a.val = f d.val ∧ Quot.mk _ c = (Quot.mk _ d : DiskLoops D.2)) := by
  induction hab with
  | rel a b hab =>
    have symm : LoopRel (dA E.2) (dP E.2) (diskCrossed E.2) b a := by
      rcases hab with hc | hf
      · exact Or.inl hc.symm
      · exact Or.inr (by
          simp only [dA_apply] at hf ⊢
          rw [← hf, flip_twice])
    constructor
    · intro c hc
      have he : a = ⟨f c.val, (h.cross c.val).mp c.property⟩ := Subtype.ext hc
      obtain ⟨d, hd, hcd⟩ := h.rel_lift c.property b (he ▸ hab)
      exact ⟨d, hd, Quot.sound hcd⟩
    · intro c hc
      have he : b = ⟨f c.val, (h.cross c.val).mp c.property⟩ := Subtype.ext hc
      obtain ⟨d, hd, hcd⟩ := h.rel_lift c.property a (he ▸ symm)
      exact ⟨d, hd, Quot.sound hcd⟩
  | refl a => exact ⟨fun c hc => ⟨c, hc, rfl⟩, fun c hc => ⟨c, hc, rfl⟩⟩
  | symm a b hab ih => exact ⟨ih.2, ih.1⟩
  | trans a b c hab hbc ih₁ ih₂ =>
    constructor
    · intro d hd
      obtain ⟨e, he, hde⟩ := ih₁.1 d hd
      obtain ⟨g, hg, heg⟩ := ih₂.1 e he
      exact ⟨g, hg, hde.trans heg⟩
    · intro d hd
      obtain ⟨e, he, hde⟩ := ih₂.2 d hd
      obtain ⟨g, hg, heg⟩ := ih₁.2 e he
      exact ⟨g, hg, hde.trans heg⟩

lemma loopMap_fiber (i : DiskLoops D.2)
    (b : {b : DiskDart E.2 // diskCrossed E.2 b})
    (hb : h.loopMap i = Quot.mk _ b) :
    ∃ c : {c : DiskDart D.2 // diskCrossed D.2 c},
      b.val = f c.val ∧ Quot.mk _ c = i := by
  induction i using Quot.inductionOn with | h a =>
    obtain ⟨c, hc, he⟩ := (h.eqv_lift (Quot.eqvGen_exact hb)).1 a rfl
    exact ⟨c, hc, he.symm⟩

lemma loopMap_injective : Function.Injective h.loopMap := by
  intro a b
  induction a using Quot.inductionOn with | h a =>
    induction b using Quot.inductionOn with | h b =>
      intro hab
      obtain ⟨c, hc, he⟩ := (h.eqv_lift (Quot.eqvGen_exact hab)).1 a rfl
      have hbc : b = c := Subtype.ext (h.inj hc)
      exact hbc ▸ he

def loopEmbedding : DiskLoops D.2 ↪ DiskLoops E.2 :=
  ⟨h.loopMap, h.loopMap_injective⟩

end DiskEmbedding
end CriticalFK.P491
