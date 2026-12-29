import CriticalFK.P1927Link
import CriticalFK.P1927Step

/-! P1927: one step in two maps, with the names of its flags. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- Two flags with the same place in one step. -/
def StepRel (T C : EmbeddedDisk M) (T' C' : EmbeddedDisk M') (g : F14.Step) (t : Flag n) (t' : Flag n') : Prop :=
  (∃ m, ChildFlag C m t ∧ ChildFlag C' m t') ∨ ∃ side runs i b, g = .face side runs ∧
    P1488.RingFlag T C side runs i b t ∧ P1488.RingFlag T' C' side runs i b t'

theorem link_rel {T C E E₀ : EmbeddedDisk M} {T' C' E' E₀' : EmbeddedDisk M'} {side : F14.Side} {runs : List ℕ} (hT : DiskGeometry T) (hT' : DiskGeometry T')
    (hm : EmbeddedFaceModel T C E side runs) (hm' : EmbeddedFaceModel T' C' E' side runs) (hf : C.filling = C'.filling)
    {rt : Bool → TutteSide M} {lk : Fin (runWord side runs).length × Bool → TutteSide M}
    {rt' : Bool → TutteSide M'} {lk' : Fin (runWord side runs).length × Bool → TutteSide M'}
    (h : FaceAt T C E₀ runs.length (runWord side runs) rt lk) (h' : FaceAt T' C' E₀' runs.length (runWord side runs) rt' lk') {t : Flag n} {t' : Flag n'} :
    SR C C' rt rt' lk lk' (.inl t) (.inl t') ↔ StepRel T C T' C' (.face side runs) t t' := by
  constructor
  · intro h1
    rcases h1.inl_cases h.pcs with h1 | ⟨⟨i, b⟩, h1, h2⟩
    · exact .inl ((child_iff hf).1 h1)
    · exact .inr ⟨side, runs, i.val, b, rfl, (ringFlag_iff hT hm h).2 ⟨i.2, h1.symm⟩, (ringFlag_iff hT' hm' h').2 ⟨i.2, h2.symm⟩⟩
  · rintro (h1 | ⟨side, runs, i, b, e, h1, h2⟩)
    · exact .inl ((child_iff hf).2 h1)
    · cases e
      obtain ⟨hi, h1⟩ := (ringFlag_iff hT hm h).1 h1
      obtain ⟨_, h3⟩ := (ringFlag_iff hT' hm' h').1 h2
      exact .inr (.inr ⟨(⟨i,hi⟩,b), h1.symm, h3.symm⟩)

theorem bridge_rel {T C : EmbeddedDisk M} {T' C' : EmbeddedDisk M'} {s : F14.Side} {j : ℕ} (hf : C.filling = C'.filling)
    {rt : Bool → TutteSide M} {rt' : Bool → TutteSide M'} (h : Rt T rt) (h1 : ∀ b, rt b ∉ range C.dart) {t : Flag n} {t' : Flag n'} :
    SR C C' rt rt' (Empty.elim : Empty → TutteSide M) Empty.elim (.inl t) (.inl t') ↔ StepRel T C T' C' (.bridge s j) t t' := by
  constructor
  · intro h2
    rcases h2.inl_cases (bridge_pcs h h1) with h1 | ⟨y, -⟩
    · exact .inl ((child_iff hf).1 h1)
    · exact y.elim
  · rintro (h1 | ⟨side, runs, i, b, e, -⟩)
    · exact .inl ((child_iff hf).2 h1)
    · cases e

/-- **One step in two maps**, with the names. -/
theorem step_named {T C E : EmbeddedDisk M} {T' C' E' : EmbeddedDisk M'} {g : F14.Step} {l r l₁ r₁ : ℕ}
    (hT : DiskGeometry T) (hT' : DiskGeometry T') (h : EmbeddedStep T g C E) (h' : EmbeddedStep T' g C' E')
    (hf : C.filling = C'.filling) (hb : T.blue = T'.blue) (u : l + r < T.filling.1) (u' : l + r < T'.filling.1)
    (e1 : (l₁ : ℤ) = l + if g.side = .left then g.increment else 0) (e2 : (r₁ : ℤ) = r + if g.side = .right then g.increment else 0) :
    ∃ R, Par T E T' E' l r l₁ r₁ R ∧ ∀ t t', R (.inl t) (.inl t') ↔ StepRel T C T' C' g t t' := by
  have gC := (step_facts hT h).1.gC
  have gC' := (step_facts hT' h').1.gC
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨rfl, h⟩ := h
    obtain ⟨-, h'⟩ := h'
    simp only [F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false, add_zero] at e1 e2
    obtain ⟨rt, h1⟩ := bridge_at hT h
    obtain ⟨rt', h1'⟩ := bridge_at hT' h'
    obtain ⟨-, -, -, -, b1, b2, -⟩ := h
    obtain ⟨-, -, -, -, b1', b2', -⟩ := h'
    exact ⟨_, left_par gC gC' hf (b1.trans (hb.trans b1'.symm)) h1 h1' u u' (by omega) (by omega), fun t t' => bridge_rel hf h1.root h1.rtD⟩
  · obtain ⟨rfl, D, hr, h⟩ := h
    obtain ⟨-, D', hr', h'⟩ := h'
    simp only [F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false, add_zero] at e1 e2
    obtain ⟨rt, h1⟩ := bridge_at hT h
    obtain ⟨rt', h1'⟩ := bridge_at hT' h'
    obtain ⟨-, -, -, -, b1, b2, -⟩ := h
    obtain ⟨-, -, -, -, b1', b2', -⟩ := h'
    exact ⟨_, right_par gC gC' hf (b2.trans (hb.trans b2'.symm)) h1 h1' hr hr' u u' (by omega) (by omega), fun t t' => bridge_rel hf h1.root h1.rtE⟩
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨D', hr', h'⟩ := h'
    have gE := (face_cut hT h).1.gE
    have gE' := (face_cut hT' h').1.gE
    obtain ⟨rt, lk, h1⟩ := face_at hT h
    obtain ⟨rt', lk', h1'⟩ := face_at hT' h'
    have hk := h.1
    have m := h
    have m' := h'
    obtain ⟨-, -, -, -, -, -, -, b1, b2, -⟩ := h
    obtain ⟨-, -, -, -, -, -, -, b1', b2', -⟩ := h'
    have hb' : C.blue = C'.blue := by rw [b1, b1', hb]
    cases s
    · simp only [F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false, add_zero] at e1 e2
      exact ⟨_, left_ring_par gC gC' gE gE' hf hb' hb b2 b2' h1 h1' hr hr' u u' (by omega) (by omega), fun t t' => link_rel hT hT' m m' hf h1 h1'⟩
    · simp only [F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false, add_zero] at e1 e2
      exact ⟨_, right_ring_par gC gC' gE gE' hf hb' hb b2 b2' h1 h1' hr hr' u u' (by omega) (by omega), fun t t' => link_rel hT hT' m m' hf h1 h1'⟩

end CriticalFK.P1927
