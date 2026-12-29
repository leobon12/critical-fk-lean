import CriticalFK.P587Apart
import CriticalFK.P587Product
import CriticalFK.P587Requests

/-! The reading of one auxiliary tag: it exists only through a run, it is a function of the
words of the earlier runs and of the continued word of this run, and its test implies the
corresponding event of the continued word. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P587
open I01 F14 S19 S21 P574

variable {d : ℕ} {x x' : HelperSample} {t : Fin d → ℤ} {r : ℝ} {a : Fin d} {g : AuxiliaryTag d}

def tagCoord (g : AuxiliaryTag d) : Fin 2 := if g.seed.val % 2 = 0 then 0 else 1
/-- The offspring disk in which the tag is read. -/
def child (x : HelperSample) (t : Fin d → ℤ) (r : ℝ) (a : Fin d) (g : AuxiliaryTag d) : ℕ :=
  reached x.trace t a (tagCoord g) (tagPast g) r

/-- The charge which is made of a run and of the place of the target. -/
def mkCharge (x : HelperSample) (t : Fin d → ℤ) (r : ℝ) (a : Fin d) (g : AuxiliaryTag d)
    (y : ℕ) (q : HelperRun) (pos : ℕ) : Charge :=
  let A := x.trace.aperture (x.trace.label (t a).toNat (tagCoord g)) (tagPast g)
    (if tagPast g then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)
  ⟨A,y,helperPolygons x t A.step g.path.val,q,(runTape x d A.step g.path.val).tail,pos⟩

/-- All conditions under which a reading exists. -/
structure Reads (x : HelperSample) (t : Fin d → ℤ) (r : ℝ) (a : Fin d) (g : AuxiliaryTag d)
    (y : ℕ) (q : HelperRun) (pos : ℕ) : Prop where
  seed : g.seed.val / 2 = a.val
  path : g.path.val < 2*d
  slot : x.trace.apertureSlot (child x t r a g) (x.trace.label (t a).toNat (tagCoord g)) = some y
  run : scheduledRun x t (child x t r a g) g.path.val = some q
  place : (helperPolygons x t (child x t r a g) g.path.val).place y = some (q.key,pos)
  value : taggedHelper x t r a g = (mkCharge x t r a g y q pos).observation
    (x.trace.fillingAt (child x t r a g))

theorem reads_or (x : HelperSample) (t : Fin d → ℤ) (r : ℝ) (a : Fin d) (g : AuxiliaryTag d) :
    taggedHelper x t r a g = noHelper ∨ ∃ y q pos, Reads x t r a g y q pos := by
  unfold taggedHelper
  by_cases h : g.seed.val / 2 = a.val ∧ g.path.val < 2*d
  swap
  · left; rw [ite_eq_right h]
  rw [ite_eq_left h]
  change (match chargeAt x t r a (tagCoord g) (tagPast g) g.path.val with
      | none => noHelper
      | some q => q.observation (x.trace.fillingAt q.aperture.step)) = noHelper ∨ _
  cases hq : chargeAt x t r a (tagCoord g) (tagPast g) g.path.val with
  | none => left; rfl
  | some c =>
    right
    have hq0 := hq
    unfold chargeAt at hq
    simp only [Option.bind_eq_bind] at hq
    by_cases hkind : (x.trace.aperture (x.trace.label (t a).toNat (tagCoord g)) (tagPast g)
        (if tagPast g then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).kind = .none ∨
        (x.trace.aperture (x.trace.label (t a).toNat (tagCoord g)) (tagPast g)
        (if tagPast g then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).kind = .initialWall
    · rw [ite_eq_left hkind] at hq; cases hq
    rw [ite_eq_right hkind] at hq
    simp only [Option.bind_eq_some_iff] at hq
    obtain ⟨y,hy,q,hqr,s,hs,h2⟩ := hq
    by_cases h3 : s.1 = q.key
    swap
    · rw [ite_eq_right h3] at h2; cases h2
    rw [ite_eq_left h3] at h2
    obtain rfl := Option.some.inj h2
    refine ⟨y,q,s.2,h.1,h.2,hy,hqr,?_,?_⟩
    · rw [← h3]; exact hs
    · unfold taggedHelper
      rw [ite_eq_left h]
      change (match chargeAt x t r a (tagCoord g) (tagPast g) g.path.val with
        | none => noHelper
        | some q => q.observation (x.trace.fillingAt q.aperture.step)) = _
      rw [hq0]
      rfl

lemma reads_of_available (h : (taggedHelper x t r a g).placement.available = true) :
    ∃ y q pos, Reads x t r a g y q pos := by
  rcases reads_or x t r a g with h1 | h1
  · rw [h1] at h; exact absurd h (by simp [noHelper])
  · exact h1

lemma child_le {y : ℕ} {q : HelperRun} {pos : ℕ} (h : Reads x t r a g y q pos) :
    child x t r a g ≤ x.main.word.length := by
  have h1 := slot_le h.slot
  have h2 := congrArg List.length (steps_word x)
  rw [List.length_map] at h2
  omega

/-! ### Two samples -/

section Two
variable (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word)
include hp hw

lemma trace_eq : x.trace.aperture = x'.trace.aperture ∧ x.trace.label = x'.trace.label ∧
    x.trace.apertureSlot = x'.trace.apertureSlot := by
  have hper : x.trace.perimeter = x'.trace.perimeter := by
    change (balancedTrace x.main.code).perimeter = (balancedTrace x'.main.code).perimeter
    rw [main_perimeter, main_perimeter, hp]
  have hst : x.trace.steps.map Prod.fst = x'.trace.steps.map Prod.fst := by
    rw [steps_word, steps_word, hw]
  exact ⟨aperture_congr hper hst,(label_congr hper hst).2.2,slot_congr hper hst⟩

lemma child_congr : child x t r a g = child x' t r a g := by
  obtain ⟨h1,h2,-⟩ := trace_eq hp hw
  unfold child reached
  rw [h1, h2]

/-- With the same earlier words the reading exists for both samples, with the same data. -/
theorem reads_congr {y : ℕ} {q : HelperRun} {pos : ℕ} (h : Reads x t r a g y q pos)
    (he : ∀ i < g.path.val, earlier x t (child x t r a g) i = earlier x' t (child x t r a g) i) :
    ∃ q', runKey q = runKey q' ∧ Reads x' t r a g y q' pos := by
  have hc := child_congr (t := t) (r := r) (a := a) (g := g) hp hw
  obtain ⟨h1,h2,h3⟩ := trace_eq hp hw
  have hs := same_start (t := t) hp hw he
  have hP := same_polygons (t := t) hp hw he
  rw [h.run] at hs
  cases hr : scheduledRun x' t (child x t r a g) g.path.val with
  | none => simp [hr] at hs
  | some q' =>
    rw [hr] at hs
    have hk : runKey q = runKey q' := Option.some.inj hs
    have hkey : q.key = q'.key := congrArg Prod.fst hk
    have hslot : x'.trace.apertureSlot (child x' t r a g)
        (x'.trace.label (t a).toNat (tagCoord g)) = some y := by
      rw [← hc, ← h2, ← h3]; exact h.slot
    have hplace : (helperPolygons x' t (child x' t r a g) g.path.val).place y =
        some (q'.key,pos) := by
      rw [← hc, ← hP.place, ← hkey]; exact h.place
    refine ⟨q',hk,h.seed,h.path,hslot,by rw [← hc]; exact hr,hplace,?_⟩
    -- the kind of the aperture is the same, so the reading is not `none`
    have hkind : ¬ ((x.trace.aperture (x.trace.label (t a).toNat (tagCoord g)) (tagPast g)
        (if tagPast g then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).kind = .none ∨
        (x.trace.aperture (x.trace.label (t a).toNat (tagCoord g)) (tagPast g)
        (if tagPast g then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).kind = .initialWall) := by
      intro hk
      have hv := h.value
      have : taggedHelper x t r a g = noHelper := by
        have h0 : chargeAt x t r a (tagCoord g) (tagPast g) g.path.val = none := by
          unfold chargeAt
          simp only [Option.bind_eq_bind]
          rw [ite_eq_left hk]
        unfold taggedHelper
        rw [ite_eq_left ⟨h.seed,h.path⟩]
        change (match chargeAt x t r a (tagCoord g) (tagPast g) g.path.val with
          | none => noHelper
          | some q => q.observation (x.trace.fillingAt q.aperture.step)) = noHelper
        rw [h0]
      rw [this] at hv
      have := congrArg (fun o => o.placement.available) hv
      simp [noHelper, Charge.observation, Charge.placement] at this
    have h0 : chargeAt x' t r a (tagCoord g) (tagPast g) g.path.val =
        some (mkCharge x' t r a g y q' pos) := by
      unfold chargeAt
      simp only [Option.bind_eq_bind]
      rw [← h1, ← h2, ite_eq_right hkind]
      have e1 : x'.trace.apertureSlot (x.trace.aperture (x.trace.label (t a).toNat (tagCoord g))
          (tagPast g) (if tagPast g then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).step
          (x.trace.label (t a).toNat (tagCoord g)) = some y := by rw [← h3]; exact h.slot
      have e2 : scheduledRun x' t (x.trace.aperture (x.trace.label (t a).toNat (tagCoord g))
          (tagPast g) (if tagPast g then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).step
          g.path.val = some q' := hr
      have e3 : (helperPolygons x' t (x.trace.aperture (x.trace.label (t a).toNat (tagCoord g))
          (tagPast g) (if tagPast g then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).step
          g.path.val).place y = some (q'.key,pos) := by
        rw [← hc] at hplace; exact hplace
      rw [e1, Option.bind_some, e2, Option.bind_some, e3, Option.bind_some]
      simp only [ite_true]
      unfold mkCharge
      rw [← h1, ← h2]
    unfold taggedHelper
    rw [ite_eq_left ⟨h.seed,h.path⟩]
    change (match chargeAt x' t r a (tagCoord g) (tagPast g) g.path.val with
      | none => noHelper
      | some q => q.observation (x'.trace.fillingAt q.aperture.step)) = _
    rw [h0]
    rfl

end Two

lemma margin_congr {P P' : PolygonState} (h : Same P P') {J J' : S08.Filling} (hJ : J.1 = J'.1)
    (y : ℕ) (ccw : Bool) : P.margin J y ccw = P'.margin J' y ccw := by
  rw [margin_eq, margin_eq, h.place, hJ]
  cases P'.place y with
  | none => rfl
  | some x => simp only [h.size]

lemma placement_congr {c c' : Charge} {J J' : S08.Filling}
    (h1 : c.before.margin J c.slot false = c'.before.margin J' c'.slot false)
    (h2 : c.before.margin J c.slot true = c'.before.margin J' c'.slot true)
    (h3 : c.run.filling.1 = c'.run.filling.1) (h4 : c.run.slot = c'.run.slot)
    (h5 : c.position = c'.position) : c.placement J = c'.placement J' := by
  unfold Charge.placement Charge.offset Charge.leftDepth Charge.rightDepth
  rw [h1, h2, h3, h4, h5]

/-- The part of a reading which is known at the start of the run. -/
theorem static_congr (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word) {y : ℕ}
    {q q' : HelperRun} {pos : ℕ} (h : Reads x t r a g y q pos) (h' : Reads x' t r a g y q' pos)
    (hk : runKey q = runKey q')
    (he : ∀ i < g.path.val, earlier x t (child x t r a g) i = earlier x' t (child x t r a g) i) :
    (taggedHelper x t r a g).placement = (taggedHelper x' t r a g).placement ∧
    (taggedHelper x t r a g).horizon = (taggedHelper x' t r a g).horizon ∧
    (taggedHelper x t r a g).filling = (taggedHelper x' t r a g).filling ∧
    (taggedHelper x t r a g).center = (taggedHelper x' t r a g).center ∧
    (taggedHelper x t r a g).circumference = (taggedHelper x' t r a g).circumference := by
  have hc := child_congr (t := t) (r := r) (a := a) (g := g) hp hw
  have hP := same_polygons (t := t) hp hw he
  have hJ := child_eq hp hw (child x t r a g)
  have h2 : q.filling.1 = q'.filling.1 := congrArg (fun x => x.2.1) hk
  have h3 : q.slot = q'.slot := congrArg (fun x => x.2.2) hk
  rw [hc] at hP hJ
  rw [h.value, h'.value, hc]
  have hb : (mkCharge x t r a g y q pos).before =
      helperPolygons x t (child x' t r a g) g.path.val := by rw [← hc]; rfl
  have hb' : (mkCharge x' t r a g y q' pos).before =
      helperPolygons x' t (child x' t r a g) g.path.val := rfl
  refine ⟨?_,?_,hc,rfl,?_⟩
  · exact placement_congr (by rw [hb, hb']; exact margin_congr hP hJ _ _)
      (by rw [hb, hb']; exact margin_congr hP hJ _ _) h2 h3 rfl
  · change F14.segmentBudget q.filling.1 = F14.segmentBudget q'.filling.1
    rw [h2]
  · change ((x.trace.fillingAt (child x' t r a g)).1 : ℝ) = (x'.trace.fillingAt (child x' t r a g)).1
    rw [hJ]

/-- The increments of a reading are the letters of the continued word. -/
theorem moves_eq {y : ℕ} {q : HelperRun} {pos : ℕ} (h : Reads x t r a g y q pos)
    {L : ℕ} (hL : L = (taggedHelper x t r a g).horizon) {b : Fin L → S08.RawMove}
    (hb : helperAugmentedWord x t (child x t r a g) g.path.val = List.ofFn b) (i : ℕ) (hi : i < L)
    (hi' : i < (taggedHelper x t r a g).horizon) :
    (taggedHelper x t r a g).moves ⟨i,hi'⟩ = S22.shellEncoding b ⟨i,hi⟩ := by
  have hz : (taggedHelper x t r a g).horizon = F14.segmentBudget q.filling.1 := by
    rw [h.value]; rfl
  have h1 : b ⟨i,hi⟩ = q.increment (runTape x d (child x t r a g) g.path.val).tail i := by
    unfold helperAugmentedWord at hb
    rw [h.run] at hb
    have h2 := congrArg (fun l : List S08.RawMove => l[i]?) hb
    simp only [List.getElem?_map, List.getElem?_range (show i < F14.segmentBudget q.filling.1 by omega),
      Option.map_some, List.getElem?_ofFn, hi, dite_true, Option.some.injEq] at h2
    exact h2.symm
  have h3 : ∀ (o : HelperObservation) (e : taggedHelper x t r a g = o) (hi'' : i < o.horizon),
      (taggedHelper x t r a g).moves ⟨i,hi'⟩ = o.moves ⟨i,hi''⟩ := by
    intro o e _; subst e; rfl
  rw [h3 _ h.value (by change i < F14.segmentBudget q.filling.1; omega)]
  unfold S22.shellEncoding
  rw [h1]
  change ((if (q.increment (runTape x d (child x t r a g) g.path.val).tail i).1 = .left then 0
    else 1), (q.increment (runTape x d (child x t r a g) g.path.val).tail i).2) = _
  cases (q.increment (runTape x d (child x t r a g) g.path.val).tail i).1 <;> rfl

/-- The reading is a function of the earlier words and of the continued word. -/
theorem tagged_congr (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word)
    (he : ∀ i < g.path.val, earlier x t (child x t r a g) i = earlier x' t (child x t r a g) i)
    (haug : helperAugmentedWord x t (child x t r a g) g.path.val =
      helperAugmentedWord x' t (child x t r a g) g.path.val) :
    taggedHelper x t r a g = taggedHelper x' t r a g := by
  have hc := child_congr (t := t) (r := r) (a := a) (g := g) hp hw
  rcases reads_or x t r a g with h | ⟨y,q,pos,h⟩
  · rcases reads_or x' t r a g with h' | ⟨y,q,pos,h'⟩
    · rw [h, h']
    · obtain ⟨q',-,h1⟩ := reads_congr (t := t) hp.symm hw.symm h' (fun i hi => by
        rw [← hc]; exact (he i hi).symm)
      have := congrArg (fun o => o.placement.available) (h.symm.trans h1.value)
      simp [noHelper, Charge.observation, Charge.placement] at this
  · obtain ⟨q',hk,h'⟩ := reads_congr (t := t) hp hw h he
    obtain ⟨h1,h2,h3,h4,h5⟩ := static_congr hp hw h h' hk he
    have hz : (taggedHelper x t r a g).horizon = F14.segmentBudget q.filling.1 := by
      rw [h.value]; rfl
    obtain ⟨b,hb⟩ : ∃ b : Fin (taggedHelper x t r a g).horizon → S08.RawMove,
        helperAugmentedWord x t (child x t r a g) g.path.val = List.ofFn b := by
      refine ⟨fun i => q.increment (runTape x d (child x t r a g) g.path.val).tail i, ?_⟩
      unfold helperAugmentedWord
      rw [h.run]
      dsimp only
      rw [← hz]
      exact List.ext_getElem (by simp) fun i _ _ => by simp
    have hm : ∀ i (hi : i < (taggedHelper x t r a g).horizon)
        (hi' : i < (taggedHelper x' t r a g).horizon),
        (taggedHelper x t r a g).moves ⟨i,hi⟩ = (taggedHelper x' t r a g).moves ⟨i,hi'⟩ :=
      fun i hi hi' => (moves_eq h rfl hb i hi hi).trans
        (moves_eq h' h2 (b := b) (by rw [← hc, ← haug, hb]) i hi hi').symm
    generalize taggedHelper x t r a g = o at h1 h2 h3 h4 h5 hm
    generalize taggedHelper x' t r a g = o' at h1 h2 h3 h4 h5 hm
    obtain ⟨p1,n1,m1,f1,c1,e1⟩ := o
    obtain ⟨p2,n2,m2,f2,c2,e2⟩ := o'
    dsimp only at h1 h2 h3 h4 h5 hm
    subst h1 h2 h3 h4 h5
    congr 1
    funext i
    exact hm i.1 i.2 i.2

/-! ### The tests -/

lemma rawTest_cast {s : Scales} {C c : ℝ} {p : ChargePlacement} {y : AuxiliaryCharge d}
    {n n' : ℕ} (hn : n = n') {z : Fin n → Fin 2 × ℤ} {z' : Fin n' → Fin 2 × ℤ}
    (h : ∀ i (hi : i < n) (hi' : i < n'), z ⟨i,hi⟩ = z' ⟨i,hi'⟩) (ht : rawTest s C c p y z) :
    rawTest s C c p y z' := by
  subst hn
  have : z = z' := funext fun i => h i.1 i.2 i.2
  rwa [← this]

theorem test_raw {o : WitnessObservation d} {s : Scales} {L C c α : ℝ} {y : AuxiliaryCharge d}
    (h : AuxiliaryTest o s L C c α y.base y.probe y.level y.tag) :
    rawTest s C c (o.helper y.base y.probe y.tag).placement y
      (o.helper y.base y.probe y.tag).moves := by
  unfold AuxiliaryTest at h
  unfold rawTest
  cases hk : y.tag.kind with
  | obstruction =>
    simp only [hk] at h ⊢
    exact h.2
  | origin =>
    simp only [hk] at h ⊢
    exact h.2.2

end CriticalFK.P587
