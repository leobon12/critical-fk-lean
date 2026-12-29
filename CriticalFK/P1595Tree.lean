import CriticalFK.P1595Trace
import CriticalFK.P1595Pattern
import CriticalFK.P843Children

/-! P1595: a tree of callers with prescribed codes: freshness is a function of the codes, and for one map the
source slots determine all disks, all chains of steps and all keys. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1595
open I01 S03 S08 S48 P490 P656 P659 F14 P952
open P1302 (CallerCode codeOf stepCaller targetIndex)

/-! The chain of a caller as a function of its disk, its source and its steps. -/
section chain
variable {n : ℕ+} {M : ST1.Decorated n}

def startOf (P : Pict M) (i : ℕ) : Pict M :=
  if h : ∃ (E : Filling) (r : DiskDart E.2 ≃ DiskDart P.1.2), S48.IsReroot E P.1 i r then
    ⟨h.choose, P.2 ∘ h.choose_spec.choose⟩ else P

theorem startOf_eq {P : Pict M} {i : ℕ} {E : Filling} {r : DiskDart E.2 ≃ DiskDart P.1.2}
    (hr : S48.IsReroot E P.1 i r) : startOf P i = ⟨E, P.2 ∘ r⟩ := by
  have h : ∃ (E : Filling) (r : DiskDart E.2 ≃ DiskDart P.1.2), S48.IsReroot E P.1 i r := ⟨E, r, hr⟩
  rw [startOf, dite_eq_left h]
  have h1 := h.choose_spec.choose_spec
  generalize h.choose_spec.choose = s at h1
  generalize h.choose = F at s h1
  obtain rfl : F = E := P480.Rer.left_unique ⟨s, h1⟩ ⟨r, hr⟩
  rw [P489.reroot_unique h1 hr]

theorem startOf_spec (P : Pict M) (i : ℕ) : P480.Rer i (startOf P i).1 P.1 := by
  obtain ⟨E, r, hr⟩ := P480.rer_exists i P.1
  rw [startOf_eq hr]; exact ⟨r, hr⟩

def chainOf (P : Pict M) (w : List Step) : List (Pict M × Pict M) :=
  if h : ∃ l Q, Walk P w l Q then h.choose else []

theorem chainOf_eq {P Q : Pict M} {w l} (h : Walk P w l Q) : chainOf P w = l := by
  have h' : ∃ l Q, Walk P w l Q := ⟨l, Q, h⟩
  rw [chainOf, dite_eq_left h']
  exact (h'.choose_spec.choose_spec.unique h).1
end chain

variable {k : ℕ}

/-- The chain of the first L steps of a caller. -/
def chain (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (w : List Step) :=
  chainOf (startOf (pictOf c.disk) c.sourceIndex) w

def stepsOf (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (L : ℕ) : List Step :=
  ((callerTrace x c).take L).map (·.step)

theorem caller_chain {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c)
    (hl : Located c.disk) (L : ℕ) : ∃ Q : Pict (ST1.representative x.1.1),
      Walk (startOf (pictOf c.disk) c.sourceIndex) (stepsOf x c L) (chain x c (stepsOf x c L)) Q ∧
      (chain x c (stepsOf x c L)).map (·.2) = ((callerTrace x c).take L).map (fun e => pictOf e.child) ∧
      restOf ((callerTrace x c).take L) (startOf (pictOf c.disk) c.sourceIndex).1 = Q.1 ∧
      (∀ (i : ℕ) (p : Pict (ST1.representative x.1.1) × Pict (ST1.representative x.1.1)) (a : Step),
        (chain x c (stepsOf x c L))[i]? = some p → (stepsOf x c L)[i]? = some a →
        P480.Fits (dirOf x.2 (loopAt p.1)) a) ∧
      (∀ p ∈ chain x c (stepsOf x c L), Whole (rng p.1) ∧ Whole (rng p.2) ∧
        ∀ d, diskCrossed p.1.1.2 d → ∃ t, p.1.2 d = .inl t) ∧
      Function.Injective (startOf (pictOf c.disk) c.sourceIndex).2 ∧
      rng (startOf (pictOf c.disk) c.sourceIndex) = range c.disk.dart := by
  obtain ⟨E, r, l, Q, hr, h1, h2, h3, h4, h5⟩ := caller_walk hc hl L
  have hs : startOf (pictOf c.disk) c.sourceIndex = ⟨E, c.disk.dart ∘ r⟩ := startOf_eq (P := pictOf c.disk) hr
  have hch : chain x c (stepsOf x c L) = l := by rw [chain, hs]; exact chainOf_eq h1
  rw [hch, hs]
  exact ⟨Q, h1, h2, h3, h4, h5, hc.1.comp r.injective, rng_comp c.disk r⟩

/-- The tree of addresses. -/
structure IsTree (A : Finset (List ℕ)) (En : List ℕ → List ℕ) (L : List ℕ → ℕ) : Prop where
  root : [] ∈ A
  step : ∀ a i, a ++ [i] ∈ A ↔ a ∈ A ∧ i ∈ En a
  few : ∀ a ∈ A, ∀ i ∈ En a, i < L a

/-- The callers d at the addresses A, below the disk R, have the codes o. -/
structure Good (A : Finset (List ℕ)) (En : List ℕ → List ℕ) (L : List ℕ → ℕ) (src tgt : List ℕ → Bool)
    (o : List ℕ → CallerCode) (x : FiniteSample k) (R : EmbeddedDisk (ST1.representative x.1.1))
    (d : List ℕ → FanCaller (ST1.representative x.1.1)) : Prop where
  root : d [] = freshCaller x R true
  child : ∀ a i, a ++ [i] ∈ A → ∃ e, (callerTrace x (d a))[i]? = some e ∧ d (a ++ [i]) = detachedCaller x (d a) e
  code : ∀ a ∈ A, codeOf x (d a) (L a) (En a) (src a) (tgt a) = o a
  injective : Function.Injective R.dart
  located : Located R

theorem stepCaller_append (x : FiniteSample k) (a : List ℕ) (i : ℕ) : ∀ c : FanCaller (ST1.representative x.1.1),
    stepCaller x c (a ++ [i]) =
      (stepCaller x c a).bind fun d => ((callerTrace x d)[i]?).map (detachedCaller x d) := by
  induction a with
  | nil =>
    intro c
    simp only [List.nil_append, stepCaller, Option.bind_some]
    cases (callerTrace x c)[i]? <;> rfl
  | cons j a ih =>
    intro c
    simp only [List.cons_append, stepCaller]
    cases (callerTrace x c)[j]? with
    | none => rfl
    | some e => exact ih _

variable {A : Finset (List ℕ)} {En : List ℕ → List ℕ} {L : List ℕ → ℕ} {src tgt : List ℕ → Bool}
  {o : List ℕ → CallerCode}

theorem good_of {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)} (hA : IsTree A En L)
    (hi : Function.Injective R.dart) (hl : Located R)
    (h : ∀ a ∈ A, ∃ d, stepCaller x (freshCaller x R true) a = some d ∧
      codeOf x d (L a) (En a) (src a) (tgt a) = o a) :
    Good A En L src tgt o x R fun a => (stepCaller x (freshCaller x R true) a).getD (freshCaller x R true) := by
  refine ⟨rfl, fun a i ha => ?_, fun a ha => ?_, hi, hl⟩
  · obtain ⟨d, hd, -⟩ := h _ ha
    rw [stepCaller_append] at hd
    obtain ⟨c, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e, he, hd⟩ := Option.map_eq_some_iff.1 hd
    refine ⟨e, ?_, ?_⟩
    · rw [hc]; exact he
    · rw [stepCaller_append, hc]
      simp only [Option.bind_some, he, Option.map_some, Option.getD_some]
  · obtain ⟨d, hd, hc⟩ := h a ha
    rw [hd]; exact hc

theorem IsTree.parent (hA : IsTree A En L) {a : List ℕ} {i : ℕ} (h : a ++ [i] ∈ A) : a ∈ A := ((hA.step a i).1 h).1

theorem IsTree.prefix (hA : IsTree A En L) (a : List ℕ) : ∀ b, a ++ b ∈ A → a ∈ A := by
  intro b
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton b i ih => intro h; rw [← List.append_assoc] at h; exact ih (hA.parent h)

section one
variable {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)}
  {d : List ℕ → FanCaller (ST1.representative x.1.1)}

theorem Good.valid (hA : IsTree A En L) (h : Good A En L src tgt o x R d) :
    ∀ a ∈ A, CallerValid (d a) ∧ Located (d a).disk := by
  intro a
  induction a using List.reverseRecOn with
  | nil => intro _; rw [h.root]; exact ⟨fresh_valid R h.injective true, h.located⟩
  | append_singleton a i ih =>
    intro ha
    obtain ⟨e, he, hd⟩ := h.child a i ha
    have hm := List.mem_of_getElem? he
    rw [hd]
    exact ⟨detached_valid hm, detached_located (ih (hA.parent ha)).2 hm⟩

theorem detached_cases (c : FanCaller (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) :
    (∃ b, detachedCaller x c e = freshCaller x e.child b) ∨
      detachedCaller x c e = ⟨e.child, c.poolKey, c.originalRim, c.eligible.filter (· ∈ e.child.boundary), 0, false, false⟩ := by
  unfold detachedCaller
  cases e.step with
  | face => exact .inl ⟨_, rfl⟩
  | bridge =>
    dsimp only
    split_ifs
    · exact .inl ⟨_, rfl⟩
    · exact .inr rfl

/-- What a birth is, and what is inherited. -/
theorem Good.shape (h : Good A En L src tgt o x R d) : ∀ a ∈ A,
    ((d a).fresh = true → (d a).sourceIndex =
        ((cyclicSlot (d a).disk.filling.1 (sourceSeed x.2 (d a).disk.key)).map Fin.val).getD 0 ∧
      (d a).poolKey = (d a).disk.key ∧ (d a).originalRim = (d a).disk.boundary.rotate (d a).sourceIndex ∧
      (d a).eligible = (d a).disk.boundary) ∧ ((d a).fresh = false → (d a).sourceIndex = 0) := by
  have hf : ∀ (D : EmbeddedDisk (ST1.representative x.1.1)) (b : Bool), let c := freshCaller x D b
      (c.fresh = true → c.sourceIndex = ((cyclicSlot c.disk.filling.1 (sourceSeed x.2 c.disk.key)).map Fin.val).getD 0 ∧
      c.poolKey = c.disk.key ∧ c.originalRim = c.disk.boundary.rotate c.sourceIndex ∧
      c.eligible = c.disk.boundary) ∧ (c.fresh = false → c.sourceIndex = 0) :=
    fun D b => ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => by simp [freshCaller] at h⟩
  intro a ha
  rcases List.eq_nil_or_concat a with rfl | ⟨a, i, rfl⟩
  · rw [h.root]; exact hf R true
  · rw [List.concat_eq_append] at ha ⊢
    obtain ⟨e, -, hd⟩ := h.child a i ha
    rw [hd]
    rcases detached_cases (x := x) (d a) e with ⟨b, hb⟩ | hb
    · rw [hb]; exact hf _ _
    · rw [hb]; exact ⟨fun h => by simp at h, fun _ => rfl⟩

theorem Good.steps (h : Good A En L src tgt o x R d) {a} (ha : a ∈ A) :
    (o a).steps.map Prod.fst = stepsOf x (d a) (L a) := by
  rw [← h.code a ha]
  simp only [codeOf, List.map_map, stepsOf]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, List.getElem?_zipIdx]
  cases ((callerTrace x (d a)).take (L a))[i]? <;> simp

theorem Good.event (hA : IsTree A En L) (h : Good A En L src tgt o x R d) {a i} (ha : a ++ [i] ∈ A) :
    ∃ e, (callerTrace x (d a))[i]? = some e ∧ ((callerTrace x (d a)).take (L a))[i]? = some e ∧
      d (a ++ [i]) = detachedCaller x (d a) e ∧ (d (a ++ [i])).disk = e.child := by
  obtain ⟨e, he, hd⟩ := h.child a i ha
  obtain ⟨h1, h2⟩ := (hA.step a i).1 ha
  refine ⟨e, he, ?_, hd, by rw [hd, P843.detached_disk]⟩
  rw [List.getElem?_take_of_lt (hA.few a h1 i h2)]; exact he
end one

/-! Freshness is read off the codes. -/
def callerMarks {x : FiniteSample k} (c : FanCaller (ST1.representative x.1.1)) : List Bool :=
  marksOf c.eligible (c.disk.boundary.rotate c.sourceIndex)

theorem marks_all (l l' : List ℕ) (h : ∀ t ∈ l, t ∈ l') : marksOf l' l = List.replicate l.length true := by
  rw [marksOf, List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
  simpa using h t ht

theorem fresh_marks (x : FiniteSample k) (D : EmbeddedDisk (ST1.representative x.1.1)) (b : Bool) :
    callerMarks (freshCaller x D b) = List.replicate D.filling.1 true := by
  have h := marks_all (D.boundary.rotate (freshCaller x D b).sourceIndex) D.boundary (by simp)
  rw [List.length_rotate, boundary_length] at h
  exact h

theorem detached_marks {x : FiniteSample k} (c : FanCaller (ST1.representative x.1.1))
    (a : PeelEvent (ST1.representative x.1.1)) :
    ((detachedCaller x c a).fresh, callerMarks (detachedCaller x c a)) = match a.step with
      | .face _ _ => (true, List.replicate a.child.filling.1 true)
      | .bridge _ _ => if true ∈ marksOf c.eligible a.child.boundary then
          (false, marksOf c.eligible a.child.boundary) else (true, List.replicate a.child.filling.1 true) := by
  unfold detachedCaller
  cases a.step with
  | face => dsimp only; rw [fresh_marks]; rfl
  | bridge s j =>
    dsimp only
    have he : (c.eligible.filter (· ∈ a.child.boundary) = []) ↔ ¬ true ∈ marksOf c.eligible a.child.boundary := by
      simp only [List.filter_eq_nil_iff, marksOf, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro h ⟨t, h1, h2⟩; exact h t h2 h1
      · intro h t h1 h2; exact h ⟨t, h2, h1⟩
    by_cases h : true ∈ marksOf c.eligible a.child.boundary
    · rw [ite_eq_right (fun hh => he.1 hh h), ite_eq_left h]
      refine Prod.ext rfl ?_
      simp only [callerMarks, List.rotate_zero, marksOf]
      refine List.map_congr_left fun t ht => ?_
      simp [ht]
    · rw [ite_eq_left (he.2 h), ite_eq_right h, fresh_marks]; rfl

theorem Good.marks {k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'} {R : EmbeddedDisk (ST1.representative x.1.1)}
    {R' : EmbeddedDisk (ST1.representative x'.1.1)} {d d'} (hA : IsTree A En L)
    (h : Good A En L src tgt o x R d) (h' : Good A En L src tgt o x' R' d') :
    ∀ a ∈ A, (d a).fresh = (d' a).fresh ∧ callerMarks (d a) = callerMarks (d' a) := by
  have hsize : ∀ a ∈ A, (d a).disk.filling.1 = (d' a).disk.filling.1 := fun a ha =>
    (congrArg CallerCode.size (h.code a ha)).trans (congrArg CallerCode.size (h'.code a ha)).symm
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro ha
    have h1 := hsize [] ha
    rw [h.root, h'.root] at h1 ⊢
    exact ⟨rfl, by rw [fresh_marks, fresh_marks]; exact congrArg (List.replicate · true) h1⟩
  | append_singleton a i ih =>
    intro ha
    have hpa := hA.parent ha
    obtain ⟨-, hm⟩ := ih hpa
    obtain ⟨hv, hl⟩ := h.valid hA a hpa
    obtain ⟨hv', hl'⟩ := h'.valid hA a hpa
    obtain ⟨e, he, het, hd, hdd⟩ := h.event hA ha
    obtain ⟨e', he', het', hd', hdd'⟩ := h'.event hA ha
    have hst : stepsOf x (d a) (L a) = stepsOf x' (d' a) (L a) := (h.steps hpa).symm.trans (h'.steps hpa)
    have hstep : e.step = e'.step := by
      have h1 : (stepsOf x (d a) (L a))[i]? = some e.step := by simp only [stepsOf, List.getElem?_map, het, Option.map_some]
      have h2 : (stepsOf x' (d' a) (L a))[i]? = some e'.step := by
        simp only [stepsOf, List.getElem?_map, het', Option.map_some]
      rw [hst, h2] at h1
      exact (Option.some.inj h1).symm
    have hper : e.child.filling.1 = e'.child.filling.1 := by
      have := hsize _ ha
      rwa [hdd, hdd'] at this
    have hb : ∀ s j, e.step = .bridge s j →
        marksOf (d a).eligible e.child.boundary = marksOf (d' a).eligible e'.child.boundary := by
      intro s j hj
      cases ht : (d a).target x with
      | none => simp [callerTrace, ht] at he
      | some t =>
      cases ht' : (d' a).target x' with
      | none => simp [callerTrace, ht'] at he'
      | some t' =>
        have hrim : ∀ {m : ℕ} {y : FiniteSample m} {c : FanCaller (ST1.representative y.1.1)} {t : ℕ}
            (_ : CallerValid c) (_ : c.target y = some t), frameRim (frameAt c.disk.boundary c.sourceIndex
              (c.disk.boundary.idxOf t)) = c.disk.boundary.rotate c.sourceIndex := by
          intro m y c t hc ht
          obtain ⟨E, r, hr⟩ := P480.rer_exists c.sourceIndex c.disk.filling
          rw [← (caller_initial_root hc ht hr).rim (caller_initial hc ht)]
          exact atRoot_boundary _ hr
        simp only [stepsOf, callerTrace, ht, ht', routeTrace] at hst het het'
        refine trace_marks _ _ _ _ _ _ ?_ ?_ ?_ (L a) hst i e e' het het' s j hj
        · exact P799.oldBoundary_of_subset hv.1 hv.2.1
        · exact P799.oldBoundary_of_subset hv'.1 hv'.2.1
        · dsimp only
          rw [hrim hv ht, hrim hv' ht']
          exact hm
    have h1 := detached_marks (d a) e
    have h2 := detached_marks (d' a) e'
    rw [hd, hd']
    refine Prod.mk.inj (h1.trans (Eq.trans ?_ h2.symm))
    rw [← hstep, hper]
    cases hs : e.step with
    | face => rfl
    | bridge s j => dsimp only; rw [hb s j hs]

/-! One map, two tapes, the same source slots: the same disks. -/
theorem key_congr {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M} (h : pictOf D = pictOf E)
    (hb : D.blue = E.blue) (hp : 0 < D.filling.1) : D.key = E.key ∧ D.boundary = E.boundary := by
  obtain ⟨F, f, t, b⟩ := D
  obtain ⟨G, g, u, c⟩ := E
  obtain rfl : b = c := hb
  cases h
  have hp : F.1 ≠ 0 := Nat.ne_of_gt hp
  refine ⟨?_, rfl⟩
  simp only [EmbeddedDisk.key, hp, ite_false]
  rfl

theorem trace_blue {x : FiniteSample k} (fuel : ℕ) : ∀ {z : PeelState (ST1.representative x.1.1)} {a},
    a ∈ peelTrace x fuel z → a.child.blue = stepBlue a.step z.disk.blue := by
  induction fuel with
  | zero => intro z a ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro z a ha
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some e =>
      have he := event_colors (nextPeel_some hn)
      simp only [peelTrace, hn, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact he.1
      · rw [ih ha, he.2]

theorem caller_blue {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {a} (ha : a ∈ callerTrace x c) :
    a.child.blue = stepBlue a.step c.disk.blue := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact trace_blue _ ha

theorem Good.congr {y : ST1.Sample (ST4.size k)} {u u' : Seeds} {R : EmbeddedDisk (ST1.representative y.1)} {d d'}
    (hA : IsTree A En L) (h : Good (k := k) A En L src tgt o (y, u) R d)
    (h' : Good (k := k) A En L src tgt o (y, u') R d')
    (hs : ∀ a ∈ A, (d a).sourceIndex = (d' a).sourceIndex) :
    ∀ a ∈ A, pictOf (d a).disk = pictOf (d' a).disk ∧ (d a).disk.blue = (d' a).disk.blue ∧
      (0 < (d a).disk.filling.1 → (d a).poolKey = (d' a).poolKey) := by
  intro a
  induction a using List.reverseRecOn with
  | nil => intro _; rw [h.root, h'.root]; exact ⟨rfl, rfl, fun _ => rfl⟩
  | append_singleton a i ih =>
    intro ha
    have hpa := hA.parent ha
    obtain ⟨hp, hb, hk⟩ := ih hpa
    obtain ⟨hv, hl⟩ := h.valid hA a hpa
    obtain ⟨hv', hl'⟩ := h'.valid hA a hpa
    obtain ⟨e, he, het, hd, hdd⟩ := h.event hA ha
    obtain ⟨e', he', het', hd', hdd'⟩ := h'.event hA ha
    have hst : stepsOf (y, u) (d a) (L a) = stepsOf (y, u') (d' a) (L a) := (h.steps hpa).symm.trans (h'.steps hpa)
    have hstep : e.step = e'.step := by
      have h1 : (stepsOf (y, u) (d a) (L a))[i]? = some e.step := by
        simp only [stepsOf, List.getElem?_map, het, Option.map_some]
      have h2 : (stepsOf (y, u') (d' a) (L a))[i]? = some e'.step := by
        simp only [stepsOf, List.getElem?_map, het', Option.map_some]
      rw [hst, h2] at h1
      exact (Option.some.inj h1).symm
    obtain ⟨Q, -, h2, -⟩ := caller_chain (x := (y, u)) hv hl (L a)
    obtain ⟨Q', -, h2', -⟩ := caller_chain (x := (y, u')) hv' hl' (L a)
    have hch : chain (y, u) (d a) (stepsOf (y, u) (d a) (L a)) = chain (y, u') (d' a) (stepsOf (y, u') (d' a) (L a)) := by
      rw [chain, chain, hst, hp, hs a hpa]
    have hpic : pictOf e.child = pictOf e'.child := by
      have h3 := congrArg (·[i]?) (h2.symm.trans ((congrArg (List.map (·.2)) hch).trans h2'))
      simp only [List.getElem?_map, het, het', Option.map_some, Option.some.injEq] at h3
      exact h3
    have hbl : e.child.blue = e'.child.blue := by
      rw [caller_blue (x := (y, u)) (List.mem_of_getElem? he), caller_blue (x := (y, u')) (List.mem_of_getElem? he'), hstep, hb]
    rw [hdd, hdd']
    refine ⟨hpic, hbl, fun hpos => ?_⟩
    have hf := (h.marks hA h' _ ha).1
    by_cases hfr : (d (a ++ [i])).fresh = true
    · rw [((h.shape _ ha).1 hfr).2.1, ((h'.shape _ ha).1 (hf ▸ hfr)).2.1, hdd, hdd']
      exact (key_congr hpic hbl hpos).1
    · have hin : ∀ {u : Seeds} {c : FanCaller (ST1.representative y.1)} {e : PeelEvent (ST1.representative y.1)},
          (detachedCaller (k := k) (y, u) c e).fresh ≠ true → (detachedCaller (k := k) (y, u) c e).poolKey = c.poolKey := by
        intro u c e hh
        unfold detachedCaller at hh ⊢
        cases hs : e.step with
        | face => simp [hs, freshCaller] at hh
        | bridge =>
          simp only [hs] at hh ⊢
          split_ifs at hh ⊢
          · simp [freshCaller] at hh
          · rfl
      rw [hf] at hfr
      have hfr' := hfr
      rw [← hf] at hfr
      rw [hd] at hfr ⊢
      rw [hd'] at hfr' ⊢
      rw [hin hfr, hin hfr']
      refine hk ?_
      have : ((d a).target (k := k) (y, u)).isSome := by
        cases ht : (d a).target (k := k) (y, u) with
        | none => simp [callerTrace, ht] at he
        | some t => rfl
      have := target_perimeter hv this
      omega

end CriticalFK.P1595
