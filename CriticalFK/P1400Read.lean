import CriticalFK.P577Plan
import CriticalFK.P587Skeleton
import CriticalFK.P1400Raw
import CriticalFK.P1400Children

/-! P1400: what the helper part of a retained record reads: the words of the runs in one
offspring disk, and the main blocks, which never contain this disk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P1400
open I01 S08 P574 P577

/-- The new entries of stage 3. -/
structure HelperPart where
  block : Option PrimitiveBlock
  offsets : Fin 2 → ℤ
  deriving Countable
instance : MeasurableSpace HelperPart := ⊤
instance : DiscreteMeasurableSpace HelperPart := ⟨fun _ => trivial⟩

def helperPart (R : PassageRecord) : HelperPart := ⟨R.helper.map primitiveBlock, R.helperOffsets⟩

section
variable {d : ℕ} (e : PassageCase) (r P : ℝ) (t : Fin d → ℤ) (a : Fin d)

abbrev theCharge (x : HelperSample) : Option Charge :=
  chargeAt x t (outerCut e r e.half.forward : ℕ) a e.half.coordinate (!e.half.forward) e.prescription

abbrev theRecord (x : HelperSample) : PassageRecord := passageRecord e r P (actualView e r a (x,t))

/-- The aperture of base `a` in a trace. -/
def theAperture (T : SegmentTrace) : Aperture :=
  T.aperture (T.label (t a).toNat e.half.coordinate) (!e.half.forward)
    (if e.half.forward then (t a).toNat + outerCut e r e.half.forward
      else (t a).toNat - outerCut e r e.half.forward)

def Good (x : HelperSample) : Prop := ∃ q, theCharge e r t a x = some q ∧
  helperOuterCut e r ≤ q.run.trace.steps.length ∧ outerCut e r false ≤ (t a).toNat ∧
  ∀ b, |(theRecord e r P t a x).helperOffsets b| ≤ recordBound e P

/-- The factor of one level. -/
def Y (h : MainContents → HelperPart → ℝ≥0∞) (x : HelperSample) : ℝ≥0∞ :=
  if Good e r P t a x then h (mainContents (theRecord e r P t a x))
    (helperPart (theRecord e r P t a x)) else 0

/-- The distance of an anchor, as the record reads it. -/
def anchor (x : HelperSample) (q : Charge) (b : Fin 2) : ℤ :=
  let up : ℤ := if e.kind = .positive then seamNear e P else -(seamNear e P : ℤ)
  (q.anchorDistance x.trace (x.trace.label (t a).toNat e.half.coordinate +
    if b = 0 then up else -up) (decide (b = 0)) : ℤ)
end

/-- A finite word as a sequence. -/
def seq (l : List RawMove) (i : ℕ) : RawMove := l[i]?.getD (.left,0)

variable {d : ℕ} {e : PassageCase} {r P : ℝ} {t : Fin d → ℤ} {a : Fin d} {x x' : HelperSample}

lemma charge_facts {q : Charge} (h : theCharge e r t a x = some q) :
    q.aperture = theAperture e r t a x.trace ∧ q.aperture.kind ≠ .none ∧
    q.aperture.kind ≠ .initialWall ∧ q.aperture.step ≤ x.trace.steps.length ∧
    q.before = helperPolygons x t q.aperture.step e.prescription ∧
    scheduledRun x t q.aperture.step e.prescription = some q.run := by
  have h' := h
  unfold theCharge chargeAt at h
  simp only [Option.bind_eq_bind, Nat.ceil_natCast] at h
  set A := x.trace.aperture (x.trace.label (t a).toNat e.half.coordinate) (!e.half.forward)
    (if (!e.half.forward) = true then (t a).toNat - outerCut e r e.half.forward
      else (t a).toNat + outerCut e r e.half.forward) with hA
  have hAA : A = theAperture e r t a x.trace := by
    rw [hA]; unfold theAperture; cases e.half.forward <;> rfl
  split_ifs at h with h1
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨y,hy,q',hq',s,hs,h2⟩ := h
  split_ifs at h2 with h3
  obtain rfl := Option.some.inj h2
  rw [not_or] at h1
  exact ⟨hAA,h1.1,h1.2,slot_le hy,rfl,hq'⟩

lemma trace_congr (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word) :
    x.trace.perimeter = x'.trace.perimeter ∧
      x.trace.steps.map Prod.fst = x'.trace.steps.map Prod.fst := by
  refine ⟨?_, by rw [P587.steps_word, P587.steps_word, hw]⟩
  change (balancedTrace x.main.code).perimeter = (balancedTrace x'.main.code).perimeter
  rw [main_perimeter, main_perimeter, hp]

lemma theAperture_congr (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word) :
    theAperture e r t a x.trace = theAperture e r t a x'.trace := by
  obtain ⟨h1,h2⟩ := trace_congr hp hw
  unfold theAperture
  rw [aperture_congr h1 h2, (label_congr h1 h2).2.2]

/-- Samples with the same words of the earlier runs have the same start of the run. -/
lemma charge_congr (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word)
    (he : ∀ i < e.prescription, P587.earlier x t (theAperture e r t a x.trace).step i =
      P587.earlier x' t (theAperture e r t a x.trace).step i)
    {q : Charge} (h : theCharge e r t a x = some q) :
    ∃ q', theCharge e r t a x' = some q' ∧ q'.aperture = q.aperture ∧
      q'.before.place = q.before.place ∧ P587.runKey q'.run = P587.runKey q.run := by
  obtain ⟨hA,-,-,-,-,-⟩ := charge_facts h
  rw [← hA] at he
  obtain ⟨h1,h2⟩ := trace_congr hp hw
  have hS := P587.same_polygons hp hw he
  have hR := P587.same_start hp hw he
  unfold theCharge chargeAt at h ⊢
  simp only [Option.bind_eq_bind, Nat.ceil_natCast] at h ⊢
  rw [← aperture_congr h1 h2, ← (label_congr h1 h2).2.2, ← slot_congr h1 h2]
  set A := x.trace.aperture (x.trace.label (t a).toNat e.half.coordinate) (!e.half.forward)
    (if (!e.half.forward) = true then (t a).toNat - outerCut e r e.half.forward
      else (t a).toNat + outerCut e r e.half.forward) with hAd
  split_ifs at h ⊢ with h3
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨y,hy,q₁,hq₁,s,hs,h4⟩ := h
  split_ifs at h4 with h5
  obtain rfl := Option.some.inj h4
  dsimp only at hS hR he
  rw [hq₁, Option.map_some] at hR
  obtain ⟨q₂,hq₂,hk⟩ := Option.map_eq_some_iff.1 hR.symm
  have hkey : q₂.key = q₁.key := congrArg Prod.fst hk
  have hs' : (helperPolygons x' t A.step e.prescription).place y = some s := by rw [← hS.place, hs]
  refine ⟨⟨A,y,helperPolygons x' t A.step e.prescription,q₂,
    (runTape x' d A.step e.prescription).tail,s.2⟩,?_,rfl,hS.place.symm,hk⟩
  simp only [Option.bind_eq_some_iff]
  exact ⟨y,hy,q₂,hq₂,s,hs',by rw [ite_eq_left (hkey ▸ h5)]⟩

lemma anchor_congr (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word)
    {q q' : Charge} (h1 : q'.aperture = q.aperture) (h2 : q'.before.place = q.before.place)
    (h3 : P587.runKey q'.run = P587.runKey q.run) (b : Fin 2) :
    anchor e P t a x' q' b = anchor e P t a x q b := by
  obtain ⟨h4,h5⟩ := trace_congr hp hw
  have k1 : q'.run.key = q.run.key := congrArg Prod.fst h3
  have k2 : q'.run.filling.1 = q.run.filling.1 := congrArg (fun x => x.2.1) h3
  have k3 : q'.run.slot = q.run.slot := congrArg (fun x => x.2.2) h3
  unfold anchor Charge.anchorDistance
  rw [← (label_congr h4 h5).2.2, ← slot_congr h4 h5, h1, h2, k1, k2, k3]

/-! ### The helper entries of the record -/

lemma increment_word (q : HelperRun) (tail : List RawMove) {i : ℕ} (hi : i < q.trace.steps.length) :
    q.increment tail i = seq ((P587.runWord q).map forgetStep) i := by
  simp [HelperRun.increment, seq, P587.runWord, hi]

lemma path_walk (q : HelperRun) (tail : List RawMove) (m : ℕ) (b : Fin 2) :
    q.path tail m b = walk (q.increment tail) m b := rfl

lemma walk_eq {y y' : ℕ → RawMove} {m : ℕ} (h : ∀ i < m, y i = y' i) : walk y m = walk y' m := by
  funext b
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

lemma block_eq {y y' : ℕ → RawMove} {lo n : ℕ} (h : ∀ i < lo + n, y i = y' i) :
    blockAt lo n y = blockAt lo n y' :=
  congrArg List.ofFn (funext fun j => h _ (by omega))

lemma helper_read (hh : e.hasHelper = true) (hcut : helperInner e r ≤ helperOuterCut e r)
    {q : Charge} (h : theCharge e r t a x = some q)
    (hl : helperOuterCut e r ≤ q.run.trace.steps.length) {y : ℕ → RawMove}
    (hy : ∀ i < q.run.trace.steps.length, y i = seq ((P587.runWord q.run).map forgetStep) i) :
    helperPart (theRecord e r P t a x) =
      ⟨some (helperInner e r, blockAt (helperInner e r) (helperOuterCut e r - helperInner e r) y),
        fun b => walk y (helperInner e r) b + anchor e P t a x q b⟩ := by
  have hq : (actualView e r a (x,t)).charge = some q := h
  unfold helperPart theRecord passageRecord
  simp only [hh, ite_true, hq, Option.map_some, Option.getD_some]
  congr 1
  · unfold primitiveBlock SegmentTrace.block
    simp only [List.map_map]
    refine congrArg some (Prod.ext rfl ?_)
    dsimp only
    refine List.ext_getElem? fun i => ?_
    unfold blockAt
    simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop, List.getElem?_ofFn]
    by_cases hi : i < helperOuterCut e r - helperInner e r
    · have h1 : helperInner e r + i < q.run.trace.steps.length := by omega
      simp only [hi, dite_true, ite_true, List.getElem?_eq_getElem h1, Option.map_some]
      rw [hy _ h1]
      simp [seq, P587.runWord, h1, plainMove]
    · simp [hi]
  · funext b
    rw [path_walk]
    congr 1
    exact congrFun (walk_eq fun i hi => by
      rw [hy i (by omega), increment_word _ _ (by omega)]) b

/-! ### The main entries -/

/-- The steps in the two main blocks. -/
def InBlock (e : PassageCase) (r : ℝ) (base v : ℕ) : Prop :=
  (base - outerCut e r false ≤ v ∧
    v < base - outerCut e r false + (outerCut e r false - innerCut e r)) ∨
  (base + innerCut e r ≤ v ∧ v < base + innerCut e r + (outerCut e r true - innerCut e r))

lemma block_congr {T T' : SegmentTrace} {lo n : ℕ} (h : ∀ v, lo ≤ v → v < lo+n →
    T.steps[v]? = T'.steps[v]?) (f : ℤ) : T.block lo n f = T'.block lo n f := by
  unfold SegmentTrace.block
  congr 2
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_take, List.getElem?_drop]
  split_ifs with hi
  · exact h _ (by omega) (by omega)
  · rfl

lemma main_congr (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word)
    (hb : ∀ v, InBlock e r (t a).toNat v → x.trace.steps[v]? = x'.trace.steps[v]?) :
    mainContents (theRecord e r P t a x) = mainContents (theRecord e r P t a x') := by
  obtain ⟨h1,h2⟩ := trace_congr hp hw
  obtain ⟨g1,g2,g3⟩ := label_congr h1 h2
  have g4 := path_congr h2
  have g5 := aperture_congr h1 h2
  have g6 : ∀ u : ℕ, x.trace.steps[u]?.map Prod.fst = x'.trace.steps[u]?.map Prod.fst := fun u => by
    have h := congrArg (fun l : List F14.Step => l[u]?) h2
    simpa only [List.getElem?_map] using h
  have g7 : x.trace.seam = x'.trace.seam := by
    funext u H; unfold SegmentTrace.seam; rw [g6, g1, g2]
  have ha : (actualView e r a (x,t)).aperture = (actualView e r a (x',t)).aperture := by
    simp only [actualView, g3, g5]
  have b1 := block_congr (T := x.trace) (T' := x'.trace) (lo := (t a).toNat - outerCut e r false)
    (n := outerCut e r false - innerCut e r) (fun v h3 h4 => hb v (Or.inl ⟨h3,h4⟩))
    (-(outerCut e r false : ℤ))
  have b2 := block_congr (T := x.trace) (T' := x'.trace) (lo := (t a).toNat + innerCut e r)
    (n := outerCut e r true - innerCut e r) (fun v h3 h4 => hb v (Or.inr ⟨h3,h4⟩)) (innerCut e r)
  have ht : (actualView e r a (x,t)).trace = x.trace := rfl
  have ht' : (actualView e r a (x',t)).trace = x'.trace := rfl
  have hB : (actualView e r a (x,t)).base = (t a).toNat := rfl
  have hB' : (actualView e r a (x',t)).base = (t a).toNat := rfl
  unfold mainContents theRecord passageRecord
  simp only [PassageView.label, ht, ht', hB, hB', ha, g3, g4, g7, b1, b2]

/-! ### Congruence of the factors -/

lemma steps_of_others {z z' : FiniteBalancedSample} {u v : ℕ} (h : others u z = others u z')
    (huv : v ≠ u) : (balancedTrace z.code).steps[v]? = (balancedTrace z'.code).steps[v]? := by
  have h1 : (balancedTrace z.code).steps.eraseIdx u = (balancedTrace z'.code).steps.eraseIdx u :=
    congrArg Prod.snd h
  rcases lt_or_gt_of_ne huv with hv | hv
  · rw [← List.getElem?_eraseIdx_of_lt hv, h1, List.getElem?_eraseIdx_of_lt hv]
  · obtain ⟨m,rfl⟩ : ∃ m, v = m+1 := ⟨v-1, by omega⟩
    rw [← List.getElem?_eraseIdx_of_ge (by omega : u ≤ m), h1,
      List.getElem?_eraseIdx_of_ge (by omega : u ≤ m)]

lemma good_congr (hh : e.hasHelper = true) (hcut : helperInner e r ≤ helperOuterCut e r)
    (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word)
    (hb : ∀ v, InBlock e r (t a).toNat v → x.trace.steps[v]? = x'.trace.steps[v]?)
    (he : ∀ i ≤ e.prescription, P587.earlier x t (theAperture e r t a x.trace).step i =
      P587.earlier x' t (theAperture e r t a x.trace).step i) (hG : Good e r P t a x) :
    Good e r P t a x' ∧ mainContents (theRecord e r P t a x) = mainContents (theRecord e r P t a x') ∧
      helperPart (theRecord e r P t a x) = helperPart (theRecord e r P t a x') := by
  obtain ⟨q,hq,hl,hbase,hoff⟩ := hG
  obtain ⟨q',hq',h1,h2,h3⟩ := charge_congr hp hw (fun i hi => he i hi.le) hq
  have hword : P587.runWord q'.run = P587.runWord q.run := by
    have h4 := he _ le_rfl
    obtain ⟨hA,-,-,-,-,h5⟩ := charge_facts hq
    obtain ⟨-,-,-,-,-,h6⟩ := charge_facts hq'
    rw [← hA] at h4
    rw [h1] at h6
    unfold P587.earlier at h4
    rw [h5, h6] at h4
    exact (Option.some.inj h4).symm
  have hlen : q'.run.trace.steps.length = q.run.trace.steps.length := by
    have := congrArg List.length hword
    simpa [P587.runWord] using this
  have hH : helperPart (theRecord e r P t a x) = helperPart (theRecord e r P t a x') := by
    rw [helper_read hh hcut hq hl (y := seq ((P587.runWord q.run).map forgetStep)) fun _ _ => rfl,
      helper_read hh hcut hq' (hlen ▸ hl) (y := seq ((P587.runWord q.run).map forgetStep))
        fun _ _ => by rw [hword]]
    congr 1
    funext b
    rw [anchor_congr hp hw h1 h2 h3]
  refine ⟨⟨q',hq',hlen ▸ hl,hbase,fun b => ?_⟩,main_congr hp hw hb,hH⟩
  have : (theRecord e r P t a x').helperOffsets = (theRecord e r P t a x).helperOffsets :=
    (congrArg HelperPart.offsets hH).symm
  rw [this]; exact hoff b

lemma Y_congr (hh : e.hasHelper = true) (hcut : helperInner e r ≤ helperOuterCut e r)
    (h : MainContents → HelperPart → ℝ≥0∞)
    (hp : x.main.1 = x'.main.1) (hw : x.main.word = x'.main.word)
    (hb : ∀ v, InBlock e r (t a).toNat v → x.trace.steps[v]? = x'.trace.steps[v]?)
    (he : ∀ i ≤ e.prescription, P587.earlier x t (theAperture e r t a x.trace).step i =
      P587.earlier x' t (theAperture e r t a x.trace).step i) :
    Y e r P t a h x = Y e r P t a h x' := by
  unfold Y
  by_cases hG : Good e r P t a x
  · obtain ⟨h1,h2,h3⟩ := good_congr hh hcut hp hw hb he hG
    rw [ite_eq_left hG, ite_eq_left h1, h2, h3]
  · by_cases hG' : Good e r P t a x'
    · refine absurd (good_congr hh hcut hp.symm hw.symm (fun v hv => (hb v hv).symm)
        (fun i hi => ?_) hG').1 hG
      rw [← theAperture_congr hp hw]; exact (he i hi).symm
    · rw [ite_eq_right hG, ite_eq_right hG']

/-! ### The place of the aperture -/

lemma aperture_far {T : SegmentTrace} (hb : outerCut e r false ≤ (t a).toNat)
    (hc : innerCut e r ≤ outerCut e r true)
    (h1 : (theAperture e r t a T).kind ≠ .none) (h2 : (theAperture e r t a T).kind ≠ .initialWall) :
    (e.half.forward = false ∧ (theAperture e r t a T).step < T.steps.length ∧
      ∀ v ≤ (theAperture e r t a T).step, ¬ InBlock e r (t a).toNat v) ∨
    (e.half.forward = true ∧ ∀ v ≥ (theAperture e r t a T).step, ¬ InBlock e r (t a).toNat v) := by
  unfold theAperture at *
  cases hf : e.half.forward with
  | false =>
    refine Or.inl ⟨rfl, ?_⟩
    simp only [hf, Bool.not_false, Bool.false_eq_true, ite_false] at h1 h2 ⊢
    unfold SegmentTrace.aperture at h1 h2 ⊢
    simp only [ite_true] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with g1 g2
    · exact absurd rfl h1
    · rw [not_or, not_lt] at g1
      have h3 := Finset.max'_mem _ g2
      have h4 := Finset.mem_range.1 (Finset.mem_filter.1 h3).1
      refine ⟨by dsimp only; omega, fun v hv => ?_⟩
      dsimp only at hv
      unfold InBlock; omega
    · exact absurd rfl h2
  | true =>
    refine Or.inr ⟨rfl, ?_⟩
    simp only [hf, Bool.not_true, ite_true] at h1 h2 ⊢
    unfold SegmentTrace.aperture at h1 h2 ⊢
    simp only [Bool.false_eq_true, ite_false] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with g1 g2
    · exact absurd rfl h1
    · rw [not_or, not_lt] at g1
      have h3 := Finset.min'_mem _ g2
      have h4 := Finset.mem_Ioc.1 (Finset.mem_filter.1 h3).1
      intro v hv
      dsimp only at hv
      unfold InBlock; omega
    · rw [not_or, not_lt] at g1
      intro v hv
      dsimp only at hv
      unfold InBlock; omega

end CriticalFK.P1400
