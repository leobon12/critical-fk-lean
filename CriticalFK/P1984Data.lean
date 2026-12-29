import CriticalFK.P1984Mend
import CriticalFK.P1984Good
import CriticalFK.P1984Born

/-! P1984: the runs, steps and last disks of the map y, written from x and from the prescribed nuisance data n. -/
noncomputable section
open Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item sl sw sR cR c_spec s_spec termDisk InSweep ringAt ringCentral slice_runs)
open P1751 (NPart npMass npart FreeTerminal terminalAt)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {n : NPart c}

/-- What positive mass says on the nuisance data. -/
structure Fits (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : NPart c) : Prop where
  sweep0 : ∀ i, c.sweepRetained i.val → n.1 i = []
  sweep : ∀ i, ¬ c.sweepRetained i.val → (n.1 i).length = (actualSweep x P c.key.requests m i.val).length ∧
    ∀ (t : ℕ) (z : StepDecoration) (e : S08.RawMove × StepDecoration), (n.1 i)[t]? = some z → (actualSweep x P c.key.requests m i.val)[t]? = some e →
      S08.forgetStep z.1 = e.1 ∧ S08.markedWeight z.1 ≠ 0 ∧ z.2.1 = z.1.child
  chunk0 : ∀ j, c.chunkRetained j → n.2.1 j = []
  chunk : ∀ j : Fin c.key.schema.chunks, ¬ c.chunkRetained j → (n.2.1 j).length = (actualChunkRuns x P c.key.requests m j).length ∧
    (n.2.1 j).sum = (actualChunkRuns x P c.key.requests m j).sum
  term0 : ∀ i, ¬ FreeTerminal c i.val → n.2.2 i = none
  term : ∀ i, FreeTerminal c i.val → ∃ D D', n.2.2 i = some D ∧ terminalAt c P m x i.val = some D' ∧ D.1 = D'.1

theorem atom_ne {d : Option ℕ} {D : S13.TaggedDisk} (h : S13.terminalAtomMass d D ≠ 0) : d = some D.1 := by
  by_contra h'; exact h (by unfold S13.terminalAtomMass; rw [ite_eq_right h'])

theorem decoration_ne {a : S08.RawMove} {z : StepDecoration} (h : stepDecorationMass a z ≠ 0) :
    S08.forgetStep z.1 = a ∧ S08.markedWeight z.1 ≠ 0 ∧ z.2.1 = z.1.child := by
  unfold stepDecorationMass at h
  split_ifs at h with h1
  · refine ⟨h1, fun h2 => h (by rw [h2]; simp), ?_⟩
    exact (Option.some.inj (atom_ne (right_ne_zero_of_mul h))).symm
  · exact absurd rfl h

theorem word_ne {w : List S08.RawMove} {l : List StepDecoration} (h : P1751.decorationLaw w l ≠ 0) : l.length = w.length ∧
    ∀ (t : ℕ) (z : StepDecoration) (a : S08.RawMove), l[t]? = some z → w[t]? = some a → S08.forgetStep z.1 = a ∧ S08.markedWeight z.1 ≠ 0 ∧ z.2.1 = z.1.child := by
  unfold P1751.decorationLaw at h
  split_ifs at h with h1
  · refine ⟨h1, fun t z a hz ha => decoration_ne fun h2 => h (List.prod_eq_zero ?_)⟩
    refine List.mem_map.2 ⟨(a, z), List.mem_of_getElem? (i := t) ?_, h2⟩
    rw [List.getElem?_zip_eq_some]; exact ⟨ha, hz⟩
  · exact absurd rfl h

theorem runs_ne {head : Prop} {N s : ℕ} {l : List ℕ} (h : P1751.runsLaw head N s l ≠ 0) : l.length = N ∧ l.sum = s := by
  unfold P1751.runsLaw at h
  split_ifs at h with h1 <;> first | exact h1 | exact absurd rfl h

theorem fits_of (h : npMass c P m x n ≠ 0) : Fits c P m x n := by
  unfold P1751.npMass at h
  obtain ⟨h1, h3⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h1
  have h1 := fun i => Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ _)
  have h2 := fun i => Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ _)
  have h3 := fun i => Finset.prod_ne_zero_iff.1 h3 i (Finset.mem_univ _)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, fun j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := h1 i; rw [ite_eq_left hi] at this; by_contra h'; exact this (ite_eq_right h')
  · have := h1 i; rw [ite_eq_right hi] at this
    obtain ⟨g1, g2⟩ := word_ne this
    exact ⟨by rw [g1, List.length_map], fun t z e hz he => g2 t z e.1 hz (by rw [List.getElem?_map, he]; rfl)⟩
  · have := h2 j; rw [ite_eq_left hj] at this; by_contra h'; exact this (ite_eq_right h')
  · have := h2 j; rw [ite_eq_right hj] at this; exact runs_ne this
  · have := h3 i; rw [ite_eq_right hi] at this; by_contra h'; exact this (ite_eq_right h')
  · have := h3 i; rw [ite_eq_left hi] at this
    cases hn : n.2.2 i with
    | none => rw [hn] at this; exact absurd rfl this
    | some D =>
      rw [hn] at this
      have h4 := atom_ne this
      cases ht : terminalAt c P m x i.val with
      | none => rw [ht] at h4; cases h4
      | some D' => rw [ht] at h4; exact ⟨D, D', rfl, rfl, (Option.some.inj h4).symm⟩

/-- The runs of the slice j in y. -/
def part (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : NPart c) (j : Fin c.key.schema.chunks) : List ℕ :=
  if c.chunkRetained j then actualChunkRuns x P c.key.requests m j else n.2.1 j

/-- A ring of x whose slices J get new runs. -/
def ringNew (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : NPart c) (J : Finset (Fin c.key.schema.chunks)) (r : List ℕ) : List ℕ :=
  mend J (fun j => (sl c x P m j).outerStart) (fun j => (sl c x P m j).outerStop) (part c P m x n) r

def stepNew (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : NPart c) (a : S12.Address) (t : ℕ) : F14.Step → F14.Step
  | .face s r => .face s (ringNew c P m x n (ringAt c x P m a t) r)
  | s => s

/-- The prescribed disk of a terminal, or the one of x. -/
def diskNew (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : NPart c) (q : ℕ) : Filling :=
  if h : FreeTerminal c q ∧ q < (P1751.requests c).length then (n.2.2 ⟨q, h.2⟩).getD ⟨0, pointDisk⟩ else termDisk c x P m q

/-- The last disk of the caller a. -/
def restNew (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : NPart c) (a : S12.Address) : Filling :=
  if h : ∃ q t, (rq c)[q]? = some (.terminal a t) then diskNew c P m x n h.choose else ⟨0, pointDisk⟩

/-- The step t of the caller a in x, and in y. -/
def itemOld (x : PalmSample) (a : S12.Address) (t : ℕ) : Item := (((mosaicTrace x a)[t]?).map P1598.evItem).getD (.bridge .left 0, ⟨0, pointDisk⟩)

def itemNew (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : NPart c) (a : S12.Address) (t : ℕ) : Item :=
  if h : ∃ i, InSweep c x P m a t i then
    if c.sweepRetained h.choose.val then itemOld x a t else ((n.1 h.choose)[t - (sw c x P m h.choose).first]?).getD (itemOld x a t)
  else (stepNew c P m x n a t (itemOld x a t).1,
    if h : ∃ b ∈ callers c, Kept c x b ∧ b.dropLast = a ∧ childStep x b = some t then restNew c P m x n h.choose else (itemOld x a t).2)

abbrev centralNew (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : NPart c) : List ℕ :=
  ringNew c P m x n (ringCentral c) (P1302.centralRuns x)

theorem part_ok (G : P1921.St c P m x) (F : Fits c P m x n) (j : Fin c.key.schema.chunks) :
    (part c P m x n j).length = (actualChunkRuns x P c.key.requests m j).length ∧ (part c P m x n j).sum = (actualChunkRuns x P c.key.requests m j).sum := by
  unfold part
  split_ifs with h
  · exact ⟨rfl, rfl⟩
  · exact F.chunk j h

/-- A ring which the slices tile. -/
theorem ring_ok (G : P1921.St c P m x) (F : Fits c P m x n) {J : Finset (Fin c.key.schema.chunks)} {r : List ℕ} (T : P1921.Tiles c x P m J r) :
    (ringNew c P m x n J r).length = r.length ∧ (ringNew c P m x n J r).sum = r.sum ∧ ∀ j ∈ J,
      P1598.cut (ringNew c P m x n J r) (sl c x P m j).outerStart (sl c x P m j).outerStop = part c P m x n j ∧
      ((ringNew c P m x n J r).take (sl c x P m j).outerStart).sum = (r.take (sl c x P m j).outerStart).sum ∧
      ((ringNew c P m x n J r).take (sl c x P m j).outerStop).sum = (r.take (sl c x P m j).outerStop).sum := by
  have h1 : ∀ j ∈ J, (sl c x P m j).outerStop ≤ r.length := fun j hj => by
    have := (slice_runs G.real.1 j).2.2; rwa [T.word j hj] at this
  obtain ⟨g1, g2⟩ := mend_spec (V := part c P m x n) (fun j _ => (slice_runs G.real.1 j).2.1) h1 T.sep T.cover fun j hj => by
    rw [(part_ok G F j).1, (part_ok G F j).2, (slice_runs G.real.1 j).1, T.word j hj, P1598.cut_length (h1 j hj)]
    exact ⟨rfl, rfl⟩
  exact ⟨mend_length, g1, g2⟩

theorem central_ok (G : P1921.St c P m x) (F : Fits c P m x n) : (centralNew c P m x n).length = palmBlue x ∧
    (centralNew c P m x n).sum = (P1302.centralRuns x).sum := by
  obtain ⟨g1, g2, -⟩ := ring_ok G F G.central_tiles
  exact ⟨g1.trans (P1598.central_length x), g2⟩

/-- A ring at a step of a caller. -/
theorem face_ok (G : P1921.St c P m x) (F : Fits c P m x n) {t : ℕ} {e} (he : (mosaicTrace x a)[t]? = some e) {s r} (hs : e.step = .face s r) :
    (ringNew c P m x n (ringAt c x P m a t) r).length = r.length ∧ (ringNew c P m x n (ringAt c x P m a t) r).sum = r.sum := by
  by_cases h : ∃ j, j ∈ ringAt c x P m a t
  · obtain ⟨j, hj⟩ := h
    obtain ⟨e', s', r', h1, h2, T⟩ := G.face_tiles hj
    cases he.symm.trans h1
    cases hs.symm.trans h2
    obtain ⟨g1, g2, -⟩ := ring_ok G F T
    exact ⟨g1, g2⟩
  · unfold ringNew
    rw [mend_empty fun j hj => h ⟨j, hj⟩]
    exact ⟨rfl, rfl⟩

theorem step_ok (G : P1921.St c P m x) (F : Fits c P m x n) {t : ℕ} {e} (he : (mosaicTrace x a)[t]? = some e) :
    Alike e.step (stepNew c P m x n a t e.step) ∧ (stepNew c P m x n a t e.step).child = e.step.child := by
  cases hs : e.step with
  | bridge s j => exact ⟨.inl ⟨s, j, rfl, rfl⟩, rfl⟩
  | face s r =>
    obtain ⟨g1, g2⟩ := face_ok G F he hs
    exact ⟨.inr ⟨s, r, _, rfl, rfl, g1⟩, g2⟩

end CriticalFK.P1984
