import CriticalFK.P2119Law
import CriticalFK.P2119Main
import CriticalFK.P1984Frames

/-! P2119: two maps whose callers make the same steps (`Pair`), and the data of the plan: another filling at one place of a code does not touch the
other places. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2119
open I01 P564
open P1302 (callers CallerCode stopStep centralRuns)

/-- A realized chart of the carrying event. -/
def Fine (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop := c.Realized x P m ∧ Typical c x

/-- The callers of x and y make the same steps up to the last step which is seen, have the same births, recorded sources and entries of the lists (`P1984.Kin`),
and the pieces of the two maps lie at the same places. Fillings are not compared. y need not be a realized chart. -/
structure Pair (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (N : ℕ) (x y : PalmSample) : Prop where
  kin : P1984.Kin c x y (stopStep c x P m) (seen c N x)
  runs : centralRuns y = centralRuns x
  coin : physicalDirection y.2.1 y.2.2 = physicalDirection x.2.1 x.2.2
  same : ∀ a ∈ callers c, ∀ t < stopStep c x P m a, ∀ e e', (mosaicTrace x a)[t]? = some e → (mosaicTrace y a)[t]? = some e' → e'.step = e.step
  stop : ∀ a ∈ callers c, stopStep c y P m a = stopStep c x P m a
  place : ∀ i r, (mosaicRequests c.key.requests)[i]? = some r →
    (readMosaicPiece y P (mosaicRequests c.key.requests) m i r).first = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).first ∧
    (readMosaicPiece y P (mosaicRequests c.key.requests) m i r).last = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).last ∧
    (readMosaicPiece y P (mosaicRequests c.key.requests) m i r).outerStart = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStart ∧
    (readMosaicPiece y P (mosaicRequests c.key.requests) m i r).outerStop = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).outerStop

/-- The data of y are those of x with the filling G in the place s of the nuisance entry number i. -/
def Exchanged (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (N : ℕ) (x y : PalmSample) (i : ℕ) (s : Site) (G : S08.Filling) : Prop :=
  site c P m x i = some s ∧ (header c P m x).2 i = some G.1 ∧ full c P m N y = put c s G (full c P m N x)

/-- Same data, or one filling exchanged. -/
def Near (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (N : ℕ) (x y : PalmSample) : Prop :=
  full c P m N y = full c P m N x ∨ ∃ i s G, Exchanged c P m N x y i s G

variable {c : FiniteChartCode} {s s' : Site} {G : S08.Filling} {D : Data}

theorem get_set_ne {t t' : Option ℕ} (h : t' ≠ t) (o : CallerCode) : getDisk t' (setDisk G t o) = getDisk t' o := by
  cases t with
  | none => cases t' with
    | none => exact absurd rfl h
    | some t' => rfl
  | some t => cases t' with
    | none => rfl
    | some t' =>
      have h : t ≠ t' := fun q => h (by rw [q])
      simp only [getDisk, setDisk]
      rw [List.getElem?_modify]
      cases o.steps[t']? <;> simp [h]

/-- The other places are not touched. -/
theorem got_put_ne (hl : D.1.1.2.length = (callers c).length) (h : s' ≠ s) : got c s' (put c s G D) = got c s' D := by
  obtain ⟨a, t⟩ := s
  obtain ⟨a', t'⟩ := s'
  unfold got nodeOf put
  dsimp only
  rw [List.getElem?_modify]
  cases hq : D.1.1.2[(callers c).idxOf a']? with
  | none => rfl
  | some q =>
    by_cases h1 : (callers c).idxOf a = (callers c).idxOf a'
    · cases q with
      | none => simp [h1]
      | some o =>
        have h3 : (callers c).idxOf a' < (callers c).length := hl ▸ (List.getElem?_eq_some_iff.1 hq).1
        have h4 : a = a' := (List.idxOf_inj (List.idxOf_lt_length_iff.1 (h1 ▸ h3))).1 h1
        have h2 : t' ≠ t := fun h2 => h (by rw [h2, h4])
        simpa [h1] using get_set_ne h2 o
    · simp [h1]

end CriticalFK.P2119
