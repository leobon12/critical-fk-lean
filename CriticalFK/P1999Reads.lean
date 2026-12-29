import CriticalFK.P962Fan
import CriticalFK.P1948Defs

/-! P1999: the reading Ψ is Borel. In a fixed finite map each query names finitely many pieces, and a piece is read from countably many
values of the tape (`P962.Disc`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1999
open I01 P1948 P962 P1768

/-- A function which factors, as a set map, through a reader with countably many values. -/
theorem factor {Ω C B : Type*} [MeasurableSpace Ω] [Countable C] [MeasurableSpace B] {δ : Ω → C} (hδ : Disc δ) {F : Ω → B}
    (h : ∀ u v, δ u = δ v → F u = F v) : Measurable F := by
  intro S _
  have := hδ.set fun c => ∃ v, δ v = c ∧ F v ∈ S
  convert this using 1
  ext u
  exact ⟨fun hu => ⟨u, rfl, hu⟩, fun ⟨v, hv, h1⟩ => by rw [mem_preimage, h u v hv.symm]; exact h1⟩

variable {k : ℕ} (y : ST1.Sample (ST4.size k))

/-- What a window needs of one caller. -/
abbrev Data (y : ST1.Sample (ST4.size k)) := (Option ℕ × List (PeelEvent (ST1.representative y.1))) ×
  (List (FanCaller (ST1.representative y.1)) × List (FanCaller (ST1.representative y.1)))

def dataOf (u : Seeds) (d : FanCaller (ST1.representative y.1)) : Data y :=
  ((d.target (y,u), callerTrace (y,u) d), (callerChildren (y,u) d, (callerTrace (y,u) d).map (detachedCaller (y,u) d)))

theorem dataOf_disc (d : FanCaller (ST1.representative y.1)) : Disc (C := Data y) (fun u => dataOf y u d) := by
  have hm : Disc (C := List (FanCaller (ST1.representative y.1)))
      (fun u : Seeds => (callerTrace (y,u) d).map (detachedCaller (y,u) d)) :=
    (trace_disc y d).bind (D := List (FanCaller (ST1.representative y.1)))
      (g := fun l (u : Seeds) => l.map (detachedCaller (y,u) d)) fun l => Disc.list_map (detached_disc y d) l
  exact ((target_disc y d).comp₂ (trace_disc y d) Prod.mk).comp₂ ((children_disc y d).comp₂ hm Prod.mk) Prod.mk

/-- What a query needs of one address. -/
def pieceData (c : FanCaller (ST1.representative y.1)) (a : List ℕ) (u : Seeds) : Option (FanCaller (ST1.representative y.1) × Data y) :=
  (descendCaller (y,u) c a).map fun d => (d, dataOf y u d)

theorem pieceData_disc (c : FanCaller (ST1.representative y.1)) (a : List ℕ) : Disc (pieceData y c a) := by
  refine (descend_disc y c a).bind (D := Option (FanCaller (ST1.representative y.1) × Data y))
    (g := fun o (u : Seeds) => o.map fun d => (d, dataOf y u d)) fun o => ?_
  cases o with
  | none => exact Disc.const _
  | some d => exact (dataOf_disc y d).comp fun e => some (d, e)

variable {y} {u v : Seeds} {c d : FanCaller (ST1.representative y.1)}

theorem out_data (h : dataOf y u d = dataOf y v d) (i l : ℕ) : Out (y,u) d i l ↔ Out (y,v) d i l := by
  have key : ∀ w : Seeds, Out (y,w) d i l ↔ ∃ e, (dataOf y w d).2.2[l]? = some e ∧ (dataOf y w d).2.1[i]? = some e := fun w => by
    unfold Out dataOf
    simp only [List.getElem?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨e, h1, h2⟩; exact ⟨_, ⟨e, h1, rfl⟩, h2⟩
    · rintro ⟨_, ⟨e, h1, rfl⟩, h2⟩; exact ⟨e, h1, h2⟩
  rw [key, key, h]

theorem past_data (h : dataOf y u d = dataOf y v d) (i : Option ℕ) (l : ℕ) : Past (y,u) d i l ↔ Past (y,v) d i l := by
  simp only [Past, out_data h]
theorem ahead_data (h : dataOf y u d = dataOf y v d) (i : Option ℕ) (l : ℕ) : Ahead (y,u) d i l ↔ Ahead (y,v) d i l := by
  simp only [Ahead, out_data h]

theorem window_data (h : dataOf y u d = dataOf y v d) (i i' : Option ℕ) : windowCell (y,u) d i i' = windowCell (y,v) d i i' := by
  have h1 : d.target (y,u) = d.target (y,v) := congrArg (fun e => e.1.1) h
  have h2 : callerTrace (y,u) d = callerTrace (y,v) d := congrArg (fun e => e.1.2) h
  have h3 : P872.start (y,u) d = P872.start (y,v) d := by unfold P872.start; rw [h1]
  have h4 : lastDisk (y,u) d = lastDisk (y,v) d := by unfold lastDisk; rw [h2]
  unfold windowCell
  simp only [past_data h, ahead_data h, h2, h3, h4]
  rfl

theorem piece_cases (w : List ℕ) (h : pieceData y c w u = pieceData y c w v) :
    (descendCaller (y,u) c w = none ∧ descendCaller (y,v) c w = none) ∨
      ∃ d, descendCaller (y,u) c w = some d ∧ descendCaller (y,v) c w = some d ∧ dataOf y u d = dataOf y v d := by
  unfold pieceData at h
  cases h1 : descendCaller (y,u) c w <;> cases h2 : descendCaller (y,v) c w <;> rw [h1, h2] at h
  · exact .inl ⟨rfl, rfl⟩
  · cases h
  · cases h
  · obtain ⟨h3, h4⟩ := Prod.mk.inj (Option.some.inj h)
    subst h3
    exact .inr ⟨_, rfl, rfl, h4⟩

theorem cell_data (w : Piece) (h : pieceData y c w.1 u = pieceData y c w.1 v) : pieceCell (y,u) c w = pieceCell (y,v) c w := by
  obtain ⟨a, b⟩ := w
  rcases piece_cases a h with ⟨h1, h2⟩ | ⟨d, h1, h2, h3⟩
  · simp only [pieceCell, h1, h2]
  · cases b with
    | none => simp only [pieceCell, h1, h2]
    | some b => simp only [pieceCell, h1, h2]; exact window_data h3 _ _

theorem member_data (w : Piece) (n : ℕ) (h : pieceData y c w.1 u = pieceData y c w.1 v) : Member (y,u) c w n ↔ Member (y,v) c w n := by
  obtain ⟨a, b⟩ := w
  cases b with
  | none => exact Iff.rfl
  | some b =>
    rcases piece_cases a h with ⟨h1, h2⟩ | ⟨d, h1, h2, h3⟩
    · simp only [Member, h1, h2]
      exact ⟨fun ⟨_, h, _⟩ => (Option.some_ne_none _ h.symm).elim, fun ⟨_, h, _⟩ => (Option.some_ne_none _ h.symm).elim⟩
    · simp only [Member, h1, h2, Option.some.injEq, exists_eq_left', out_data h3, past_data h3, ahead_data h3]

/-- The addresses which a query names. -/
def named : Query → List (List ℕ)
  | .inl (w,_) => [w.1]
  | .inr (.inl C) => C.1.map (·.1.1)
  | .inr (.inr ((C,_,_),_,_,_)) => C.1.map (·.1.1)

theorem list_data {l : List (List ℕ)} (h : l.map (fun a => pieceData y c a u) = l.map fun a => pieceData y c a v) :
    ∀ a ∈ l, pieceData y c a u = pieceData y c a v := List.map_inj_left.1 h

theorem fits_data (C : Code) (h : ∀ a ∈ C.1.map (·.1.1), pieceData y c a u = pieceData y c a v) : Fits (y,u) c C = Fits (y,v) c C := by
  funext p z
  refine propext (forall₂_congr fun w hw => ?_)
  rw [cell_data w.1 (h _ (List.mem_map_of_mem hw))]
  rfl

theorem covers_data (C : Code) (h : ∀ a ∈ C.1.map (·.1.1), pieceData y c a u = pieceData y c a v) : Covers (y,u) c C ↔ Covers (y,v) c C := by
  refine forall₂_congr fun t _ => exists_congr fun w => and_congr_right fun hw => ?_
  rw [cell_data w.1 (h _ (List.mem_map_of_mem hw))]
  rfl

theorem answer_data (T : (ℕ → ℝ) × (ℕ → ℝ)) (q : Query)
    (h : (named q).map (fun a => pieceData y c a u) = (named q).map fun a => pieceData y c a v) : answer (y,u) c T q = answer (y,v) c T q := by
  have h := list_data h
  match q with
  | .inl (w,n) =>
    have := member_data w n (h _ (by simp [named]))
    simp only [answer, this]
  | .inr (.inl C) =>
    have := covers_data C h
    simp only [answer, this]
  | .inr (.inr ((C,q,r),b,l,false)) =>
    have hF := fits_data C h
    have hS : ∀ p, Shows (y,u) c C q r p ↔ Shows (y,v) c C q r p := fun p => by unfold Shows; rw [hF]; rfl
    have hE : ∀ A a, EndAt (y,u) c C A a ↔ EndAt (y,v) c C A a := fun A a => by unfold EndAt; rw [hF]; rfl
    have hP : ∀ p m A B, Separates (y,u) c C p m A B ↔ Separates (y,v) c C p m A B := fun p m A B => by
      unfold Separates; simp only [hE]; rfl
    change walkCost (y,u) c C q r _ _ = walkCost (y,v) c C q r _ _
    unfold walkCost
    simp only [hS, hP]
    rfl
  | .inr (.inr ((C,q,r),b,l,true)) =>
    have hF := fits_data C h
    have hS : ∀ p, Shows (y,u) c C q r p ↔ Shows (y,v) c C q r p := fun p => by unfold Shows; rw [hF]; rfl
    change curveCost (y,u) c C q r _ = curveCost (y,v) c C q r _
    unfold curveCost
    simp only [hS]

theorem answer_measurable (y : ST1.Sample (ST4.size k)) (c : FanCaller (ST1.representative y.1)) (T : (ℕ → ℝ) × (ℕ → ℝ)) (q : Query) :
    Measurable fun u : Seeds => answer (y,u) c T q :=
  factor (δ := fun u => (named q).map fun a => pieceData y c a u) (Disc.list_map (pieceData_disc y c) _) fun _ _ h => answer_data T q h

theorem psi_measurable (T : (ℕ → ℝ) × (ℕ → ℝ)) : Measurable (Psi T) := by
  have : Countable S13.TaggedDisk := inferInstanceAs (Countable (Σ p : ℕ, S03.Disk p))
  refine measurable_from_prod_countable_right fun D => measurable_pi_iff.2 fun n => ?_
  unfold Psi
  dsimp only
  cases joinedDisk D.2 with
  | none => exact measurable_const
  | some J =>
    dsimp only
    unfold reading
    cases Encodable.decode (α := Query) n with
    | none => exact measurable_const
    | some q =>
      exact (fresh_disc J.sample J.interior true).read (g := fun c u => answer (J.sample,u) c T q) fun c => answer_measurable J.sample c T q
end CriticalFK.P1999
