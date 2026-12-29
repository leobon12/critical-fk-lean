import CriticalFK.P1662Chain
import CriticalFK.P951
import CriticalFK.P799Boundary

/-! P1662: the original boundary numbers on the pieces are a function of the word. New slots get the label 0. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P659 P799 F14

/-- Number (+1) of an original slot, 0 for a new one. -/
def lab (rim : List ℕ) (v : ℕ) : ℕ := if v ∈ rim then rim.idxOf v + 1 else 0

theorem lab_new {rim : List ℕ} {v : ℕ} (h : v ∉ rim) : lab rim v = 0 := by simp [lab,h]

theorem lab_eq {rim : List ℕ} {v q : ℕ} : lab rim v = q + 1 ↔ rim[q]? = some v ∧ rim.idxOf v = q := by
  unfold lab
  split_ifs with h
  · constructor
    · intro he
      obtain rfl : rim.idxOf v = q := by omega
      exact ⟨List.getElem?_idxOf h,rfl⟩
    · rintro ⟨-,rfl⟩; rfl
  · exact ⟨fun he => he.elim,fun he => absurd (List.mem_of_getElem? he.1) h⟩

/-- The step on labels. -/
def symStep (b : SlotFrame) : Step → SlotFrame
  | .bridge s j => b.replace s ((b.sideList s).take ((b.sideList s).length - j - 2))
      (((b.sideList s)[(b.sideList s).length - j - 2]?).getD 0)
  | .face s runs => if runs.length = 1 then b.replace s (b.sideList s).dropLast ((b.sideList s).getLast?.getD 0)
      else b.replace s (b.sideList s ++ List.replicate (runs.length - 2) 0) 0

def symRun : SlotFrame → List Step → SlotFrame
  | b, [] => b
  | b, a :: w => symRun (symStep b a) w

def symChild : SlotFrame → List Step → ℕ → List ℕ
  | _, [], _ => []
  | b, a :: _, 0 => match a with
    | .bridge s j => bridgeList b s j
    | .face _ _ => []
  | b, a :: w, i + 1 => symChild (symStep b a) w i

theorem frameMap_side (φ : ℕ → ℕ) (b : SlotFrame) (s : Side) :
    (frameMap φ b).sideList s = (b.sideList s).map φ := by cases s <;> rfl

theorem frameMap_replace (φ : ℕ → ℕ) (b : SlotFrame) (s : Side) (xs : List ℕ) (a : ℕ) :
    frameMap φ (b.replace s xs a) = (frameMap φ b).replace s (xs.map φ) (φ a) := by cases s <;> rfl

theorem frameMap_bridgeList (φ : ℕ → ℕ) (b : SlotFrame) (s : Side) (j : ℕ) :
    (bridgeList b s j).map φ = bridgeList (frameMap φ b) s j := by
  cases s <;> simp [bridgeList,frameMap,SlotFrame.sideList,List.map_drop,List.map_reverse]

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

theorem event_sym {u : Seeds} {z : PeelState (ST1.representative y.1)} {a : PeelEvent (ST1.representative y.1)}
    (ha : IsPeelEvent (y,u) z a) {rim : List ℕ} (ho : OldBoundary rim z.disk) :
    frameMap (lab rim) a.after.frame = symStep (frameMap (lab rim) z.frame) a.step := by
  rcases a with ⟨step,inst,C,Z⟩
  have hnew := P951.replacementFresh_of k (y,u) z _ ha rim ho
  obtain ⟨hz,hZ,hs,hl,hm⟩ := ha
  dsimp only at hs hm hnew ⊢
  cases step with
  | bridge s j =>
    cases inst with
    | face => exact absurd hm id
    | bridge s' j' paired =>
      obtain ⟨rfl,rfl,-⟩ := hm
      change bridgeSlots z.frame s j paired = some Z.frame at hs
      rw [P160.bridge_eq] at hs
      split_ifs at hs with h1 h2
      simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨d,hd,a,ha,hs⟩ := hs
      split_ifs at hs with h3
      rw [← Option.some.inj hs,frameMap_replace]
      simp only [symStep,frameMap_side,List.length_map,List.map_take,List.getElem?_map,ha,Option.map_some,
        Option.getD_some]
  | face s runs =>
    cases inst with
    | bridge => exact absurd hm id
    | face s' degree xs co =>
      obtain ⟨rfl,rfl,-,hx,-⟩ := hm
      change faceSlots z.frame s runs.length xs co = some Z.frame at hs
      rw [P160.face_eq] at hs
      split_ifs at hs with h1 h2 h3 h4
      · simp only [Option.bind_eq_some_iff] at hs
        obtain ⟨a,ha,hs⟩ := hs
        split_ifs at hs with h5
        rw [← Option.some.inj hs,frameMap_replace]
        simp only [symStep,h2,ite_true,frameMap_side,List.map_dropLast,List.getLast?_map,ha,Option.map_some,
          Option.getD_some]
      · simp only [Option.bind_eq_some_iff] at hs
        obtain ⟨a,ha,hs⟩ := hs
        have h0 (v : ℕ) (hv : v ∈ xs) : lab rim v = 0 := lab_new (hnew v (hx v hv).1 (hx v hv).2)
        rw [← Option.some.inj hs,frameMap_replace]
        simp only [symStep,ite_eq_right h2,frameMap_side,List.map_append]
        rw [h0 a (List.mem_of_getLast? ha)]
        congr 2
        rw [List.eq_replicate_iff]
        refine ⟨by simp [h4.2.1]; omega,fun v hv => ?_⟩
        obtain ⟨v',hv',rfl⟩ := List.mem_map.1 hv
        exact h0 v' (List.mem_of_mem_dropLast hv')

theorem chain_old {u : Seeds} {rim : List ℕ} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'},
    Chain y u z l z' → OldBoundary rim z.disk → OldBoundary rim z'.disk := by
  induction l with
  | nil => rintro z z' rfl h; exact h
  | cons a l ih => exact fun h ho => ih h.2 (oldBoundary_after (nextPeel_some h.1) ho)

theorem chain_sym {u : Seeds} {rim : List ℕ} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'},
    Chain y u z l z' → OldBoundary rim z.disk →
      frameMap (lab rim) z'.frame = symRun (frameMap (lab rim) z.frame) (l.map (·.step)) := by
  induction l with
  | nil => rintro z z' rfl h; rfl
  | cons a l ih =>
    intro z z' h ho
    have he := nextPeel_some h.1
    rw [List.map_cons,symRun,← event_sym he ho]
    exact ih h.2 (oldBoundary_after he ho)

theorem child_sym {u : Seeds} {rim : List ℕ} {l : List (PeelEvent (ST1.representative y.1))} : ∀ {z z'},
    Chain y u z l z' → OldBoundary rim z.disk → ∀ {i a}, l[i]? = some a → ∀ {s j}, a.step = .bridge s j →
      a.child.boundary.map (lab rim) = symChild (frameMap (lab rim) z.frame) (l.map (·.step)) i := by
  induction l with
  | nil => intro z z' h ho i a hi; simp at hi
  | cons b l ih =>
    intro z z' h ho i a hi s j hs
    have he := nextPeel_some h.1
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
      subst hi
      have hb : b.child.boundary = bridgeList z.frame s j := bridgeBoundaries_of k (y,u) z b he s j hs
      rw [hb,frameMap_bridgeList]
      simp only [List.map_cons,symChild,hs]
    | succ i =>
      rw [List.map_cons,symChild,← event_sym he ho]
      exact ih h.2 (oldBoundary_after he ho) (by simpa using hi) hs

end CriticalFK.P1662
