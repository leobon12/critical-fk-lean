import CriticalFK.P951Outline

/-! P951: list surgery preserves eligible prefixes. -/
noncomputable section
namespace CriticalFK.P951
open I01 S03 S08 S48 P490 P656 P799

theorem prefix_clamp {e xs : List ℕ} {n : ℕ} (h : Prefix e xs n) :
    Prefix e xs (min n xs.length) := by
  simpa only [Nat.min_eq_left h.1] using h

theorem sidePrefix_replace {e : List ℕ} {b : SlotFrame} {n : SideLengths}
    (h : SidePrefix e b n) (s : F14.Side) (xs : List ℕ) (a : ℕ)
    (hx : Prefix e xs (min (n.get s) xs.length)) :
    SidePrefix e (b.replace s xs a) (clamp n (b.replace s xs a).lengths) := by
  cases s <;> intro t <;> cases t
  · exact hx
  · exact prefix_clamp (h .right)
  · exact prefix_clamp (h .left)
  · exact hx

theorem sidePrefix_take {e : List ℕ} {b : SlotFrame} {n : SideLengths}
    (h : SidePrefix e b n) (s : F14.Side) (m a : ℕ) :
    SidePrefix e (b.replace s ((b.sideList s).take m) a)
      (clamp n (b.replace s ((b.sideList s).take m) a).lengths) := by
  apply sidePrefix_replace h
  have hn := (h s).1
  have heq : min (n.get s) ((b.sideList s).take m).length = min (n.get s) m := by
    simp only [List.length_take]
    omega
  rw [heq]
  exact (h s).take m

theorem sidePrefix_append {e : List ℕ} {b : SlotFrame} {n : SideLengths}
    (h : SidePrefix e b n) (s : F14.Side) (xs : List ℕ) (a : ℕ)
    (hx : ∀ v ∈ xs, v ∉ e) :
    SidePrefix e (b.replace s (b.sideList s ++ xs) a)
      (clamp n (b.replace s (b.sideList s ++ xs) a).lengths) := by
  exact sidePrefix_replace h s _ a (prefix_clamp ((h s).append hx))

theorem slotPrefixes_of : SlotPrefixes := by
  intro eligible n b c inst hn hf hs
  cases inst with
  | bridge s j paired =>
    change bridgeSlots b s j paired = some c at hs
    rw [P160.bridge_eq] at hs
    split_ifs at hs with hactive hlength
    simp only [Option.bind_eq_some_iff] at hs
    obtain ⟨d, hd, a, ha, hs⟩ := hs
    split_ifs at hs with hpaired
    cases hs
    exact sidePrefix_take hn s _ _
  | face s degree replacement coincide =>
    change faceSlots b s degree replacement coincide = some c at hs
    rw [P160.face_eq] at hs
    split_ifs at hs with hactive hdegree hmono hgrow
    · simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨a, ha, hs⟩ := hs
      split_ifs at hs with htarget
      cases hs
      simpa only [List.dropLast_eq_take] using
        sidePrefix_take hn s ((b.sideList s).length - 1) a
    · simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨a, ha, hs⟩ := hs
      cases hs
      exact sidePrefix_append hn s replacement.dropLast a
        (fun v hv => hf v (List.mem_of_mem_dropLast hv))

end CriticalFK.P951

#print axioms CriticalFK.P951.slotPrefixes_of
