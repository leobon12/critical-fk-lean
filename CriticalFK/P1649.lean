import CriticalFK.P1649Rings
import CriticalFK.P1649Slice
import CriticalFK.P965Plan
import CriticalFK.P965Assembly
import CriticalFK.P1648
import CriticalFK.P1681

/-! P1649: **the places of the ends of the interfaces settle** (`P965.Gap8`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open I01 S08 P965 P873 P872 P865 P1514 P1374

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}
local notation "XX" => fun j => p.finite j ω

/-- **Every interface is good.** -/
theorem Env.port (E : Env p ω m h) (i : ℕ) (b : Bool) (k : ℕ) : Good XX p.scale h m (Names p ω h m) (lab p ω h m i b k) := by
  cases hi : (mosaicRequests h)[i]? with
  | none => exact Good.nil.congr (.of_forall fun j => lab_read i b k j hi)
  | some r =>
    cases b
    · cases r with
      | fresh a => exact Good.nil.congr (.of_forall fun j => by rw [lab, P1647.interface_eq _ _ hi]; rfl)
      | central a b => exact Good.nil.congr (.of_forall fun j => by rw [lab, P1647.interface_eq _ _ hi]; rfl)
      | sweep n t u => exact E.sweep hi false k
      | terminal n t => exact E.terminal hi k
      | bridge n ε => exact E.jump_in hi rfl k
      | face n ε => exact E.jump_in hi rfl k
      | chunk n ε t u => exact E.jump_in hi rfl k
    · have quiet : r.isSweep = false → r.isChunk = false → Good XX p.scale h m (Names p ω h m) (lab p ω h m i true k) := fun h1 h2 =>
        Good.nil.congr (.of_forall fun j => by
          rw [lab, quiet_port fun r' hr' => by cases hi.symm.trans hr'; exact ⟨h1, h2⟩]; rfl)
      have ring : isRing r = true → Good XX p.scale h m (Names p ω h m) (lab p ω h m i true k) := fun hr => by
        rcases k with - | - | k
        · exact E.outer hi hr
        · exact E.inner hi hr
        · refine Good.nil.congr ((E.late.legal.at hi).mono fun j hv => ?_)
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ := P1648.face_read hi hr hv
          rw [lab, h1]; rfl
      cases r with
      | fresh a => exact quiet rfl rfl
      | central a b => exact E.central hi k
      | sweep n t u => exact E.sweep hi true k
      | terminal n t => exact quiet rfl rfl
      | bridge n ε => exact quiet rfl rfl
      | face n ε => exact ring rfl
      | chunk n ε t u => exact ring rfl

/-- **All places settle at a late sample.** -/
theorem Env.places (E : Env p ω m h) (r q : ℕ) (last : Bool) :
    Fixed fun j => place (portLabels (p.finite j ω) (p.scale j) h m) r q last := by
  have G : ∀ r : ℕ, Good XX p.scale h m (Names p ω h m) fun j => (portLabels (p.finite j ω) (p.scale j) h m)[r]?.getD [] := fun r => by
    cases hr : (chartPorts h true ++ chartPorts h false)[r]? with
    | none => exact Good.nil.congr (.of_forall fun j => by simp only [portLabels, List.getElem?_map, hr]; rfl)
    | some a => exact (E.port a.1 a.2.1 a.2.2).congr (.of_forall fun j => by simp only [portLabels, List.getElem?_map, hr]; rfl)
  have val : ∀ s : ℕ × Bool, (∀ᶠ j in atTop, Has (portLabels (p.finite j ω) (p.scale j) h m) s) →
      ∃ v, Tame XX p.scale h m (Names p ω h m) v ∧ ∀ᶠ j in atTop, valueOf (portLabels (p.finite j ω) (p.scale j) h m) s = v j := fun s hs => by
    rcases (G s.1).ends s.2 with e | ⟨v, h1, e⟩
    · obtain ⟨j, h1, h2⟩ := (hs.and e).exists
      simp [Has, h2] at h1
    · exact ⟨v, h1, e.mono fun j e => by rw [valueOf, e]; rfl⟩
  refine place_fixed (n := (chartPorts h true ++ chartPorts h false).length) (fun j => by simp only [portLabels, List.length_map]) (G r).nodup (fun s _ => ?_)
    (fun s _ hs => ?_) (fun s t _ _ hs ht => ?_) q last
  · rcases (G s.1).ends s.2 with e | ⟨v, -, e⟩
    · exact .inr (e.mono fun j e => by simp [Has, e])
    · exact .inl (e.mono fun j e => by simp [Has, e])
  · obtain ⟨v, h1, e⟩ := val s hs
    exact ((G r).mem v h1).congr (e.mono fun j e => by rw [e])
  · obtain ⟨v, h1, e⟩ := val s hs
    obtain ⟨v', h1', e'⟩ := val t ht
    exact ((G r).ord v v' h1 h1').congr ((e.and e').mono fun j e => by rw [e.1, e.2])

/-- **`P965.Gap8`.** The premises on marked places are not needed. -/
theorem Gap8_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P965.Gap8 := fun _ _ Ω _ p hp hm h => by
  filter_upwards [env_ae h1 h3 (P1681.Gap8_of h1 h3 (P1648.tame_false h1 h3)) (P1648.tops_fixed h1 h3) hp hm h] with z hz hA r q last
  exact (hz hA).places r q last

end CriticalFK.P1649
#print axioms CriticalFK.P1649.Gap8_of
