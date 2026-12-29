import CriticalFK.P215SweepCells
import CriticalFK.P215KindCover
import CriticalFK.P215ContactStep
import CriticalFK.P215LocalGeometry

/-! Every wall meeting a live half-layer is drawn within one further step. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

section
variable {J : AuxiliaryField} (C : P211.Ctx J) {W : S10.Wall}
  (hW : Occurs (walls false J) W) {s : Side} (hs : IsJordanWindow (sideWindow W s))
  {P : S10.Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r)
  (hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V) {b : Bool}
  (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
    pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) (P211.sg b) (baseField J W s)).trace)
include C hW hs hP hNC hA

theorem sweep_full_or_cover (a : List ℕ)
    (hp : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).present = true)
    (hl : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).active = true)
    (p : Bool) :
    FullCells (walls p J) (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) ∨
    KindCover (walls p J) (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) := by
  have hc := sweep_kind_cover C hW hs hP hA a hp hl
  obtain ⟨n, he | ho⟩ := Nat.even_or_odd' a.length
  · have hk : (a.length % 2 == 0) = true := by simp [he]
    rw [hk] at hc
    cases p
    · exact Or.inl (sweep_even_fullCells C hW hs hP hA n a he hp hl)
    · exact Or.inr hc
  · have hk : (a.length % 2 == 0) = false := by simp [ho]
    rw [hk] at hc
    cases p
    · exact Or.inr hc
    · exact Or.inl (sweep_odd_fullCells C hW hs hP hNC hA n a ho hp hl)

theorem sweep_contact_drawn (ht : TerminalOff (P211.sideNode J W s))
    {a : List ℕ}
    (hp : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).present = true)
    (hl : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).active = true)
    {L : ST3.Loop} (hv : (graphAt J W s).vertex L)
    (hLF : L.trace ⊆ pt '' (P211.FF (P211.sideNode J W s)).trace)
    {z : ℂ} (hz : z ∈ points (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).domain)
    (hzH : z ∈ (P211.HL (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a)).trace)
    (hzL : pt z ∈ L.trace) :
    L.trace ⊆ pt '' drawnHalfLayers (sideWindow W s) (baseMean W s)
      (baseField J W s) (a.length + 2) := by
  obtain ⟨p, V, hV, rfl⟩ : ∃ p V, Occurs (walls p J) V ∧ L = V.loop := by
    rcases vertex_occurs hW hv with ⟨V, hV, he⟩ | ⟨V, hV, he⟩
    · exact ⟨false, V, hV, he⟩
    · exact ⟨true, V, hV, he⟩
  have hn : P211.Nice (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) :=
    C.nice false W hW s hs a hp hl
  rcases sweep_full_or_cover C hW hs hP hNC hA a hp hl p with hf | hc
  · obtain ⟨t, m, hm, he⟩ := hf V hV z hz (P211.half_sub_full hn.comp hzH) hzL
    exact fullCell_drawn_next hs.2 (fun a hp hl => C.nice false W hW s hs a hp hl)
      ht hp hl (P202.valid_of (C.val p) hV) hLF hm he hzL hzH
  · obtain ⟨X, hX, hsub, hzX⟩ := hc z hz hzH
    have he : V.loop = X.loop := by
      by_contra hne
      exact disjoint_left.mp (P202.disj_of (C.val p) hV hX hne) hzL hzX
    rw [he]
    exact hsub.trans (image_mono (drawn_contains_layer (by omega) hp hl))

end
end CriticalFK.P215
