import CriticalFK.P1022Outline
import CriticalFK.P38PointBranch
import CriticalFK.P38ConformalRadius

/-! Each branch is stopped using only its own hierarchy. One extra layer
after crossing the conformal-radius scale permits a uniform outer-radius
bound, even when the crossing cell has a long thin part. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1022
open S10 P801 P38

def radiusStop (a : ℝ) (U : Window) (c : ℝ) (h : Fld U) : ℕ :=
  if H : ∃ j, conformalRadius (pointState U c h 0 j).1 0 ≤ a then Nat.find H else 0

def stoppedAddress (a : ℝ) (U : Window) (c : ℝ) (h : Fld U) (j : ℕ) : List ℕ :=
  pointAddress U c h 0 (radiusStop a U c h + 1 + j)

def stoppedState (a : ℝ) (U : Window) (c : ℝ) (h : Fld U) (j : ℕ) : Window × ℝ :=
  nodeState U c h (stoppedAddress a U c h j)

def stoppedDomain (a : ℝ) (U : Window) (c : ℝ) (h : Fld U) (j : ℕ) : Window :=
  (stoppedState a U c h j).1

def RegularStopped (a : ℝ) (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  (∀ j, ActiveNode U c h (stoppedAddress a U c h j) ∧
    (0 : ℂ) ∈ points (stoppedDomain a U c h j)) ∧
  ∀ j, points (stoppedDomain a U c h (j + 1)) ⊂ points (stoppedDomain a U c h j)

def StoppedWalks : Prop :=
  ∀ (a : ℝ), 0 < a → ∀ (R : ℕ), a < (R : ℝ) + 1 → ∀ c : ℝ,
    ∃ w : ℕ → Fld (P203.fieldBall R) → ℤ,
      X6.FairSteps (gffLaw (P203.fieldBall R) (fun _ => c)) w ∧
      ∀ᵐ h ∂gffLaw (P203.fieldBall R) (fun _ => c),
        RegularStopped a (P203.fieldBall R) c h ∧ ∀ j,
          (stoppedState a (P203.fieldBall R) c h j).2 = c + (w j h : ℝ) * (2 * heightGap)

def StoppedInradius : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ m : ℕ, ∃ b : ℝ, 0 < b ∧
    ∀ (a : ℝ), 0 < a → ∀ (R : ℕ), a < (R : ℝ) + 1 → ∀ c : ℝ,
      (gffLaw (P203.fieldBall R) (fun _ => c))
        {h | ¬ Metric.closedBall (0 : ℂ) (a * b) ⊆
          points (stoppedDomain a (P203.fieldBall R) c h m)} ≤ ENNReal.ofReal ε

def StoppedOutradius : Prop :=
  ∀ (ε η : ℝ), 0 < ε → 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ,
    ∀ (a : ℝ), 0 < a → ∀ (R : ℕ), a < (R : ℝ) + 1 → ∀ c : ℝ,
      (gffLaw (P203.fieldBall R) (fun _ => c))
        {h | ¬ (points (stoppedDomain a (P203.fieldBall R) c h 0) ⊆
          Metric.ball (0 : ℂ) (a * C) ∧
          points (stoppedDomain a (P203.fieldBall R) c h M) ⊆
          Metric.ball (0 : ℂ) (a * η))} ≤ ENNReal.ofReal ε

theorem stoppedDomain_antitone (a : ℝ) (U : Window) (c : ℝ) (h : Fld U) :
    Antitone (stoppedDomain a U c h) := by
  intro i j hij
  exact pointState_antitone U c h 0 (Nat.add_le_add_left hij _)

theorem stopped_star {U V O : Window} {c d a shift : ℝ} {h : Fld U} {k : Fld V}
    (hh : RegularStopped a U c h) (hk : RegularStopped a V d k)
    (hstar : TreeStar (diskHierarchy U c h) (diskHierarchy V d k) O shift)
    (hU : stoppedDomain a U c h 0 ≤ O) (hV : stoppedDomain a V d k 0 ≤ O)
    (j i : ℕ) (hsub : stoppedDomain a V d k j ≤ stoppedDomain a U c h i)
    (hne : 2 * heightGap ≤
      |(stoppedState a U c h i).2 - ((stoppedState a V d k j).2 - shift)|) :
    stoppedDomain a V d k j ≤ stoppedDomain a U c h (i + 1) := by
  have hact (W : Window) (e : ℝ) (l : Fld W) (s : List ℕ) :
      (diskHierarchy W e l).active s ↔ ActiveNode W e l s := by
    simp only [Hierarchy.active, diskHierarchy, decide_eq_true_eq, s43_activeNode]
  have hwin (W : Window) (e : ℝ) (l : Fld W) (s : List ℕ) :
      nodeWindow (diskHierarchy W e l) s = (nodeState W e l s).1 := by
    simp only [nodeWindow, Hierarchy.state, diskHierarchy, s43_nodeState]
  have hht (W : Window) (e : ℝ) (l : Fld W) (s : List ℕ) :
      nodeHeight (diskHierarchy W e l) s = (nodeState W e l s).2 := by
    simp only [nodeHeight, Hierarchy.state, diskHierarchy, s43_nodeState]
  obtain ⟨v, hv, hvs⟩ := hstar (stoppedAddress a U c h i) (stoppedAddress a V d k j)
    ((hact _ _ _ _).2 (hh.1 i).1) ((hact _ _ _ _).2 (hk.1 j).1)
    (by rw [hwin]; exact (stoppedDomain_antitone a U c h (Nat.zero_le i)).trans hU)
    (by rw [hwin]; exact (stoppedDomain_antitone a V d k (Nat.zero_le j)).trans hV)
    (by simpa only [hwin, stoppedDomain, stoppedState] using hsub)
    (by simpa only [hht, stoppedState] using hne)
  simp only [hwin] at hvs
  have he : stoppedAddress a U c h (i + 1) = v :: stoppedAddress a U c h i := by
    apply point_node_unique (z := (0 : ℂ))
    · simp only [stoppedAddress, pointAddress_length, List.length_cons]
      omega
    · exact (hh.1 (i + 1)).2
    · exact hvs (hk.1 j).2
  change (nodeState V d k (stoppedAddress a V d k j)).1 ≤
    (nodeState U c h (stoppedAddress a U c h (i + 1))).1
  rwa [he]

end CriticalFK.P1022
