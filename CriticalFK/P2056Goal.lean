import CriticalFK.P2056Over
import CriticalFK.P1991Read
import CriticalFK.P1996Move

/-! P2056, part 4: **the goal of an address of w is a Borel function of r** (`goal_moved`): it is the label with the place 0 (`P1991.goalAt`), and the similarity and the unit do not change labels. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2056
open K13 (Met caller quantum Data)
open P1993 (Moved)
open P1552 (Full Visits Visited Good)
open P1553 (Finish aim)
open P560 (labelAt)
open P1991 (AtZero goalAt sourceAt perimAt leftAt)

variable {z a : ℂ} {t : ℝ} {r w : Full} {A : Visits}

theorem arc_self (ν : Measure ℂ) (x : ℂ) : K13.arc ν x x = 0 := by
  have h0 : S04.turn x x = 0 := by
    unfold S04.turn
    by_cases h : x = 0 <;> simp [h]
  have e : S04.initialArc x (S04.turn x x) = ∅ := by
    rw [h0]
    refine eq_empty_of_forall_notMem fun u hu => absurd hu.2 (not_lt.2 ?_)
    unfold S04.turn
    have hp := Real.pi_pos
    split_ifs with h
    · positivity
    · have h1 := Complex.neg_pi_lt_arg (u / x)
      have h2 : -1 ≤ (u / x).arg / (2 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
  unfold K13.arc S04.arcMeasure
  rw [e]; simp

theorem atZero_moved (ht : 0 < t) (M : Moved t z a r w) (b : S12.Address) (i : ℕ) : AtZero b i w.1.1 ↔ AtZero b i r.1.1 := by
  have hi : t⁻¹ ≠ 0 := (inv_pos.2 ht).ne'
  have e : w.1.1.1 b = (r.1.1.1 b).map id (I01.convertNode t) := by rw [M.input]; rfl
  unfold AtZero sourceAt perimAt leftAt P560.sourceOf P560.labelAt
  rw [e]
  rcases r.1.1.1 b with u | p
  · exact Iff.rfl
  · show ((p.2.2.2.2.2.2.2.1 i).elim (fun _ => 1) id < 1 ∧ Int.fract ((p.2.2.2.2.2.2.2.1 i).elim (fun _ => 1) id - p.2.2.2.1) * P598.perimOf (I01.convertNode t p) -
      P598.sideOf (I01.convertNode t p) 0 0 = 0) ↔ ((p.2.2.2.2.2.2.2.1 i).elim (fun _ => 1) id < 1 ∧ Int.fract ((p.2.2.2.2.2.2.2.1 i).elim (fun _ => 1) id - p.2.2.2.1) * P598.perimOf p -
      P598.sideOf p 0 0 = 0)
    rw [P1996.perim_unit ht, P1996.side_unit ht, mul_zero]
    refine and_congr_right fun _ => ?_
    rw [show ∀ x y : ℝ, x * (t⁻¹ * y) - t⁻¹ * P598.sideOf p 0 0 = t⁻¹ * (x * y - P598.sideOf p 0 0) from fun x y => by ring, mul_eq_zero]
    exact or_iff_right hi

theorem label_moved (M : Moved t z a r w) (b : S12.Address) (i : ℕ) : labelAt w.1.1.1 b i = labelAt r.1.1.1 b i := by
  have e : w.1.1.1 b = (r.1.1.1 b).map id (I01.convertNode t) := by rw [M.input]; rfl
  unfold P560.labelAt
  rw [e]
  rcases r.1.1.1 b with u | p <;> rfl

/-- **The goal.** -/
theorem goal_moved (ht : 0 < t) (M : Moved t z a r w) (G : Good w A) (F : Finish w A) (hl : P560.LabelFine r.1.1.1) (b : S12.Address) : goalAt b (r.1.1,r.2) = (A b).goal := by
  obtain ⟨p,hp,hs⟩ := (G.tour.2 b).1
  have hv : Visited A (A b).caller := ⟨b,rfl⟩
  have hst := F.starts b
  have hn := P1991.node_at hp
  have pos : ∀ σ, 0 < (A b).len w.2.1 σ (A b).start := fun σ => F.positive _ hv _ σ _ hst
  have lab : ∀ i, labelAt w.1.1.1 b i = (A b).label w.2.1 i := fun i => by
    unfold P560.labelAt
    rw [hn]
    show (p.2.2.2.2.2.2.2.1 i).elim _ _ = _
    rw [hs.labels i]; rfl
  set L := (A b).len w.2.1 .left (A b).start with hL
  set R := (A b).len w.2.1 .right (A b).start with hR
  have sL : P598.sideOf p 0 0 = L := by have := (hs.sides 0).1; rwa [add_zero] at this
  have sR : P598.sideOf p 1 0 = R := by have := (hs.sides 0).2; rwa [add_zero] at this
  have pL := pos .left
  have pR := pos .right
  rw [← hL] at pL
  rw [← hR] at pR
  have hP : 0 < L + R := by linarith
  have sp : (A b).spot w.2.1 (A b).goal = some L := by
    have h0 : (A b).height w.2.1 .right (A b).goal = 0 := arc_self _ _
    have h1 : (A b).height w.2.1 .right (A b).goal < sInf ((A b).len w.2.1 .right '' Iic (A b).start) :=
      F.below _ hv (A b).goal .right (A b).goal _ hst fun x hx => by
        have : P1553.height w.2 (A b).caller (A b).goal .right (A b).goal = 0 := arc_self _ _
        rw [this]
        exact F.positive _ hv _ _ _ (lt_of_le_of_lt (by exact_mod_cast hx) hst)
    unfold K13.Visit.spot
    rw [ite_eq_left h1, h0, add_zero]
  have lg : labelAt w.1.1.1 b (A b).goal = Int.fract ((A b).sourceNumber w.2.1 + L / (L + R)) := by
    rw [lab]; unfold K13.Visit.label; rw [sp]
  have e : ∀ i, AtZero b i w.1.1 ↔ labelAt w.1.1.1 b i < 1 ∧ Int.fract (labelAt w.1.1.1 b i - (A b).sourceNumber w.2.1) = L / (L + R) := fun i => by
    unfold AtZero sourceAt perimAt leftAt
    rw [hn]
    show (_ ∧ Int.fract (_ - P598.sourceOf p) * P598.perimOf p - P598.sideOf p 0 0 = 0) ↔ _
    have hsr : P598.sourceOf p = (A b).sourceNumber w.2.1 := hs.source
    rw [hsr, show P598.perimOf p = L + R by unfold P598.perimOf; rw [sL, sR], sL, eq_div_iff hP.ne', sub_eq_zero]
  have h01 : Int.fract (L / (L + R)) = L / (L + R) := Int.fract_eq_self.2 ⟨by positivity,(div_lt_one hP).2 (by linarith)⟩
  have hg : AtZero b (A b).goal w.1.1 := by
    refine (e _).2 ⟨by rw [lg]; exact Int.fract_lt_one _,?_⟩
    rw [lg, ← h01]
    refine Int.fract_eq_fract.2 ⟨-⌊(A b).sourceNumber w.2.1 + L / (L + R)⌋,?_⟩
    rw [h01]; push_cast; unfold Int.fract; ring
  have nn : ∀ i, 0 ≤ labelAt w.1.1.1 b i := fun i => by
    rw [lab]; unfold K13.Visit.label; split
    · exact zero_le_one
    · exact Int.fract_nonneg _
  have one : {i | AtZero b i r.1.1} = {(A b).goal} := by
    ext i
    rw [mem_ofPred_eq, ← atZero_moved ht M, mem_singleton_iff]
    refine ⟨fun h => ?_,fun h => h ▸ hg⟩
    obtain ⟨h1,h2⟩ := (e i).1 h
    obtain ⟨h3,h4⟩ := (e _).1 hg
    obtain ⟨k,hk⟩ := Int.fract_eq_fract.1 (h2.trans h4.symm)
    have h5 : labelAt w.1.1.1 b i = labelAt w.1.1.1 b (A b).goal := by
      have a1 := nn i; have a2 := nn (A b).goal
      have k1 : (k : ℝ) < 1 := by linarith
      have k2 : (-1 : ℝ) < k := by linarith
      have : k = 0 := by have := (Int.cast_lt (R := ℝ)).1 (by simpa using k1 : (k : ℝ) < (1 : ℤ)); have := (Int.cast_lt (R := ℝ)).1 (by simpa using k2 : ((-1 : ℤ) : ℝ) < k); omega
      rw [this] at hk; push_cast at hk; linarith
    rw [label_moved M, label_moved M] at h5
    exact hl.inj b i _ (show labelAt r.1.1.1 b i < 1 by rw [← label_moved M]; exact h1) h5
  unfold P1991.goalAt
  rw [one]; exact csInf_singleton _

end CriticalFK.P2056
#print axioms CriticalFK.P2056.goal_moved
