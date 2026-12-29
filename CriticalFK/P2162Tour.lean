import CriticalFK.P2058Plan
import CriticalFK.P1991Skel
import CriticalFK.P2056Goal

/-! P2162, part 1: **one exploration.** What the clauses of `K13.IsTour` say about fresh and kept addresses (`fresh_start`, `fresh_part`, `kept_caller`, `kept_goal`, `none_stays`), and the trunk
in another unit (`trunk_seen`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2162
open CriticalFK.I01
open K13 (Data Visit)
open P1552 P1553
open P701 (affineSphere)

section One
variable {D : Data} {V : Visits}

/-- A child is fresh, or it keeps the caller and starts at the cut. -/
theorem child_two (T : K13.IsTour D V) (b : S12.Address) (i : ℕ) :
    ((V (K13.kid b i)).fresh = true ∧ (V (K13.kid b i)).start = 0) ∨
    ((V (K13.kid b i)).fresh = false ∧ (V (K13.kid b i)).caller = (V b).caller ∧ ∃ j, (V b).Cut D.1 i j ∧ (V (K13.kid b i)).start = j.1 ∧
      ¬0 < jump D (V b).caller (V b).goal j.2 j.1 ∧ (∃ l, (V b).Stays D.1 j l) ∧ (V (K13.kid b i)).goal = sInf {l | (V b).Stays D.1 j l}) := by
  obtain ⟨j,hj,c,-,h⟩ := T.children b i
  dsimp only at h
  split_ifs at h with h1 h2
  · obtain ⟨n,-,he⟩ := h; exact .inl ⟨he.fresh,he.start⟩
  · rw [h]; exact .inr ⟨rfl,rfl,j,hj,rfl,h1,h2,rfl⟩
  · obtain ⟨n,-,he⟩ := h; exact .inl ⟨he.fresh,he.start⟩

/-- **Fresh is start 0.** -/
theorem fresh_start (T : K13.IsTour D V) : ∀ b, (V b).fresh = true ↔ (V b).start = 0 := by
  refine K13.address_cases _ ?_ ?_ fun b i _ => ?_
  · simp [T.blue.fresh,T.blue.start]
  · simp [T.red.fresh,T.red.start]
  · rcases child_two T b i with ⟨h1,h2⟩ | ⟨h1,-,j,hj,h2,-⟩
    · simp [h1,h2]
    · have : 0 < j.1 := hj.1.1.1
      simp [h1,h2,this.ne']

/-- A fresh address has its whole disk, and its sign is the kind of its caller. -/
theorem fresh_part (T : K13.IsTour D V) : ∀ b, (V b).fresh = true → (V b).part = Metric.ball 0 1 ∧ ((K13.caller D.1 (V b).caller).kind = 0 ↔ (V b).positive = true) := by
  refine K13.address_cases _ (fun _ => ?_) (fun _ => ?_) fun b i _ hf => ?_
  · refine ⟨T.blue.part,?_⟩
    rw [T.blue.caller, T.blue.positive]; exact iff_of_true (T.roots true).2.1 rfl
  · refine ⟨T.red.part,?_⟩
    rw [T.red.caller, T.red.positive]; exact iff_of_true (T.roots false).2.1 rfl
  · obtain ⟨j,hj,c,-,h⟩ := T.children b i
    dsimp only at h
    split_ifs at h with h1 h2
    · obtain ⟨n,hn,he⟩ := h; refine ⟨he.part,?_⟩; rw [he.caller, he.positive]; exact hn.1.2.1
    · rw [h] at hf; cases hf
    · obtain ⟨n,hn,he⟩ := h; refine ⟨he.part,?_⟩; rw [he.caller, he.positive]; exact hn.1.2.1

/-- **A child which keeps the caller.** -/
theorem kept (T : K13.IsTour D V) {b : S12.Address} {i : ℕ} {u : ℝ≥0} {σ : S07.Side} (h : (V b).Cut D.1 i (u,σ)) (hf : (V (K13.kid b i)).fresh = false) :
    (V (K13.kid b i)).caller = (V b).caller ∧ (V (K13.kid b i)).start = u ∧ P1991.Down D (V b).caller (V b).goal σ u ∧
      (V b).Stays D.1 (u,σ) (V (K13.kid b i)).goal ∧ ∀ l, (V b).Stays D.1 (u,σ) l → (V (K13.kid b i)).goal ≤ l := by
  rcases child_two T b i with ⟨h1,-⟩ | ⟨-,h2,j,hj,h3,h4,h5,h6⟩
  · rw [hf] at h1; cases h1
  · obtain rfl := K13.cut_unique h hj
    refine ⟨h2,h3,⟨h.1.1.1,h.1.1.2.1,lt_of_le_of_ne (not_lt.1 h4) h.1.1.2.2⟩,?_,fun l hl => ?_⟩
    · rw [h6]; exact Nat.sInf_mem h5
    · rw [h6]; exact Nat.sInf_le hl

/-- On a piece with a fresh caller, cut off by a negative jump, no target stays. -/
theorem kept_iff (T : K13.IsTour D V) {b : S12.Address} {i : ℕ} {u : ℝ≥0} {σ : S07.Side} (h : (V b).Cut D.1 i (u,σ)) (hn : jump D (V b).caller (V b).goal σ u < 0) :
    (V (K13.kid b i)).fresh = false ↔ ∃ l, (V b).Stays D.1 (u,σ) l := by
  refine ⟨fun hf => ⟨_,(kept T h hf).2.2.2.1⟩,fun hs => ?_⟩
  obtain ⟨j,hj,c,-,hc⟩ := T.children b i
  obtain rfl := K13.cut_unique h hj
  dsimp only at hc
  rw [ite_eq_right (show ¬0 < S07.sideJump ((V b).path D.1) σ u from hn.not_gt), ite_eq_left hs] at hc
  rw [hc]

end One

/-- The trunk in the unit t. -/
theorem trunk_unit {t : ℝ} (ht : 0 < t) (g : ReadChart) (v : SurfaceInput) (b : S12.Address) (s r : ℝ≥0) :
    P598.trunk g (P1622.inUnit t v) b s r = P598.trunk g v b (t.toNNReal * s) (t.toNNReal * r) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have key : ∀ ε : ℝ, (⋃ i ∈ {i | ∃ k τ c, P598.BornAt (P1622.inUnit t v) b i k τ ∧ s < τ ∧ τ < r ∧ P598.nodeAt (P1622.inUnit t v) (P598.kid b i) = some c ∧ P598.perimOf c < ε},
      P598.core g (P1622.inUnit t v) (P598.kid b i)) = ⋃ i ∈ {i | ∃ k τ c, P598.BornAt v b i k τ ∧ t.toNNReal * s < τ ∧ τ < t.toNNReal * r ∧ P598.nodeAt v (P598.kid b i) = some c ∧
        P598.perimOf c < t * ε}, P598.core g v (P598.kid b i) := fun ε => by
    simp only [P1996.core_unit]
    refine iUnion_congr fun i => iUnion_congr_Prop ⟨?_,?_⟩ fun _ => rfl
    · rintro ⟨k,τ,c,h1,h2,h3,h4,h5⟩
      rw [P1996.node_unit] at h4
      obtain ⟨c₀,h6,rfl⟩ := Option.map_eq_some_iff.1 h4
      rw [P1996.perim_unit ht, inv_mul_lt_iff₀ ht] at h5
      exact ⟨k,_,c₀,(P1996.born_unit ht _ _ _ _ _).1 h1,mul_lt_mul_of_pos_left h2 hT,mul_lt_mul_of_pos_left h3 hT,h6,h5⟩
    · rintro ⟨k,τ,c,h1,h2,h3,h4,h5⟩
      rw [← P1996.time_back ht τ] at h1 h2 h3
      refine ⟨k,_,_,(P1996.born_unit ht _ _ _ _ _).2 h1,lt_of_mul_lt_mul_left h2 hT.le,lt_of_mul_lt_mul_left h3 hT.le,by rw [P1996.node_unit, h4]; rfl,?_⟩
      rw [P1996.perim_unit ht, inv_mul_lt_iff₀ ht]; exact h5
  unfold P598.trunk
  simp only [key]
  refine Subset.antisymm (subset_iInter₂ fun ε hε => ?_) (subset_iInter₂ fun ε hε => ?_)
  · refine (biInter_subset_of_mem (show t⁻¹ * ε ∈ Ioi (0 : ℝ) from mul_pos (inv_pos.2 ht) hε)).trans ?_
    rw [mul_inv_cancel_left₀ ht.ne']
  · exact biInter_subset_of_mem (show t * ε ∈ Ioi (0 : ℝ) from mul_pos ht hε)

end CriticalFK.P2162
#print axioms CriticalFK.P2162.trunk_unit
#print axioms CriticalFK.P2162.kept_iff
