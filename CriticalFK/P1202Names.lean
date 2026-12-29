import CriticalFK.P1202Mean
import CriticalFK.P1202Meas
import CriticalFK.P1202Reindex

/-! P1202: in a good sample the walls with the pole on the side `s` are named exactly once by the
parent, its side, the cell and the shift; the carpet layer is the one computed from the parent. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1202
open S10 P202 P209 P801 P1086 P1140

/-- Two walls have heights which differ by a multiple of the gap. -/
theorem datum_gap (P W : Wall) (t s : Side) : ∃ k : ℤ, P.datum t - W.datum s = k * heightGap := by
  cases t <;> cases s
  · exact ⟨P.level - W.level, by
      simp only [Wall.datum, sideHeight, integerHeight, Side.sign]; push_cast; ring⟩
  · exact ⟨P.level - W.level - 2, by
      simp only [Wall.datum, sideHeight, integerHeight, Side.sign]; push_cast; ring⟩
  · exact ⟨P.level - W.level + 2, by
      simp only [Wall.datum, sideHeight, integerHeight, Side.sign]; push_cast; ring⟩
  · exact ⟨P.level - W.level, by
      simp only [Wall.datum, sideHeight, integerHeight, Side.sign]; push_cast; ring⟩

/-- A name: the side of the parent, the cell and the shift. -/
abbrev Nm := Side × ℕ × ℤ

/-- The record of a counted wall on the side `s`. -/
def rcd (s : Side) (x : PalmSample) : Wall × Layer := (x.2, carpetLayer x s)

namespace Good
variable {p : Bool} {ω : WallSample} (H : Good p ω)
include H

theorem childWall_eq {P : Wall} (hP : Occurs ω.2 P) {t : Side} (ht : pole ∉ P.side t) (i : ℕ) :
    childWall t i (P, carpetLayer (ω, P) t) =
      cellWall (P.datum t) (sideWindow P t) (carpetLayer (ω, P) t) i := by
  unfold childWall
  simp only
  rw [bw_eq (P1139.side_boundedDisk (H.val hP) (H.noPole P hP) ht).2]

/-- A cell of a bounded side gives a wall below the parent. -/
theorem par_of_cell {P : Wall} (hP : Occurs ω.2 P) {t s : Side} (ht : pole ∉ P.side t) {i : ℕ}
    (hi : CellIndex (sideWindow P t) (carpetLayer (ω, P) t) i)
    (hs : pole ∈ (childWall t i (P, carpetLayer (ω, P) t)).side s) :
    Par ω.2 (childWall t i (P, carpetLayer (ω, P) t)) s P t ∧
      pt (rationalPoint i) ∈ (childWall t i (P, carpetLayer (ω, P) t)).side s.opp := by
  obtain ⟨q, hq, h1, -⟩ := (H.inner P hP t ht).child i hi
  rw [← H.childWall_eq hP ht i] at h1
  have h2 : Par ω.2 (childWall t i (P, carpetLayer (ω, P) t)) s P t :=
    ⟨hP, h1 ▸ hq.1, hs, ht⟩
  refine ⟨h2, ?_⟩
  have h3 := hq.2.2
  rw [q_side h2 h1 hq.2.1, h1] at h3
  exact h3

section par
variable {W P : Wall} {s t : Side} (h : Par ω.2 W s P t)
include h

/-- The computed layer is the carpet layer. -/
theorem outerLayer_eq {i : ℕ} (hw : childWall t i (P, carpetLayer (ω, P) t) = W) {d : ℝ}
    (hd : P.datum t - W.datum s = d) :
    outerLayer t s i d (P, carpetLayer (ω, P) t) = carpetLayer (ω, W) s := by
  have h1 : ∀ n, rationalPoint n ∈ points (offL (sideWindow P t) (carpetLayer (ω, P) t)) ↔
      pt (rationalPoint n) ∈ hol ω.2 P t := fun n => by
    rw [points_offL, H.off_eq h.occ]; rfl
  have e : ∀ A : Layer, A = ⟨A.closed, A.label⟩ := fun A => rfl
  rw [e (carpetLayer (ω, W) s)]
  unfold outerLayer
  simp only [hw, h1]
  congr 1
  · exact (H.outer_trace h).symm
  · funext n
    rw [H.outer_label h n, hd]

/-- The support of a test which keeps off the carpet of `W`. -/
theorem support_iff {φ : PlaneTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W s) \ (carpetLayer (ω, W) s).trace) :
    (∀ z ∈ tsupport (φ : ℂ → ℝ), pt z ∈ hol ω.2 W s) ∧
    tsupport (φ : ℂ → ℝ) ⊆ (points (sideWindow P t) \ (carpetLayer (ω, P) t).trace) ∪
      points (sideWindow P t.opp) := by
  rw [H.off_eq h.child.1] at hφ
  refine ⟨hφ, fun z hz => ?_⟩
  have h1 : pt z ∈ hol ω.2 W s := hφ hz
  rw [H.hol_outer h] at h1
  rw [H.off_eq h.occ, H.hol_inner h, points_sideWindow (H.val h.occ)]
  exact h1.elim Or.inr fun h2 => Or.inl (Or.inl h2)

end par

/-- The parent, its side and the cell are determined by the wall. -/
theorem par_unique {W P P' : Wall} {s t t' : Side} (h : Par ω.2 W s P t) (h' : Par ω.2 W s P' t') :
    P = P' ∧ t = t' := by
  have hW := h.child.1
  have o1 := h.pole_out H.valid H.noPole
  have o2 := h'.pole_out H.valid H.noPole
  have s1 : P.side t.opp ⊆ W.side s := subset_union_left.trans (h.parent_sub H.valid H.noPole)
  have s2 : P'.side t'.opp ⊆ W.side s := subset_union_left.trans (h'.parent_sub H.valid H.noPole)
  have hl : P.loop = P'.loop := by
    by_contra hne
    exact (P208.child_sides_disjoint H.valid hW (h.parent_child H.valid H.noPole)
      (h'.parent_child H.valid H.noPole) s1 s2 hne).le_bot ⟨o1, o2⟩
  obtain rfl := P208.occurs_eq_of_loop_eq H.valid h.occ h'.occ hl
  refine ⟨rfl, ?_⟩
  rcases side_cases t t' with e | e
  · exact e.symm
  · subst e; exact (h'.inn (h.pole_out H.valid H.noPole)).elim

theorem index_unique {W P : Wall} {s t : Side} (h : Par ω.2 W s P t) {i j : ℕ}
    (hi : CellIndex (sideWindow P t) (carpetLayer (ω, P) t) i)
    (hj : CellIndex (sideWindow P t) (carpetLayer (ω, P) t) j)
    (hi' : pt (rationalPoint i) ∈ W.side s.opp) (hj' : pt (rationalPoint j) ∈ W.side s.opp) :
    i = j := by
  obtain ⟨k, -, he, -, -⟩ := H.exists_index h
  have key : ∀ {n}, CellIndex (sideWindow P t) (carpetLayer (ω, P) t) n →
      pt (rationalPoint n) ∈ W.side s.opp → n = k := by
    intro n hn hn'
    have h1 : rationalPoint n ∈ points (cell (sideWindow P t) (carpetLayer (ω, P) t) n) := by
      rw [P202.points_cell hn]; exact mem_connectedComponentIn hn.1
    refine cell_unique h1 ?_
    rw [he, points_sideWindow (H.val h.child.1)]; exact hn'
  rw [key hi hi', key hj hj']

/-- The parent of a wall exists. -/
theorem exists_parent {W : Wall} (hW : Occurs ω.2 W) {s : Side} (hs : pole ∈ W.side s) :
    ∃ P t, Par ω.2 W s P t := by
  obtain ⟨R, r, hR, hr, hsub⟩ := H.root W.loop.trace (isClosed_trace W.loop).isCompact (H.noPole W hW)
  exact exists_par H.valid H.noPole hW hs hR hr hsub

end Good

theorem mem_parentSet {φ : PlaneTest} {C : Set (Wall × Layer)} {s t : Side} {i : ℕ} {k : ℤ}
    {y : Wall × Layer} : y ∈ parentSet φ C s t i k ↔
    pole ∉ y.1.side t ∧ CellIndex (sideWindow y.1 t) y.2 i ∧ pole ∈ (childWall t i y).side s ∧
    y.1.datum t - (childWall t i y).datum s = k * heightGap ∧
    (childWall t i y, outerLayer t s i (k * heightGap) y) ∈ C ∧
    tsupport φ ⊆ points (offL (sideWindow y.1 t) y.2 ⊔ sideWindow y.1 t.opp) := Iff.rfl

attribute [local irreducible] childWall outerLayer carpetLayer parentSet

namespace Good
variable {p : Bool} {ω : WallSample} (H : Good p ω)
include H
variable {φ : PlaneTest} {C : Set (Wall × Layer)} {s : Side}

/-- What a record of the parent says. -/
theorem facts {t : Side} {i : ℕ} {k : ℤ} {P W : Wall} (hP : Occurs ω.2 P)
    (hD : rcd t (ω, P) ∈ parentSet φ C s t i k) (hW : childWall t i (rcd t (ω, P)) = W) :
    Par ω.2 W s P t ∧ CellIndex (sideWindow P t) (carpetLayer (ω, P) t) i ∧
      pt (rationalPoint i) ∈ W.side s.opp ∧ P.datum t - W.datum s = k * heightGap ∧
      rcd s (ω, W) ∈ C := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := mem_parentSet.1 hD
  rw [hW] at h3 h4 h5
  unfold rcd at h1 h2 h4 h5 hW
  simp only at h1 h2 h4 h5
  have h6 := H.par_of_cell (s := s) hP h1 h2 (by rw [hW]; exact h3)
  rw [hW] at h6
  rw [H.outerLayer_eq h6.1 hW h4] at h5
  exact ⟨h6.1, h2, h6.2, h4, h5⟩

/-- Every wall has a name. -/
theorem exists_name (hC : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 s) \ y.2.trace)
    {W : Wall} (hW : Occurs ω.2 W) (hs : pole ∈ W.side s) (hWC : rcd s (ω, W) ∈ C) :
    ∃ P t i k, Occurs ω.2 P ∧ rcd t (ω, P) ∈ parentSet φ C s t i k ∧
      childWall t i (rcd t (ω, P)) = W := by
  obtain ⟨P, t, hp⟩ := H.exists_parent hW hs
  obtain ⟨i, hi, -, he, -⟩ := H.exists_index hp
  rw [← H.childWall_eq hp.occ hp.inn i] at he
  obtain ⟨k, hk⟩ := datum_gap P W t s
  have he' : childWall t i (rcd t (ω, P)) = W := he.symm
  refine ⟨P, t, i, k, hp.occ, mem_parentSet.2 ?_, he'⟩
  rw [he']
  have h1 : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W s) \ (carpetLayer (ω, W) s).trace :=
    hC (rcd s (ω, W)) hWC
  have h2 := (H.support_iff hp h1).2
  rw [← points_offL] at h2
  have h3 : outerLayer t s i (k * heightGap) (rcd t (ω, P)) = carpetLayer (ω, W) s :=
    H.outerLayer_eq hp he.symm hk
  rw [h3]
  exact ⟨hp.inn, hi, hs, hk, hWC, h2⟩

/-- A wall has only one name. -/
theorem name_unique {P P' : Wall} {t t' : Side} {i i' : ℕ} {k k' : ℤ} {W : Wall}
    (hP : Occurs ω.2 P) (hP' : Occurs ω.2 P')
    (hD : rcd t (ω, P) ∈ parentSet φ C s t i k) (hD' : rcd t' (ω, P') ∈ parentSet φ C s t' i' k')
    (hW : childWall t i (rcd t (ω, P)) = W) (hW' : childWall t' i' (rcd t' (ω, P')) = W) :
    P = P' ∧ t = t' ∧ i = i' ∧ k = k' := by
  obtain ⟨hp, h2, hr, h4, -⟩ := H.facts hP hD hW
  obtain ⟨hp', h2', hr', h4', -⟩ := H.facts hP' hD' hW'
  obtain ⟨rfl, rfl⟩ := H.par_unique hp hp'
  have hk : (k : ℝ) = k' := mul_right_cancel₀ heightGap_pos.ne' (h4.symm.trans h4')
  exact ⟨rfl, rfl, H.index_unique hp h2 h2' hr hr', by exact_mod_cast hk⟩

/-- **The names of the walls.** `F` is any version of the records which is right at this sample. -/
theorem names {F : Side → PalmSample → Wall × Layer}
    (hF : ∀ t W, Occurs ω.2 W → F t (ω, W) = rcd t (ω, W))
    (hC : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 s) \ y.2.trace) :
    Names (J := Nm) {x | pole ∈ x.2.side s ∧ F s x ∈ C}
      (fun j => {x | F j.1 x ∈ parentSet φ C s j.1 j.2.1 j.2.2})
      (fun j x => childWall j.1 j.2.1 (F j.1 x)) ω := by
  refine ⟨fun n m W hn hm => H.valid.2.1 n m W W hn hm rfl, ?_, ?_, ?_⟩
  · rintro P ⟨t, i, k⟩ hP hD
    rw [mem_ofPred_eq, hF t P hP] at hD
    show Occurs ω.2 (childWall t i (F t (ω, P))) ∧
      pole ∈ (childWall t i (F t (ω, P))).side s ∧ F s (ω, childWall t i (F t (ω, P))) ∈ C
    rw [hF t P hP]
    obtain ⟨hp, -, -, -, h5⟩ := H.facts hP hD rfl
    refine ⟨hp.child.1, hp.out, ?_⟩
    rw [hF s _ hp.child.1]
    exact h5
  · rintro W hW ⟨hs, hWC⟩
    change F s (ω, W) ∈ C at hWC
    rw [hF s W hW] at hWC
    obtain ⟨P, t, i, k, hP, hD, he⟩ := H.exists_name hC hW hs hWC
    refine ⟨P, (t, i, k), hP, ?_, ?_⟩
    · rw [mem_ofPred_eq, hF t P hP]; exact hD
    · show childWall t i (F t (ω, P)) = W
      rw [hF t P hP]; exact he
  · rintro P ⟨t, i, k⟩ P' ⟨t', i', k'⟩ hP hP' hD hD' he
    rw [mem_ofPred_eq, hF t P hP] at hD
    rw [mem_ofPred_eq, hF t' P' hP'] at hD'
    change childWall t i (F t (ω, P)) = childWall t' i' (F t' (ω, P')) at he
    rw [hF t P hP, hF t' P' hP'] at he
    obtain ⟨h1, h2, h3, h4⟩ := H.name_unique hP hP' hD hD' he rfl
    exact ⟨h1, Prod.ext h2 (Prod.ext h3 h4)⟩

/-- **The characters at the wall and at its parent.** -/
theorem transfer {t : Side} {i : ℕ} {k : ℤ}
    (hC : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 s) \ y.2.trace)
    {P W : Wall} (hP : Occurs ω.2 P) (hD : rcd t (ω, P) ∈ parentSet φ C s t i k)
    (hW : childWall t i (rcd t (ω, P)) = W) :
    cis (liftAtWall ω.1 W φ) = cis (-(k * heightGap * mass φ)) * cis (liftAtWall ω.1 P φ) ∧
    charGaussian (∫ z, layerMean (sideWindow W s) (carpetLayer (ω, W) s) z * φ z)
        (greenCov (points (sideWindow W s) \ (carpetLayer (ω, W) s).trace) φ φ) =
      cis (-(k * heightGap * mass φ)) *
        charGaussian ((∫ z, layerMean (sideWindow P t) (carpetLayer (ω, P) t) z * φ z) +
            P.datum t.opp * ∫ z in points (sideWindow P t.opp), φ z)
          (greenCov (points (sideWindow P t) \ (carpetLayer (ω, P) t).trace) φ φ +
            greenCov (points (sideWindow P t.opp)) φ φ) := by
  obtain ⟨hp, -, -, h4, h5⟩ := H.facts hP hD hW
  have h7 : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W s) \ (carpetLayer (ω, W) s).trace :=
    hC (rcd s (ω, W)) h5
  have h6 := (H.support_iff hp h7).1
  rw [H.mean_eq hp h6, H.var_eq hp h6, (H.gap hp).1 φ, h4]
  constructor
  · unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  · unfold cis charGaussian; rw [← Complex.exp_add]; congr 1; push_cast; ring

end Good
end CriticalFK.P1202
