import CriticalFK.P1946Change
import CriticalFK.P1946Follow

/-! P1946: **first half of `P1854.Gap7`**: at a birth with the caller n the branch of the data to every target follows the ray of the birth. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854 P231
open K13 (depth)
open S04 (DiskAut autMap boundaryLabel boundaryCircle)

variable {S : Scene} {τ : Tapes} {D : K13.Data} {A : Adr} {n : ℕ}

/-- **First half of Gap7.** -/
theorem birth_follows (hN : NodesAt S τ) (hD : DataFits S τ D) (hb : BornAt S τ A) (h : Named S τ A n) (hr : 0 < lenAt S τ A) (j : ℕ) :
    Follows (lenAt S τ A) (emb S τ A) (K13.quantum D.1 n).embed 0
      (ray ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 j)) (K13.branchOf D.1 n j) := by
  have m : K13.Met D.1 n := (met_eq hD n).2 h.toCell.bare
  have R := hN.ray A j (born_left hN hb j)
  obtain ⟨θ, hθ, hu, hs⟩ := change hD h.toCell
  have G := R.good
  have G' := hD.nodes n j m
  have w : (giftAt S τ A).rim = S48.Rim.whole A.2 := born_whole hb
  have w' : (giftAt S τ A).rim.birth = A.2 := hb
  obtain ⟨gd, gr⟩ := born_good hN hb
  have e0 : (giftAt S τ A).start (τ A.1).1 A.2 = birthDisk (giftAt S τ A).disk ((τ A.1).1 A.2 0) := ite_eq_left hb
  have pl : (giftAt S τ A).place (τ A.1).1 j = (τ A.1).1 A.2 (j+1) := by
    unfold Gift.place; rw [w]; simp [S48.Rim.own, S48.Rim.whole]
  obtain ⟨l, hl, H⟩ := (hD.rims A n hb h).good
  have lab : ∀ x t, boundaryLabel (P1854.diskAt S τ A).2.2 x t = boundaryLabel (giftAt S τ A).disk.1.2.2 x t := fun x t => by
    unfold P1854.diskAt; exact P495.scaleDisk_length_label (len_ne gd) _ x t
  -- the two marks
  have mk : ∀ {x y : ℂ}, x ∈ boundaryCircle → y ∈ boundaryCircle → (K13.quantum D.1 n).embed y = emb S τ A x → autMap θ y = x := by
    intro x y hx hy e
    refine (hD.rims A n hb h).inj (P88.autMap_circle θ hy) hx ?_
    rw [← hθ y (P1863.circle_closed hy), e]
  obtain ⟨s1, s2⟩ := hD.source A n hb h
  obtain ⟨t1, t2⟩ := hD.target A n j hb h
  have es : (S07.freshMarked (scaled (lenAt S τ A) ((giftAt S τ A).start (τ A.1).1 A.2)) ((giftAt S τ A).place (τ A.1).1 j)).1.2 =
      boundaryLabel (giftAt S τ A).disk.1.2.2 (giftAt S τ A).disk.2 ((τ A.1).1 A.2 0) := by rw [e0]; rfl
  have et : (S07.freshMarked (scaled (lenAt S τ A) ((giftAt S τ A).start (τ A.1).1 A.2)) ((giftAt S τ A).place (τ A.1).1 j)).2 =
      boundaryLabel (giftAt S τ A).disk.1.2.2 (giftAt S τ A).disk.2 ((τ A.1).1 A.2 0 + (τ A.1).1 A.2 (j+1)) := by
    rw [e0, pl]
    show boundaryLabel (P1854.diskAt S τ A).2.2 (boundaryLabel (giftAt S τ A).disk.1.2.2 _ _) _ = _
    rw [← lab, P468.label_add hl H gr, lab]
  obtain ⟨k, k1, k2⟩ := similar_shift G G' (A := θ) (by rw [e0]; exact hu) hs
    (by rw [es]; exact mk (P91.label_mem _ gr _) s1 s2) (by rw [et]; exact mk (P91.label_mem _ gr _) t1 t2)
  have K : P1864.SameSeen (ray (scaled (lenAt S τ A) ((giftAt S τ A).start (τ A.1).1 A.2)) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 j))
      (K13.branchOf D.1 n j) (emb S τ A) (K13.quantum D.1 n).embed := P1864.branch_similar G G' k1 k2 hθ
  obtain ⟨K1, K2⟩ := K
  have U := R.units
  refine ⟨by rw [← K1]; exact U.life, fun a u => by rw [← K1]; exact U.sides a u, fun u a hj => ?_, fun u a c hj hc => ?_⟩
  · have h1 := (jump_iff U hr a (u := u) hj.1).2 hj
    exact (K2 _ a h1).1.symm.trans (congrArg _ (U.trunk u a hj))
  · have h1 := (jump_iff U hr a (u := u) hj.1).2 hj
    obtain ⟨c₁, a1, a2, a3, a4⟩ := U.parts u a c hj hc
    obtain ⟨c₂, b1⟩ := component_some G'.matched (j := (clk (lenAt S τ A) 0 u,a)) (by rw [K1] at h1; exact h1)
    obtain ⟨c1, c2, c3⟩ := (K2 _ a h1).2 c₁ c₂ a1 b1
    refine ⟨c₂, b1, a2, c2, ?_⟩
    rw [← c3]
    rw [image_id, image_id] at a4
    rw [a4]

end CriticalFK.P1946
