import CriticalFK.P492Chain
import CriticalFK.P492RunDarts
import CriticalFK.P492Subsequence

/-! A finite collection of guarded limit cells has simultaneously disjoint
matched finite pieces, with the numerical perimeter chains recorded. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem range_under_subset {D : S08.Filling} (P : Piece D) (Q : Piece P.filling) :
    range (P.under Q).dart ⊆ range P.dart := by
  rintro z ⟨a, rfl⟩
  exact ⟨Q.dart a, rfl⟩

theorem disjoint_under_same {D : S08.Filling} {P : Piece D} (hP : DartEmbedding P)
    {Q R : Piece P.filling} (h : Disjoint (range Q.dart) (range R.dart)) :
    Disjoint (range (P.under Q).dart) (range (P.under R).dart) := by
  rw [disjoint_left] at h ⊢
  rintro z ⟨a, rfl⟩ ⟨b, hb⟩
  exact h ⟨a, rfl⟩ ⟨b, hP.1 hb⟩

def MatchedCell (T : TreeSpace Ω) {d : ℕ} (δ : ℝ) (x : FDisk)
    (cell : S03.DiskDart x.1.2 → Set ST3.Sphere) (ω : Ω) (view : ℂ → ℂ)
    (a : Addr d) (P : Piece x.1) : Prop :=
  DartEmbedding P ∧ Chain T δ a ω x.1.1 P.filling.1 ∧
  |(S03.diskVolume P.filling.2 : ℝ) * areaUnit P.filling.1 - (T.disk (node T a ω)).totalArea| < δ ∧
  ∀ b, ∀ z ∈ cell (P.dart b), ∃ u ∈ Metric.closedBall (0 : ℂ) 1,
    dist z (OnePoint.some (view (chart T a ω u))) < δ

theorem match_cells {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {x : FDisk}
    {cell : S03.DiskDart x.1.2 → Set ST3.Sphere} {ω : Ω} {view : ℂ → ℂ}
    (hG : Her T d ω) (h : TreeNear T δ d x cell ω view) :
    ∃ P : {a : Addr d // Guard T δ a ω} → Piece x.1,
      (∀ a, MatchedCell T δ x cell ω view a.val (P a)) ∧
      Pairwise (fun a b => Disjoint (range (P a).dart) (range (P b).dart)) := by
  induction d generalizing x ω view with
  | zero =>
    refine ⟨fun _ => wholePiece x.1, fun a => ⟨whole_dartEmbedding _, rfl, h.1, h.2⟩, ?_⟩
    intro a b hab
    exact (hab (Subtype.ext (Subsingleton.elim (α := Unit) _ _))).elim
  | succ d ih =>
    obtain ⟨h0, b, w, l, he, hp, m, hm, hj, hs, hk⟩ := h
    let I := {j : ℕ // δ ≤ S07.jumpSize (T.path ω) j}
    let ni (j : I) : {n : ℕ // ∃ c, T.piece ω n = some c ∧ δ ≤ c.perimeter} :=
      ⟨j.val, by
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
          ((piece_isSome_iff hG.1 j.val).2 (hδ.trans_le j.property))
        exact ⟨c, hc, (jumpSize_eq hG.1 hc) ▸ j.property⟩⟩
    choose C hC hCn using fun j : I => hk (ni j)
    have hCE (j : I) : DartEmbedding (C j) :=
      (run_dartEmbedding he.2.2.1 (whole_dartEmbedding _) _ (List.mem_of_getElem? (hC j))).1
    have hCD : Pairwise fun i j : I => Disjoint (range (C i).dart) (range (C j).dart) := by
      intro i j hij
      apply run_disjoint he.2.2.1 (whole_dartEmbedding _) (m (ni i)) (m (ni j)) _ _ (hC i) (hC j)
      intro heq
      apply hij
      apply Subtype.ext
      have hh := congrArg (fun n : {n : ℕ // ∃ c, T.piece ω n = some c ∧ δ ≤ c.perimeter} => n.val) (hm heq)
      exact hh
    have hstep (j : I) : |((C j).filling.1 : ℝ) / x.1.1 - S07.jumpSize (T.path ω) j.val| < δ := by
      obtain ⟨c, hc, -⟩ := (ni j).property
      rw [jumpSize_eq hG.1 hc]
      exact (hCn j).1 c hc
    choose Q hQ hQD using fun j : I => ih (x := ((C j).filling, childTape x.2 (m (ni j))))
      (hG.2 j.val) (hCn j).2
    let first (a : {a : Addr (d + 1) // Guard T δ a ω}) : I := ⟨a.val.1, a.property.1⟩
    let rest (a : {a : Addr (d + 1) // Guard T δ a ω}) :
        {b : Addr d // Guard T δ b (T.shift (first a).val ω)} := ⟨a.val.2, a.property.2⟩
    let P (a : {a : Addr (d + 1) // Guard T δ a ω}) : Piece x.1 :=
      (C (first a)).under (Q (first a) (rest a))
    refine ⟨P, ?_, ?_⟩
    · intro a
      obtain ⟨hq, hc, hv, hz⟩ := hQ (first a) (rest a)
      refine ⟨dartEmbedding_under (hCE _) hq, ⟨(C (first a)).filling.1, hstep _, hc⟩, hv, ?_⟩
      intro b z hzb
      exact hz b z hzb
    · intro a b hab
      by_cases hij : (first a) = first b
      · cases a with
        | mk a ha =>
          cases b with
          | mk b hb =>
            rcases a with ⟨i, a⟩
            rcases b with ⟨j, b⟩
            have hi : i = j := congrArg Subtype.val hij
            subst j
            apply disjoint_under_same (hCE _)
            apply hQD
            intro heq
            apply hab
            apply Subtype.ext
            exact Prod.ext rfl (congrArg Subtype.val heq)
      · exact (hCD hij).mono (range_under_subset _ _) (range_under_subset _ _)

#print axioms match_cells
end CriticalFK.P492
