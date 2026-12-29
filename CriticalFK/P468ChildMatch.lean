import CriticalFK.P468ChartMatch

/-! The correspondence of the children of two matched charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P468
open S44 P25 MoT.Anc MoT.S16RB MoT.S13S2 MoT.S13V IGBlueprint.Lib

theorem ChartMatch.cancel_piece {F G Q R : SphereMap} {a b : ℝ}
    (ha : 0 < a) (h : ChartMatch F G a) {A : Side → Curve} {p : Piece}
    (hp : IsPiece half A p) (he : p.F = mul (a : ℂ)⁻¹ ∘ Q)
    (hq : ChartMatch Q R b) : ChartMatch (F ∘ p.F) (G ∘ R) b := by
  intro z hz
  change F (p.F z) = G (R (mul (b : ℂ) z))
  rw [h (piece_closure hp hz)]
  change G (mul (a : ℂ) (p.F z)) = _
  rw [he, Function.comp_apply, mul_inv_right (Complex.ofReal_ne_zero.2 ha.ne'), hq hz]
  rfl

theorem matched_piece_forward {l r : ℝ} {s t : Side} {c : Curve}
    (hc : N4_5I.Good c)
    (hl : ∀ (q : Pocket), q.ofChord c → q.side = s →
      ∃ k, c ∈ slot s (pk l r s) k ∧ (pk l r s k c).dom = q.dom)
    {v w : Node} {G : SphereMap} {a : ℝ} (ha : 0 < a)
    (he : ChartMatch v.chart G a) {k : ℕ}
    (hw : v.piece s t (c.map (mul (a : ℂ)⁻¹)) k = some w) :
    ∃ j b, c ∈ oks l r (s, j) ∧ 0 < b ∧ ChartMatch w.chart (G ∘ kd l r (s, j) c) b := by
  obtain ⟨p, hp, hch, -⟩ := piece_entry hw
  obtain ⟨q, hq, hF⟩ := Full.piece_back ha s hp
  obtain ⟨j, b, hj, hb, hh⟩ := pocket_list_match hc hl hq
  refine ⟨j, b, hj, hb, ?_⟩
  rw [hch]
  exact he.cancel_piece ha hp hF hh

theorem cutList_of_exists {s t : Side} {x : Duo} {c : Curve}
    (h : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1, c)) ∧ Numbered t d) :
    (cutList s t x c).Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1, c)) ∧
      Numbered t (cutList s t x c) := by
  simpa only [cutList, dite_eq_left h] using h.choose_spec

theorem numbered_piece_match {s t : Side} {v : Node} {c : Curve}
    (hc : S41.GoodCut 2 (v.duo.1, c))
    (hd : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (v.duo.1, c)) ∧ Numbered t d)
    {p : Piece} (hp : PieceOn c s p) :
    ∃ k w b, v.piece s t c k = some w ∧ 0 < b ∧
      ChartMatch ((cutList s t v.duo c).piece k).F p.F b := by
  have hlist := (cutList_of_exists hd).1
  obtain ⟨k, hk, -, hU⟩ := hlist.2.2.1 0 0 v.duo.1 (fun _ => c) (P291.raw_zero (v.duo.1, c)) p hp
  obtain ⟨entry, he⟩ := Option.isSome_iff_exists.1 hk
  have hp' := (cutList_entry he).1
  obtain ⟨b, hb, hf, -⟩ := S13C0.determined (P290.goodWalls_of ⟨hc.1, hc.2.1⟩ (sideOf s)) hp' hp hU S13S1.pole_half
  have hs : (v.piece s t c k).isSome := by
    simpa only [Node.piece, Option.isSome_map] using hk
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨k, w, b, hw, hb, chartMatch_of_half hb (piece_cont hp') (piece_cont hp) ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Function.comp_apply, mul_pt]
  exact hf z hz

theorem matched_piece_backward {l r : ℝ} {s t : Side} {c : Curve}
    {v : Node} {G : SphereMap} {a : ℝ} (ha : 0 < a)
    (he : ChartMatch v.chart G a)
    (hc : S41.GoodCut 2 (v.duo.1, c.map (mul (a : ℂ)⁻¹)))
    (hd : ∃ d : CutData,
      d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (v.duo.1, c.map (mul (a : ℂ)⁻¹))) ∧ Numbered t d)
    {j : ℕ} (hj : c ∈ oks l r (s, j)) :
    ∃ k w b, v.piece s t (c.map (mul (a : ℂ)⁻¹)) k = some w ∧ 0 < b ∧
      ChartMatch w.chart (G ∘ kd l r (s, j) c) b := by
  obtain ⟨q, hq, -, hqF⟩ := P289.piece_of_pocket ⟨hj.2.1, good_chord hj.2⟩ hj.1.1
  rw [hj.1.2.1] at hq
  let p := S13R1.movePc a (walls (sideOf s) fun _ => c) q
  have hp : PieceOn (c.map (mul (a : ℂ)⁻¹)) s p :=
    S13R1.isPiece_move ha (S13R1.walls_map ha (sideOf s) (fun _ => c)) hq
  obtain ⟨k, w, b, hw, hb, hm⟩ := numbered_piece_match hc hd hp
  refine ⟨k, w, b, hw, hb, ?_⟩
  unfold Node.piece at hw
  obtain ⟨entry, hent, rfl⟩ := Option.map_eq_some_iff.1 hw
  have hpiece := (cutList_entry hent).1
  intro z hz
  change v.chart (((cutList s t v.duo (c.map (mul (a : ℂ)⁻¹))).piece k).F z) = _
  rw [he (piece_closure hpiece hz)]
  change G (mul (a : ℂ) (((cutList s t v.duo (c.map (mul (a : ℂ)⁻¹))).piece k).F z)) = _
  rw [hm hz]
  change G (mul (a : ℂ) (mul (a : ℂ)⁻¹ (q.F (mul (b : ℂ) z)))) = _
  rw [mul_inv_right (Complex.ofReal_ne_zero.2 ha.ne'), hqF, kd_eq hj]
  rfl

end CriticalFK.P468

#print axioms CriticalFK.P468.matched_piece_forward
#print axioms CriticalFK.P468.matched_piece_backward
