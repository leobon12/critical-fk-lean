import CriticalFK.P607Unique
import CriticalFK.P467NodeB
import CriticalFK.P25Std
import MoT.FullEL

/-! Matching a canonical piece with a pocket in another positive scale. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 MoT.S13C0 MoT.S16RB

theorem cutList_of_exists {s t : Side} {x : Duo} {c : Curve}
    (h : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1,c)) ∧ Numbered t d) :
    (cutList s t x c).Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1,c)) ∧
      Numbered t (cutList s t x c) := by
  simpa only [cutList, dite_eq_left h] using h.choose_spec

theorem canonical_piece {s t : Side} {x : Duo} {c : Curve}
    (hc : Lib.N5_3Fin.Good c)
    (hd : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (x.1,c)) ∧ Numbered t d)
    {p : Piece} (hp : IsPiece half (walls (sideOf s) fun _ => c) p) :
    ∃ k q, (cutList s t x c).out k = some q ∧ ∃ b : ℝ, 0 < b ∧
      ∀ z ∈ H, ((cutList s t x c).piece k).F (pt z) = p.F (pt (b*z)) := by
  have h := (cutList_of_exists hd).1
  obtain ⟨k,hk,_,hU⟩ := h.2.2.1 0 0 x.1 (fun _ => c)
    (by simp [S41.Cut.raw, RawChain.single]) p hp
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.1 hk
  have hP := (P468.cutList_entry hq).1
  obtain ⟨b,hb,he,_⟩ := determined (S13R3.wl_good hc s) hP hp hU S13C1.pole_notMem_half
  exact ⟨k,q,hq,b,hb,he⟩

theorem pocket_piece {l r : ℝ} {i : P25.Ix} {c : Curve}
    (hc : c ∈ P25.oks l r i) :
    ∃ p : Piece, IsPiece half (walls (sideOf i.1) fun _ => c) p ∧
      p.F = P25.kd l r i c := by
  obtain ⟨p,hp,_,he,_⟩ := S13S2.piece_of
    (show Lib.N5_3Fin.Good c from ⟨hc.2.1, P25.good_chord hc.2⟩) hc.1.1 hc.1.2.1
  exact ⟨p,hp,he.trans (P25.kd_eq hc).symm⟩

theorem canonical_step {s t : Side} {v : Node} {c : Curve} {p : Piece}
    (hp : IsPiece half (walls (sideOf s) fun _ => c) p)
    {a : ℝ} (ha : 0 < a) {f : SphereMap}
    (hv : ∀ z ∈ H, v.chart (pt z) = f (pt (a*z)))
    (hc : Lib.N5_3Fin.Good (c.map (mul (a : ℂ)⁻¹)))
    (hd : ∃ d : CutData, d.Of 2 half (walls (sideOf s))
      (S41.Cut.raw (v.duo.1,c.map (mul (a : ℂ)⁻¹))) ∧ Numbered t d) :
    ∃ k w, ∃ b : ℝ, v.piece s t (c.map (mul (a : ℂ)⁻¹)) k = some w ∧ 0 < b ∧
      ∀ z ∈ H, w.chart (pt z) = (f ∘ p.F) (pt (b*z)) := by
  let p' := Full.mvPc (a : ℂ)⁻¹ (walls (sideOf s) fun _ => c) p
  have hp' : IsPiece half (walls (sideOf s) fun _ => c.map (mul (a : ℂ)⁻¹)) p' :=
    Full.isPiece_mv (inv_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')) (S13R1.half_inv ha)
      (S13R1.walls_map ha (sideOf s) (fun _ => c)) hp
  obtain ⟨k,q,hq,b,hb,he⟩ := canonical_piece hc hd hp'
  let d := cutList s t v.duo (c.map (mul (a : ℂ)⁻¹))
  refine ⟨k, ⟨q.1,(q.2,S41.psiIn (d.piece k) v.duo.2),v.chart ∘ (d.piece k).F⟩,
    b, ?_, hb, ?_⟩
  · simp only [Node.piece, hq, Option.map_some]; rfl
  · intro z hz
    change v.chart (((cutList s t v.duo (c.map (mul (a : ℂ)⁻¹))).piece k).F (pt z)) = _
    rw [he z hz]
    have hzi : (b : ℂ)*z ∈ H := (conf_mul_half hb).maps hz
    have hpfin := (chart_fin (hp.2 .left).1
      (fun h => S13S1.pole_half (S13S1.sub_half hp h))).1 ((b : ℂ)*z) hzi
    have hw : localCoord p.F ((b : ℂ)*z) ∈ H := (S13S1.conf_piece hp).maps hzi
    change v.chart (mul (a : ℂ)⁻¹ (p.F (pt ((b : ℂ)*z)))) = f (p.F (pt ((b : ℂ)*z)))
    rw [hpfin]
    change v.chart (pt ((a : ℂ)⁻¹ * localCoord p.F ((b : ℂ)*z))) = _
    have hwi : (a : ℂ)⁻¹ * localCoord p.F ((b : ℂ)*z) ∈ H := by
      rw [← Complex.ofReal_inv]
      exact (conf_mul_half (inv_pos.2 ha)).maps hw
    rw [hv _ hwi]
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 ha.ne')]

end CriticalFK.P607
#print axioms CriticalFK.P607.canonical_piece
