import CriticalFK.P468ChartScale
import CriticalFK.P468NodeFields
import CriticalFK.P468TreeQuantum
import CriticalFK.P289Line
import MoT.FullVC

/-! Matching the canonical lists with the geometric pocket lists. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P468
open S44 P25 MoT.Anc MoT.S16RB MoT.S13S2 MoT.S13V IGBlueprint.Lib

theorem piece_maps_half {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) :
    MapsTo p.F half half :=
  fun z hz => Full.piece_sub hp ((hp.2 .left).1.1.1.2.2.1.mapsTo hz)

theorem maps_closure_half {F : SphereMap} (hc : ContinuousOn F (closure half))
    (hm : MapsTo F half half) : MapsTo F (closure half) (closure half) := by
  intro z hz
  exact (closure_mono (image_subset_iff.2 hm) : closure (F '' half) ⊆ closure half)
    (hc.image_closure ⟨z, hz, rfl⟩)

theorem piece_cont {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) :
    ContinuousOn p.F (closure half) := (hp.2 .left).1.1.2

theorem piece_closure {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) :
    MapsTo p.F (closure half) (closure half) :=
  maps_closure_half (piece_cont hp) (piece_maps_half hp)

theorem bead_cont (s : Side) (x : Duo) (σ : List ℕ) {v : Node}
    (hv : bead s x σ = some v) : ContinuousOn v.chart (closure half) := by
  induction σ generalizing v with
  | nil =>
      simp only [bead, Option.some.injEq] at hv
      subst v
      exact continuousOn_id
  | cons k σ ih =>
      obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
      obtain ⟨p, hp, he, -⟩ := piece_entry huv
      rw [he]
      exact (ih hu).comp (piece_cont hp) (piece_closure hp)

theorem cell_cont {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) : ContinuousOn v.chart (closure half) := by
  obtain ⟨-, u, k, hu, huv⟩ := cell_entry hv
  obtain ⟨p, hp, he, -⟩ := piece_entry huv
  rw [he]
  exact (bead_cont s x σ hu).comp (piece_cont hp) (piece_closure hp)

theorem mul_half {a : ℝ} (ha : 0 < a) : MapsTo (MoT.S16RB.mul (a : ℂ)) half half := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mul_pt]
  refine ⟨_, ?_, rfl⟩
  show 0 < ((a : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos ha hz

theorem mul_half_closure {a : ℝ} (ha : 0 < a) :
    MapsTo (MoT.S16RB.mul (a : ℂ)) (closure half) (closure half) :=
  maps_closure_half (continuous_mulSph (Complex.ofReal_ne_zero.2 ha.ne')).continuousOn
    (mul_half ha)

def ChartMatch (F G : SphereMap) (a : ℝ) : Prop :=
  EqOn F (G ∘ MoT.S16RB.mul (a : ℂ)) (closure half)

theorem chartMatch_of_half {F G : SphereMap} {a : ℝ} (ha : 0 < a)
    (hF : ContinuousOn F (closure half)) (hG : ContinuousOn G (closure half))
    (he : EqOn F (G ∘ MoT.S16RB.mul (a : ℂ)) half) : ChartMatch F G a :=
  he.of_subset_closure hF
    (hG.comp (continuous_mulSph (Complex.ofReal_ne_zero.2 ha.ne')).continuousOn
      (mul_half_closure ha)) subset_closure subset_rfl

theorem ChartMatch.coord {F G : SphereMap} {a : ℝ} (h : ChartMatch F G a) :
    EqOn (localCoord F) (localCoord G ∘ mulChart a) H := by
  intro z hz
  have hh := h (subset_closure (mem_image_of_mem pt hz))
  simpa only [localCoord, mulChart, Function.comp_apply, mul_pt] using congrArg value hh

theorem ChartMatch.quantum {F G : SphereMap} {a : ℝ} (h : ChartMatch F G a)
    (hG : Conf (localCoord G) hWin hWin) (ha : 0 < a) (φ : HField) :
    chg 2 hWin (localCoord F) φ = chg 2 hWin (mulChart a) (chg 2 hWin (localCoord G) φ) := by
  rw [chg_comp 2 hG (conf_mul_half ha)]
  exact S13C0.chg_congr φ h.coord

theorem ChartMatch.aux {F G : SphereMap} {a : ℝ} (h : ChartMatch F G a)
    (hG : Conf (localCoord G) hWin hWin) (ha : 0 < a) (ψ : HField) :
    pullAdd hWin (localCoord F) 0 ψ =
      pullAdd hWin (mulChart a) 0 (pullAdd hWin (localCoord G) 0 ψ) := by
  change pullAdd hWin (localCoord F) (fun _ => 0) ψ =
    pullAdd hWin (mulChart a) (fun _ => 0) (pullAdd hWin (localCoord G) (fun _ => 0) ψ)
  rw [pullAdd_comp_zero hG (conf_mul_half ha)]
  exact PullAddCongr.pullAdd_congr h.coord 0 ψ

theorem pocket_list_match {l r : ℝ} {c : Curve} {s : Side} (hc : N4_5I.Good c)
    (hl : ∀ (q : Pocket), q.ofChord c → q.side = s →
      ∃ k, c ∈ slot s (pk l r s) k ∧ (pk l r s k c).dom = q.dom)
    {p : Piece} (hp : PieceOn c s p) :
    ∃ k a, c ∈ oks l r (s, k) ∧ 0 < a ∧ ChartMatch p.F (kd l r (s, k) c) a := by
  obtain ⟨q, hq, hs, hU, -⟩ := P289.pocket_of_piece ⟨hc.1, good_chord hc⟩ hp
  obtain ⟨k, hk, he⟩ := hl q hq hs
  have hok : c ∈ oks l r (s, k) := ⟨hk, hc⟩
  obtain ⟨p', hp', hU', hF'⟩ := P289.piece_of_pocket ⟨hc.1, good_chord hc⟩ hk.1
  rw [hk.2.1] at hp'
  have hdom : p.U = p'.U := by rw [hU', he, hU]
  obtain ⟨a, ha, hh, -⟩ := S13C0.determined
    (S13C0.goodWalls_chord (c := fun _ => c) hc.1
      (S13C1.outwards ⟨hc.1, good_chord hc⟩) (sideOf s)) hp hp' hdom S13S1.pole_half
  refine ⟨k, a, hok, ha, chartMatch_of_half ha (piece_cont hp) (kd_gd _ _).cont ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Function.comp_apply, mul_pt, kd_eq hok, ← hF']
  exact hh z hz

end CriticalFK.P468

#print axioms CriticalFK.P468.pocket_list_match
