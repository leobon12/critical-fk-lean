import CriticalFK.P469ListMatch
import CriticalFK.P469Gauge
import CriticalFK.P469RootClock
import MoT.S15A51A
import IGBlueprint.Lib.N6_5Dilate

/-! Canonical lists after a dilation of the ambient half-plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13M MoT.S16RB MoT.S15A51

def moveCut (a : ℝ) (p : Cut) : Cut :=
  (chg 2 hWin (mulChart a) p.1, p.2.map (mul ((a : ℂ)⁻¹)))

theorem moveCut_chords {p : Cut} {a : ℝ} (ha : 0 < a)
    (hs : p.2.Simple) (hc : halfChord p.2) : Chords (moveCut a p).raw := by
  intro i l h c he
  obtain ⟨_, _, _, rfl⟩ := P291.raw_some he
  change (p.2.map (mul ((a : ℂ)⁻¹))).Simple ∧
    halfChord (p.2.map (mul ((a : ℂ)⁻¹)))
  rw [← Complex.ofReal_inv]
  exact ⟨Lib.N6_5.simple_map_dilation hs (inv_pos.2 ha),
    Lib.N6_5.halfChord_map_dilation hc (inv_pos.2 ha)⟩

theorem move_list {p : Cut} {a : ℝ} (ha : 0 < a) (s : Side) {d : CutData}
    (hd : Lists 2 p.raw s d) :
    ∃ τ : Side → ℝ ≃o ℝ,
      Lists 2 (moveCut a p).raw s (moveList ((a : ℂ)⁻¹) τ d) := by
  obtain ⟨τc, hc⟩ := exists_time (inv_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')) p.2
  choose τr hr using fun t : Side => moved_ray t (inv_pos.2 ha)
  let τ : Side → ℝ ≃o ℝ := fun t => if t = s then τr t else τc
  refine ⟨τ, ?_⟩
  have hw : ∀ t, Moved ((a : ℂ)⁻¹) (τ t)
      (walls (sideOf s) (fun _ : Fin 1 => p.2) t)
      (walls (sideOf s) (mulDec 2 a (p.1, fun _ : Fin 1 => p.2)).2 t) := by
    intro t
    cases s <;> cases t
    · simpa [τ, walls, sideOf, Side.select, mulDec, Complex.ofReal_inv] using hr Side.left
    · simpa [τ, walls, sideOf, Side.select, mulDec, Complex.ofReal_inv] using hc
    · simpa [τ, walls, sideOf, Side.select, mulDec, Complex.ofReal_inv] using hc
    · simpa [τ, walls, sideOf, Side.select, mulDec, Complex.ofReal_inv] using hr Side.right
  exact of_move ha hw hd

theorem move_psi {p : Piece} {s : Side} {c : Curve} {a : ℝ}
    (ha : 0 < a) (hp : IsPiece half (walls (sideOf s) (fun _ : Fin 1 => c)) p)
    (τ : Side → ℝ ≃o ℝ) (ψ : HField) :
    psiIn (move ((a : ℂ)⁻¹) τ p) (chg 0 hWin (mulChart a) ψ) = psiIn p ψ := by
  have hsub : mul ((a : ℂ)⁻¹) '' p.U ⊆ half := by
    have hu : p.U ⊆ half := by
      obtain ⟨z, hz, he⟩ := hp.1
      rw [he]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    apply (image_mono hu).trans
    rw [← Complex.ofReal_inv, half_mul (inv_pos.2 ha)]
  have he := chg_mul 0 (Complex.ofReal_ne_zero.2 ha.ne') (conf_mul_half ha)
    (hp.2 .left).1.1 hsub ψ
  simpa only [chg_zero, psiIn, move] using he

theorem cutList_moved {x : Duo} {c : Curve} {a : ℝ} {s t : Side}
    (ha : 0 < a) {d : CutData} (hd : Lists 2 (Cut.raw (x.1, c)) s d)
    (hN : Numbered t d)
    (hD : ∀ k, (d.out k).isSome → P282.Dil 2 (fieldAt d.out k))
    (hG : Chords (moveCut a (x.1, c)).raw) :
    let e := cutList s t (dilDuo a x) (c.map (mul ((a : ℂ)⁻¹)))
    e.out = d.out ∧ ∀ k, (d.out k).isSome →
      EqOn (e.piece k).F (mul ((a : ℂ)⁻¹) ∘ (d.piece k).F) (closure half) ∧
      psiIn (e.piece k) (dilDuo a x).2 = psiIn (d.piece k) x.2 := by
  dsimp only
  obtain ⟨τ, hτ⟩ := move_list ha s hd
  let d' := moveList ((a : ℂ)⁻¹) τ d
  have hn' : Numbered t d' := hN
  have hs := cutList_spec (s := s) (t := t) (x := dilDuo a x)
    (c := c.map (mul ((a : ℂ)⁻¹))) ⟨d', hτ, hn'⟩
  obtain ⟨ho, hM⟩ := numbered_lists_eq hG hs.1 hτ hs.2 hn' hD
  refine ⟨ho, fun k hk => ?_⟩
  have hk' : ((cutList s t (dilDuo a x) (c.map (mul ((a : ℂ)⁻¹)))).out k).isSome := by
    rw [ho]; exact hk
  refine ⟨(hM k hk').chart, ?_⟩
  have he : psiIn ((cutList s t (dilDuo a x) (c.map (mul ((a : ℂ)⁻¹)))).piece k)
      (dilDuo a x).2 = psiIn (d'.piece k) (dilDuo a x).2 := by
    unfold psiIn
    apply Lib.PullAddCongr.pullAdd_congr
    intro z hz
    exact congrArg value ((hM k hk').chart (subset_closure ⟨z, hz, rfl⟩))
  rw [he]
  obtain ⟨l, h, curves, hc, hp, _⟩ := hd.entry hk
  obtain ⟨_, _, _, rfl⟩ := P291.raw_some hc
  exact move_psi ha hp τ x.2

end CriticalFK.P469

#print axioms CriticalFK.P469.cutList_moved
