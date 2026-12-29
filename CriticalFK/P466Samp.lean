import CriticalFK.P466Lift
import CriticalFK.P466Tail

/-!
# One sample of the exploration at a time without a loop
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric
open scoped NNReal Classical
namespace CriticalFK.P466
open S44 S07 S05
open P110 (Mo Mi)
open P106 (Gen drv dom)

/-- What holds for almost every field. -/
structure Sam (c : ℝ) (x y : ℂ) (J : Fld dWin) (g : Geometry) : Prop where
  hd : GoodMarks x y
  tour : IsTour (chordField c x y J) g
  cont : Continuous (trunkAt (chordField c x y J))
  inj : Function.Injective (trunkAt (chordField c x y J))
  zero : trunkAt (chordField c x y J) 0 = 0
  im0 : ∀ u, 0 ≤ (trunkAt (chordField c x y J) u).im
  thinR : interior {u | (trunkAt (chordField c x y J) u).im = 0} = ∅
  inD : ∀ n, S10.CellIndex dWin (loopLayer (chordField c x y J)) n →
    closure (points (S10.cell dWin (loopLayer (chordField c x y J)) n)) ⊆ IGBlueprint.D
  disj : ∀ n m, S10.CellIndex dWin (loopLayer (chordField c x y J)) n → S10.CellIndex dWin (loopLayer (chordField c x y J)) m → n ≠ m →
    Disjoint (closure (points (S10.cell dWin (loopLayer (chordField c x y J)) n)))
      (closure (points (S10.cell dWin (loopLayer (chordField c x y J)) m)))
  thinL : ∀ n, S10.CellIndex dWin (loopLayer (chordField c x y J)) n → interior {u | trunkAt (chordField c x y J) u ∈ ring (chordField c x y J) n} = ∅

/-- The closed fillings in the disk. -/
theorem fill_disk {x y : ℂ} (hd : GoodMarks x y) {h : HField} {n : ℕ} (hn : closure (points (S10.cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D) :
    IsOpen (Mo x (P101.mid x y) '' filling h n) ∧
    closure (Mo x (P101.mid x y) '' filling h n) = Mo x (P101.mid x y) ∘ toHalf '' closure (points (S10.cell dWin (loopLayer h) n)) ∧
    closure (Mo x (P101.mid x y) '' filling h n) ⊆ ball 0 1 := by
  have hK : IsCompact (closure (points (S10.cell dWin (loopLayer h) n))) :=
    ((isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (subset_closure.trans hn)).isCompact_closure
  rw [show IGBlueprint.D = points dWin from isOpen_ball.interior_eq.symm] at hn
  have c1 := toHalf_conf'
  have c2 := mo_conf hd
  have hm : MapsTo (Mo x (P101.mid x y) ∘ toHalf) (closure (points (S10.cell dWin (loopLayer h) n))) (points dWin) :=
    (c2.maps.comp c1.maps).mono_left hn
  have d2 : DifferentiableOn ℂ (Mo x (P101.mid x y) ∘ toHalf) (closure (points (S10.cell dWin (loopLayer h) n))) :=
    c2.diff.comp (c1.diff.mono hn) (c1.maps.mono_left hn)
  have hi : InjOn (Mo x (P101.mid x y) ∘ toHalf) (points dWin) := c2.inj.comp c1.inj c1.maps
  have e : Mo x (P101.mid x y) '' filling h n = Mo x (P101.mid x y) ∘ toHalf '' points (S10.cell dWin (loopLayer h) n) := by
    unfold filling; rw [image_image]; rfl
  have e2 : closure (Mo x (P101.mid x y) '' filling h n) = Mo x (P101.mid x y) ∘ toHalf '' closure (points (S10.cell dWin (loopLayer h) n)) := by
    rw [e]
    exact (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn d2.continuousOn).isClosed).antisymm d2.continuousOn.image_closure
  refine ⟨?_, e2, ?_⟩
  · rw [e]
    exact (IGBlueprint.Lib.N4_1.imgWin _ _ (d2.mono subset_closure) (hi.mono (subset_closure.trans hn))).isOpen
  · rw [e2]
    rintro _ ⟨z, hz, rfl⟩
    have := hm hz
    rwa [show points dWin = ball 0 1 from isOpen_ball.interior_eq] at this

namespace Sam
variable {c : ℝ} {x y : ℂ} {J : Fld dWin} {g : Geometry}
variable (S : Sam c x y J g)
include S

theorem gen : Gen g := S.tour.fine.gen

theorem walk : Walk (parentTrace (geometricMarks x y) g) (tr c x y J) g.clock (fun a b => ∃ j, g.excursion j = some (a, b))
    (Loo x y (chordField c x y J)) := walk_of S.hd S.tour S.cont S.inj S.im0 S.inD

/-- **The rest of the exploration is a walk in the remaining domain.** -/
theorem rest {s : ℝ≥0} (h1 : ¬ InTour g s) (h2 : ¬ StartsTour g s) {β' : ℝ≥0 → ℂ} (hc : Continuous β') (hl : ∀ t, ‖β' t‖ ≤ 1)
    (hf : ∀ t, restChart x y g s (β' t) = parentTrace (geometricMarks x y) g (s + t)) :
    Rest (parentTrace (geometricMarks x y) g) (tr c x y J) g.clock (fun a b => ∃ j, g.excursion j = some (a, b))
      (Loo x y (chordField c x y J)) (restChart x y g s) β' s (targetComponent (geometricMarks x y) g s) := by
  have hg := S.gen
  have hm : P112.Marks (geometricMarks x y) := S.hd
  have hU := (P112.target_spec hm hg.tame s).1
  have hK : IsCompact (parentTrace (geometricMarks x y) g '' Icc 0 s) := P114.trk hg.tame s
  refine ⟨S.walk, rest_cht S.hd hg s, hf, hc, hl, ?_, fun q hq => ?_, fun r hr h => ?_, P112.trace_zero hm hg.tame hg.full0,
    fun A hA hs ⟨z, hz1, hz2⟩ => P112.comp_max hU hA hs hz1 hz2, ?_, ?_⟩
  · rintro a b ⟨j, hj⟩ ⟨k1, k2⟩
    rcases k1.eq_or_lt with rfl | k1
    · exact h2 ⟨j, b, hj⟩
    · exact h1 ⟨j, a, b, hj, k1, k2⟩
  · rcases (rest_cht S.hd hg s).onRim hK hU hq with h | h
    · exact Or.inl (mem_sphere_zero_iff_norm.1 h)
    · exact Or.inr h
  · exact (P112.comp_sub hU h).2 ⟨r, ⟨zero_le, hr⟩, rfl⟩
  · rintro _ k ⟨n, hn, rfl, rfl⟩
    obtain ⟨p1, -, p3⟩ := fill_disk S.hd (S.inD n hn)
    refine ⟨p1, ?_, p3⟩
    have h3 : IsPreconnected (points (S10.cell dWin (loopLayer (chordField c x y J)) n)) := by
      rw [P202.cell_of_index hn]; exact isPreconnected_connectedComponentIn
    have hn' := subset_closure.trans (S.inD n hn)
    rw [show IGBlueprint.D = points dWin from isOpen_ball.interior_eq.symm] at hn'
    refine (h3.image _ (toHalf_conf'.diff.continuousOn.mono hn')).image _ ((mo_conf S.hd).diff.continuousOn.mono ?_)
    rintro _ ⟨z, hz, rfl⟩; exact toHalf_conf'.maps (hn' hz)
  · rintro _ k _ k' ⟨n, hn, rfl, rfl⟩ ⟨m, hm', rfl, rfl⟩ hne
    have hnm : n ≠ m := fun e => hne (by rw [e])
    rw [(fill_disk S.hd (S.inD n hn)).2.1, (fill_disk S.hd (S.inD m hm')).2.1]
    have hi : InjOn (Mo x (P101.mid x y) ∘ toHalf) (points dWin) := (mo_conf S.hd).inj.comp toHalf_conf'.inj toHalf_conf'.maps
    have e : IGBlueprint.D = points dWin := isOpen_ball.interior_eq.symm
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e'⟩
    have := hi (e ▸ S.inD m hm' hw) (e ▸ S.inD n hn hz) e'
    subst this
    exact disjoint_left.1 (S.disj n m hn hm' hnm) hz hw

end Sam
end CriticalFK.P466
