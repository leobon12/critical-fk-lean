import CriticalFK.P466Target
import CriticalFK.P466Match
import CriticalFK.P466Hsam
import CriticalFK.P202Fibre

/-!
# The loops inside the rest are the loops of the rest: one sample

If the chart carries the closed set of a layer of the disk to the closed set of the other layer, with the labels, then the cells which stay away
from the boundary correspond.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal Classical
namespace CriticalFK.P466
open S44 S10
open S07 (geometricMarks)
open P110 (Mo)
open Metric (ball)

/-- An open connected set with its frontier in `K` is a component. -/
theorem comp_crit {K S : Set ℂ} (ho : IsOpen S) (hc : IsPreconnected S) (hn : S.Nonempty) (hs : S ⊆ IGBlueprint.D \ K) (hf : frontier S ⊆ K) :
    IsComp (IGBlueprint.D \ K) S := by
  obtain ⟨z, hz⟩ := hn
  refine ⟨z, hs hz, (hc.subset_connectedComponentIn hz hs).antisymm ?_⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := (closure S)ᶜ) ho isClosed_closure.isOpen_compl
    (disjoint_left.2 fun w h1 h2 => h2 (subset_closure h1)) (fun w hw => ?_) ⟨z, mem_connectedComponentIn (hs hz), hz⟩
  by_contra h
  rw [mem_union, not_or] at h
  have h1 : w ∈ closure S := not_not.1 h.2
  exact (connectedComponentIn_subset _ _ hw).2 (hf (ho.frontier_eq ▸ ⟨h1, h.1⟩))

theorem cell_comp {A : Layer} {n : ℕ} (hn : CellIndex dWin A n) : IsComp (IGBlueprint.D \ A.trace) (points (cell dWin A n)) := by
  have h1 := hn.1
  rw [P202.points_cell hn]
  rw [ptsD] at h1 ⊢
  exact ⟨_, h1, rfl⟩

theorem comp_cell {A : Layer} {V : Set ℂ} (h : IsComp (IGBlueprint.D \ A.trace) V) : ∃ n, CellIndex dWin A n ∧ V = points (cell dWin A n) := by
  obtain ⟨z, hz⟩ := P112.comp_ne h
  have h1 := P112.comp_sub h hz
  obtain ⟨n, hn⟩ := P202.exists_cell (V := dWin) (A := A) (z := z) (by rw [ptsD]; exact h1)
  have hi := P202.index_of_mem hn
  exact ⟨n, hi, P112.comp_eq h (cell_comp hi) hz hn⟩

section Move
variable {U K K' : Set ℂ} {f : ℂ → ℂ} (hf : P112.Cht U f) (hU : U ⊆ IGBlueprint.D) (cK' : IsCompact K') (cK : IsCompact K)
  (tr : ∀ z ∈ IGBlueprint.D, f z ∈ K ↔ z ∈ K')
include hf hU tr

omit hf hU tr in
theorem front_in {K V : Set ℂ} (cK : IsCompact K) (hV : IsComp (IGBlueprint.D \ K) V) {w : ℂ} (hw : w ∈ frontier V) (hD : w ∈ IGBlueprint.D) : w ∈ K := by
  rcases P112.frontier_rim cK hV hw with h | h
  · exact absurd (mem_sphere_zero_iff_norm.1 h) (mem_ball_zero_iff.1 hD).ne
  · exact h

include cK' in
theorem move_out {V : Set ℂ} (hV : IsComp (IGBlueprint.D \ K') V) (hc : closure V ⊆ IGBlueprint.D) :
    IsComp (IGBlueprint.D \ K) (f '' V) ∧ closure (f '' V) ⊆ U ∧ V = pre f (f '' V) := by
  have hVD : V ⊆ IGBlueprint.D := subset_closure.trans hc
  have hcK : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (hc.trans Metric.ball_subset_closedBall)
  have hcl : closure (f '' V) ⊆ f '' closure V :=
    closure_minimal (image_mono subset_closure) (hcK.image_of_continuousOn (hf.diff.continuousOn.mono hc)).isClosed
  have ho : IsOpen V := P112.comp_open cK'.isClosed hV
  have hoi : IsOpen (f '' V) :=
     SmallGammaGeodesics.CC.isOpen_image_conf ho (hf.diff.mono hVD) (hf.bij.injOn.mono hVD)
  refine ⟨comp_crit hoi ((P112.comp_conn hV).image _ (hf.diff.continuousOn.mono hVD)) ((P112.comp_ne hV).image _) ?_ ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hU (hf.bij.mapsTo (hVD hv)), fun h => (P112.comp_sub hV hv).2 ((tr v (hVD hv)).1 h)⟩
  · rw [hoi.frontier_eq]
    rintro w ⟨h1, h2⟩
    obtain ⟨v, hv, rfl⟩ := hcl h1
    refine (tr v (hc hv)).2 (front_in cK' hV ?_ (hc hv))
    rw [ho.frontier_eq]
    exact ⟨hv, fun h => h2 ⟨v, h, rfl⟩⟩
  · rintro w hw
    obtain ⟨v, hv, rfl⟩ := hcl hw
    exact hf.bij.mapsTo (hc hv)
  · ext v; constructor
    · exact fun hv => ⟨hVD hv, v, hv, rfl⟩
    · rintro ⟨h1, v', hv', e⟩
      rwa [← hf.bij.injOn (hVD hv') h1 e]

include cK in
theorem move_in {V : Set ℂ} (hV : IsComp (IGBlueprint.D \ K) V) (hc : closure V ⊆ U) :
    IsComp (IGBlueprint.D \ K') (pre f V) ∧ f '' pre f V = V := by
  have hcK : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure ((hc.trans hU).trans Metric.ball_subset_closedBall)
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pre_spec hf.diff hf.bij (P112.comp_open cK.isClosed hV) hcK hc
  have hinv := Lib.N28_2.differentiableOn_invFunOn_ball hf.diff hf.bij.injOn
  rw [hf.bij.image_eq] at hinv
  have e : pre f V = Function.invFunOn f (ball (0 : ℂ) 1) '' V := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      exact ⟨f z, h2, hf.bij.injOn (Function.invFunOn_mem ⟨z, h1, rfl⟩) h1 (Function.invFunOn_eq ⟨z, h1, rfl⟩)⟩
    · rintro ⟨w, hw, rfl⟩
      have : w ∈ f '' ball (0 : ℂ) 1 := hf.bij.image_eq ▸ hc (subset_closure hw)
      exact ⟨Function.invFunOn_mem this, show f _ ∈ V by rw [Function.invFunOn_eq this]; exact hw⟩
  refine ⟨comp_crit p1 ?_ ?_ ?_ ?_, p2⟩
  · rw [e]; exact (P112.comp_conn hV).image _ (hinv.continuousOn.mono (subset_closure.trans hc))
  · have := P112.comp_ne hV; rw [← p2] at this; exact this.of_image
  · exact fun z hz => ⟨hz.1, fun h => (P112.comp_sub hV hz.2).2 ((tr z hz.1).2 h)⟩
  · rw [p5]
    exact fun z hz => (tr z hz.1).1 (front_in cK hV hz.2 (hU (hf.bij.mapsTo hz.1)))

end Move

/-- **The loops of the rest.** -/
theorem loo_move {c : ℝ} {x y p q : ℂ} (hd : GoodMarks x y) (hd' : GoodMarks p q) {h h' : HField} {A A' : Layer} {U : Set ℂ} {f : ℂ → ℂ}
    (H : {q : Set ℂ × ℝ | ∃ n, CellIndex dWin (loopLayer h) n ∧
      q = (localCoord (S05.parentChart (geometricMarks x y)) '' filling h n, (loopLayer h).label n + c)} =
      {q | ∃ n, CellIndex dWin A n ∧ q = (points (cell dWin A n), A.label n)})
    (H' : {r : Set ℂ × ℝ | ∃ n, CellIndex dWin (loopLayer h') n ∧
      r = (localCoord (S05.parentChart (geometricMarks p q)) '' filling h' n, (loopLayer h').label n + c)} =
      {r | ∃ n, CellIndex dWin A' n ∧ r = (points (cell dWin A' n), A'.label n)})
    (hf : P112.Cht U f) (hU : U ⊆ IGBlueprint.D) (cK : IsCompact A.trace) (cK' : IsCompact A'.trace)
    (tr : ∀ z ∈ IGBlueprint.D, f z ∈ A.trace ↔ z ∈ A'.trace)
    (mn : ∀ z ∈ IGBlueprint.D, z ∉ A'.trace → layerMean dWin A (f z) = layerMean dWin A' z)
    (hin : ∀ V k, Loo p q h' V k → closure V ⊆ IGBlueprint.D) (V : Set ℂ) (k : ℤ) :
    Loo p q h' V k ↔ Inner f U (Loo x y h) V k := by
  have lab : ∀ {n m : ℕ} {z : ℂ}, z ∈ IGBlueprint.D → z ∈ points (cell dWin A' n) → f z ∈ points (cell dWin A m) → A.label m = A'.label n := by
    intro n m z hz h1 h2
    have := mn z hz (P112.comp_sub (cell_comp (P202.index_of_mem h1)) h1).2
    rwa [P202.layerMean_of_mem h1, P202.layerMean_of_mem h2] at this
  constructor
  · intro hV
    have hcl := hin V k hV
    obtain ⟨l, ⟨n, hn, e⟩, hk⟩ := (loo_iff hd' H' V k).1 hV
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e
    obtain ⟨m1, m2, m3⟩ := move_out hf hU cK' tr (cell_comp hn) hcl
    obtain ⟨m, hm, e3⟩ := comp_cell m1
    refine ⟨_, (loo_iff hd H _ k).2 ⟨l, ⟨m, hm, Prod.ext e3 ?_⟩, hk⟩, m2, m3⟩
    obtain ⟨z, hz⟩ := P112.comp_ne (cell_comp hn)
    show l + c = _
    rw [e2]
    exact (lab (hcl (subset_closure hz)) hz (e3 ▸ mem_image_of_mem f hz)).symm
  · rintro ⟨W, hW, hc, rfl⟩
    obtain ⟨l, ⟨m, hm, e⟩, hk⟩ := (loo_iff hd H W k).1 hW
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e
    obtain ⟨m1, m2⟩ := move_in hf hU cK tr (cell_comp hm) hc
    obtain ⟨n, hn, e3⟩ := comp_cell m1
    refine (loo_iff hd' H' _ k).2 ⟨l, ⟨n, hn, Prod.ext e3 ?_⟩, hk⟩
    obtain ⟨z, hz⟩ := P112.comp_ne m1
    show l + c = _
    rw [e2]
    exact lab hz.1 (e3 ▸ hz) hz.2

end CriticalFK.P466
