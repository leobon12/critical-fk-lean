import CriticalFK.P2002Tree
import CriticalFK.P1948Plan

/-! P2002: **`P1948.Gap4`**: finitely many small pieces cover a disk. A corner of each flag lies in one of the pieces of `P2002Tree`; places are
unions of balls around the limit cells of the members. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2002
open S08 I01 P1948

/-- Places around a small set. -/
theorem places {S : Set ST1.Sphere} {s : ℝ} (hs : 0 < s) (h : ∀ y ∈ S, ∀ y' ∈ S, dist y y' ≤ s / 4) : ∃ v U : ℕ,
    S ⊆ closure (ballUnion v) ∧ closure (ballUnion v) ⊆ ballUnion U ∧ ∀ y ∈ ballUnion U, ∀ y' ∈ ballUnion U, dist y y' < s := by
  obtain ⟨v, h1, h2⟩ := P591.exists_ballUnion (isClosed_closure (s := S)).isCompact (Metric.isOpen_thickening (δ := s / 16) (E := S))
    (Metric.closure_subset_thickening (by positivity) S)
  obtain ⟨U, h3, h4⟩ := P591.exists_ballUnion (isClosed_closure (s := ballUnion v)).isCompact (Metric.isOpen_thickening (δ := s / 8) (E := S))
    ((closure_mono h2).trans ((Metric.closure_thickening_subset_cthickening _ _).trans (Metric.cthickening_subset_thickening' (by positivity) (by linarith) S)))
  refine ⟨v, U, subset_closure.trans (h1.trans subset_closure), h3, fun y hy y' hy' => ?_⟩
  obtain ⟨u, hu, hd⟩ := Metric.mem_thickening_iff.1 (h4 hy)
  obtain ⟨u', hu', hd'⟩ := Metric.mem_thickening_iff.1 (h4 hy')
  have := dist_triangle4 y u u' y'
  rw [dist_comm] at hd'
  linarith [h u hu u' hu']

/-- **Finitely many small pieces cover a disk.** -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1948.Gap4 := by
  intro Ω _ x hx
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
  filter_upwards [P1587.fine_ae h1 h3 hp, P1587.core_fill hp.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2.2.1] with ω H hfill hmesh hcomp a ha k
  let g := gaugeMap .marks (x.sphere ω).1
  have hs := P705.slack_pos k
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous g.continuous) (P705.slack k / 4) (by positivity)
  set ε : ℝ := δ / 3 with hεd
  have hε : 0 < ε := by positivity
  -- long addresses have small cells
  obtain ⟨N, hN⟩ := hmesh (ε / 3) (by positivity)
  have hfin : {e : S12.Address | P598.below' a e ∈ N}.Finite := (N.finite_toSet).preimage (P1587.below_injective a).injOn
  obtain ⟨K, hK⟩ := (hfin.image List.length).bddAbove
  have hlong : ∀ b : S12.Address, K + 1 ≤ b.length → ∀ᶠ j in atTop, Small ε (finitePrimaryCell x.primary ω j (P598.below' a b)) := by
    intro b hb
    have hbN : P598.below' a b ∉ N := fun h => by
      have := hK (mem_image_of_mem _ (show b ∈ {e : S12.Address | P598.below' a e ∈ N} from h))
      omega
    have hsmall := hN (P598.below' a b) ⟨hbN, P1160.present_all H.good _⟩
    filter_upwards [hcomp.1 (P598.below' a b) (ε / 3) (by positivity)] with j hj y hy y' hy'
    obtain ⟨u, hu, hd⟩ := hj y hy
    obtain ⟨u', hu', hd'⟩ := hj y' hy'
    have h4 := hsmall u hu u' hu'
    have := dist_triangle4 y u u' y'
    rw [dist_comm] at hd'
    linarith
  obtain ⟨L, hL1, hL2⟩ := cut_all H (a := a) hε hlong (K + 1) [] (by simp)
  -- the limit of a piece
  let S : Piece → Set ST1.Sphere := fun w => ⋃ n ∈ {n | ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
    Member (x.primary.finite j ω).2.1 d w n}, P598.core .marks (surfaceInput x ω) (P598.below' a (memberAddress w n))
  have hS : ∀ w ∈ L, ∀ y ∈ S w, ∀ y' ∈ S w, dist y y' ≤ P705.slack k / 4 := by
    intro w hw y hy y' hy'
    obtain ⟨n, hn, η, hη, rfl⟩ := mem_iUnion₂.1 hy
    obtain ⟨n', hn', η', hη', rfl⟩ := mem_iUnion₂.1 hy'
    refine (hg ?_).le
    obtain ⟨j, h4, h5, h6, ⟨u, hu, hd⟩, ⟨u', hu', hd'⟩, ⟨d, hd0, -⟩⟩ := (Eventually.and hn (Eventually.and hn' (Eventually.and (hL1 w hw)
      (Eventually.and (hfill _ η hη ε hε) (Eventually.and (hfill _ η' hη' ε hε) (H.full a)))))).exists
    have h7 := h6 d hd0 u (member_cell hd0 (h4 d hd0) hu) u' (member_cell hd0 (h5 d hd0) hu')
    have := dist_triangle4 η u u' η'
    rw [dist_comm] at hd'
    linarith
  have hplace : ∀ w, ∃ v U : ℕ, w ∈ L → S w ⊆ closure (ballUnion v) ∧ closure (ballUnion v) ⊆ ballUnion U ∧
      ∀ y ∈ ballUnion U, ∀ y' ∈ ballUnion U, dist y y' < P705.slack k := fun w => by
    by_cases hw : w ∈ L
    · obtain ⟨v, U, h⟩ := places hs (hS w hw)
      exact ⟨v, U, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose v U hvU using hplace
  refine ⟨L.map fun w => (w, v w, U w), ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    exact (hvU w' hw').2
  · filter_upwards [hL2] with j hj d hd t ht
    obtain ⟨h4, h5⟩ := flag_corner ht
    obtain ⟨w, hw, hq⟩ := hj d d hd rfl _ ⟨_, rfl⟩ h4
    exact ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, _, h5, mem_iUnion₂.2 ⟨t, ⟨ht, _, h5, hq⟩, h5⟩⟩
  · intro w hw n
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    rcases member_settled H (a := a) w' n with h | h
    · exact .of_forall fun j d _ _ => (subset_iUnion₂_of_subset n h subset_rfl).trans (hvU w' hw').1
    · exact h.mono fun j h d hd hm => absurd hm (h d hd)

end CriticalFK.P2002
#check (CriticalFK.P2002.Gap4_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P1948.Gap4)
#print axioms CriticalFK.P2002.Gap4_of
