import CriticalFK.P2037Fork
import CriticalFK.P2037Touch
import CriticalFK.P2037Split
import CriticalFK.P1904Cross
import CriticalFK.P1904Rim

/-! P2037, part 5: a fan has times of separation (`exists_split`), so almost every fresh disk has them (`split_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2037
open S05 (rawCut quantumClock completeAt duration MarkedD Geometry PinchDisk bornRegion birthTime targetComponent rationalPoint parentTrace)
open S07 P1862 P474
open S10 (MarkSample heightGap)
open K13 (arc)

/-- Every other target lies on one of the two sides, strictly inside. -/
theorem side_of {m : MarkSample} {s : ℝ} (hs : 0 < s) (H : S04.CircleLength (m.1.2.2 : Measure ℂ) s) (hx : ‖m.2.1‖ = 1) {i j : ℕ} (hi : ‖m.2.2 i‖ = 1)
    (hj : ‖m.2.2 j‖ = 1) (hij : m.2.2 i ≠ m.2.2 j) (hxi : m.2.2 i ≠ m.2.1) (hxj : m.2.2 j ≠ m.2.1) :
    ∃ a : S07.Side, 0 < between m i a j ∧ between m i a j < coordinate a (P1860.sides (P1904.mark i m)) := by
  have a1 := P1860.arcs_of hs H hi hj hij rfl
  have a2 := P1860.arcs_of hs H hi hx hxi rfl
  have l1 := P468.label_coord hs H (a := m.2.2 i) hi (x := m.2.2 j) hj
  have l2 := P468.label_coord hs H (a := m.2.2 i) hi (x := m.2.1) hx
  have l3 := P468.label_coord hs H (a := m.2.2 i) hi (x := m.2.2 i) hi
  rw [P1860.turn_self hs H hi] at l3
  have r1 : S04.lengthTurn (m.1.2.2 : Measure ℂ) (m.2.2 i) (m.2.2 j) ∈ Ico (0 : ℝ) 1 := by
    have e := P468.coord_change hs H hi hi hj
    rw [P1860.turn_self hs H hi, sub_zero] at e
    rw [e]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  generalize S04.lengthTurn (m.1.2.2 : Measure ℂ) (m.2.2 i) (m.2.2 j) = p at *
  generalize S04.lengthTurn (m.1.2.2 : Measure ℂ) (m.2.2 i) m.2.1 = q at *
  have hp0 : p ≠ 0 := fun h => hij (by rw [← l1, h, l3])
  have hpq : p ≠ q := fun h => hxj (by rw [← l1, h, l2])
  have hp : 0 < p := lt_of_le_of_ne r1.1 hp0.symm
  rcases lt_or_gt_of_ne hpq with h | h
  · refine ⟨.right, ?_, ?_⟩
    · show 0 < arc _ _ _; rw [a1.1]; exact mul_pos hs hp
    · show arc _ _ _ < arc _ _ _; rw [a1.1]; exact (mul_lt_mul_iff_right₀ hs).2 h |>.trans_eq a2.1.symm
  · refine ⟨.left, ?_, ?_⟩
    · show 0 < arc _ _ _; rw [a1.2]; exact mul_pos hs (sub_pos.2 r1.2)
    · show arc _ _ _ < arc _ _ _; rw [a1.2]; exact ((mul_lt_mul_iff_right₀ hs).2 (sub_lt_sub_left h 1)).trans_eq a2.2.symm

namespace Fan
variable {m : MarkSample} {c : ℝ} {J : Fld dWin} (F : Fan m c J)
include F
variable {i j n n' : ℕ} {x x' : PinchDisk S05.D} {t t' T T' : ℝ≥0}

theorem cut_time (C : Cut m c J i j n x t T) (C' : Cut m c J i j n' x' t' T') : T = T' :=
  eq_of_forall_lt_iff fun _ => (F.cut_iff C).symm.trans (F.cut_iff C')

/-- At the separation the branch jumps strictly over the other target. -/
theorem stay_at (hij : i ≠ j) (C : Cut m c J i j n x t T) :
    ∃ σ, IsJump (branchPath (br m c J i)) (T, σ) ∧ sideJump (branchPath (br m c J i)) σ T < 0 ∧ Stay m c J i (T, σ) j := by
  obtain ⟨s, hs, H⟩ := F.len
  have hne : m.2.2 i ≠ m.2.2 j := fun h => hij (F.inj h)
  obtain ⟨a, h1, h2⟩ := side_of hs H (F.marks i).1 (F.circle i) (F.circle j) hne (F.marks i).2.2.symm (F.marks j).2.2.symm
  have S := F.sol i
  have hz : sidePath (branchPath (br m c J i)) a 0 = coordinate a (P1860.sides (P1904.mark i m)) := by
    have : (branchPath (br m c J i)).2.val 0 = P1860.sides (P1904.mark i m) := S.fine.zero
    unfold sidePath; rw [this]
  obtain ⟨k1, k2, k3, k4⟩ := label_crossed (b := br m c J i) (a := a) (u := between m i a j) (y := m.2.2 j) (T := T) S.fine.corner S.fine.contacts S.fine.matched
    h1 (by rw [hz]; exact h2) (P1904.point_between (h := J) hs H (F.circle j) (F.circle i) hne a) (fun q hq => F.trunk_ne hij q hq) (by
      intro q a' k p hk hp
      obtain ⟨n', x', hx', e, h3, -, h5⟩ := F.of_piece i hk
      have hcut := (P100.raw_iff.1 hx').1
      obtain ⟨n₁, hn₁, -⟩ := P229.component_mem hk
      have hroot : k.disk.2 ∈ S04.boundaryCircle := by
        rw [e]; exact (P112.pinch_run (F.marks i) (F.fair i).1 (F.fair i).2 hx').2.2.1
      have hq : k.prime p ∈ S04.boundaryCircle := by rw [offspring_prime hn₁]; exact P91.label_mem _ hroot _
      have hch : P112.Cht (bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n')) k.chart := by
        rw [e, (P100.raw_iff.1 hx').2.2]; exact hcut.chart (F.marks i) (F.fair i)
      have hy : m.2.2 j ∈ closure (bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n')) := by
        rw [← hp]; exact hch.bdry hq
      obtain ⟨t', C'⟩ := F.cut_of_near hij hx' hy
      rw [h3] at C'
      exact ⟨F.cut_time C' C, by rw [e]; exact C'.neg⟩)
  exact ⟨a, k1, k2, k3, k4⟩

/-- Who stays on a disk is separated there. -/
theorem cut_of_stay {e : ℝ≥0 × S07.Side} (he : IsJump (branchPath (br m c J i)) e) (hS : Stay m c J i e j) :
    i ≠ j ∧ ∃ n x t, Cut m c J i j n x t e.1 := by
  obtain ⟨s, hs, H⟩ := F.len
  have S : P1904.Fine (S44.signedSample (c * heightGap) (P1904.mark i m, J)) := (F.solid i).fine
  have hc := P1904.crossing_of S.corner he hS
  have hu : 0 < between m i e.2 j := (P1904.side_nonneg S.corner e.2 e.1).trans_lt hc.2.1
  have hij : i ≠ j := fun he => by
    subst he
    rw [P1904.between_self hs H (F.circle i)] at hu; exact lt_irrefl _ hu
  refine ⟨hij, ?_⟩
  have hne : m.2.2 i ≠ m.2.2 j := fun h => hij (F.inj h)
  obtain ⟨R⟩ := P980.crossingChild_exists (c := c * heightGap) (w := P1904.inp m J i) S.matched hc
  have hrim := P1904.crossed_rim S hu hc R
  have hpt : (parentComponent (P1904.mark i m)).point (toBool e.2) (between m i e.2 j) = m.2.2 j :=
    P1904.point_between (h := J) hs H (F.circle j) (F.circle i) hne e.2
  rw [show (parentComponent (P1904.mark i m, J).1).point (toBool e.2) (between m i e.2 j) = m.2.2 j from hpt] at hrim
  obtain ⟨t, C⟩ := F.cut_of_near hij R.raw_eq hrim
  have ht : (quantumClock 2 (P1904.mark i m) (gm m c J i) R.raw.time).toNNReal = e.1 := by
    have := R.time_eq
    rw [R.pinched] at this; exact this
  rw [ht] at C
  exact ⟨_, _, _, C⟩

theorem exists_split : ∃ τ, Split m c J τ := by
  have h : ∀ i j, ∃ T, i ≠ j → ∃ n x t, Cut m c J i j n x t T := fun i j => by
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨n, x, t, T, C⟩ := F.exists_cut hij
      exact ⟨T, fun _ => ⟨n, x, t, C⟩⟩
  choose τ hτ using h
  refine ⟨τ, fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_, fun i j hij H hH => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j e he hS => ?_,
    fun i j k hij hik hjk e => ?_, fun i => (F.sol i).fine.corner,
    fun i e e' k k' h h' hne => ?_, fun i σ q => ?_⟩
  · obtain ⟨n, x, t, C⟩ := hτ i j hij; exact (F.cut_pos C).1
  · obtain ⟨n, x, t, C⟩ := hτ i j hij; exact (F.cut_pos C).2
  · by_cases hij : i = j
    · rw [hij]
    · obtain ⟨n, x, t, C⟩ := hτ i j hij
      obtain ⟨n', x', t', C'⟩ := hτ j i (Ne.symm hij)
      exact F.cut_symm C C'
  · obtain ⟨n, x, t, C⟩ := hτ i j hij; exact (F.cut_iff C).2 hH
  · obtain ⟨n, x, t, C⟩ := hτ i j hij; exact F.apart C
  · obtain ⟨n, x, t, C⟩ := hτ i j hij; exact F.stay_at hij C
  · obtain ⟨hij, n, x, t, C⟩ := F.cut_of_stay he hS
    obtain ⟨n', x', t', C'⟩ := hτ i j hij
    exact ⟨hij, F.cut_time C' C⟩
  · obtain ⟨n, x, t, C⟩ := hτ i j hij
    obtain ⟨n', x', t', C'⟩ := hτ i k hik
    obtain ⟨n₁, x₁, t₁, D⟩ := hτ j k hjk
    exact F.cut_later hij C (e ▸ C') D
  · obtain ⟨n, x, hx, a1, a2, a3, a4⟩ := F.of_piece i h.2
    obtain ⟨n', x', hx', b1, b2, b3, b4⟩ := F.of_piece i h'.2
    have hnn : n ≠ n' := fun hn => by
      subst hn
      obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
      obtain rfl : k = k' := a1.trans b1.symm
      exact hne (Prod.ext (a2.symm.trans b2) (P230.toBool_inj (a3.symm.trans b3)))
    show Disjoint (k.chart '' Metric.ball 0 1) (k'.chart '' Metric.ball 0 1)
    rw [a4, b4]
    exact P149.rawCut_regions_disjoint hx hx' hnn
  · unfold pieceB
    cases hk : jumpComponent (br m c J i) q σ with
    | none => exact empty_subset _
    | some k =>
      obtain ⟨n, x, hx, -, -, -, h5⟩ := F.of_piece i hk
      exact h5.trans_subset (P100.raw_iff.1 hx).1.sub

end Fan

/-- **Times of separation, almost surely.** -/
theorem split_ae (h5 : S44.P5_3) (hx : S44.P5_3_mixed) (hd : S44.Q13_dense) (hc : S44.Q17_clock) (hf : S44.Q13_fork) :
    OnFresh fun m c J => ∃ τ, Split m c J τ := fun P hP c => (fan_ae h5 hx hd hc hf P hP c).mono fun _ F => F.exists_split

end CriticalFK.P2037
#print axioms CriticalFK.P2037.split_ae
