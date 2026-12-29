import CriticalFK.P2005Pair
import CriticalFK.P2005Dense
import CriticalFK.P472Links

/-! P2005, part 3: **all branches of one fresh disk** (`Fan`): what `P1553.Finish` needs, in the chart of the disk. Almost every fresh disk has it (`fan_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2005
open S07 P1862
open S10 (childDomain heightGap MarkSample)

namespace Disk
variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}
variable (Y : Disk d c x y h) {i j : ℕ}
include Y

/-- The order of the cuts of i and the piece of j which carries the target i. -/
theorem before {e e' : ℝ≥0 × S07.Side} {k k' : S05.PinchDisk S05.D} (hk : Piece (d, x, y) c h j e k) (hS : Stay (d, x, y) c h j e i)
    (hlt : e'.1 < e.1) (hk' : Piece (d, x, y) c h i e' k') : Disjoint (childDomain k') (childDomain k) := by
  obtain ⟨s, hs, H⟩ := Y.len
  have F := Y.fine j
  have F' := Y.fine i
  have hR : CornerRegular (branchPath (br (d, x, y) c h j)) := F.corner
  have hc := P1904.crossing_of hR hk.1 hS
  have hu : 0 < between (d, x, y) j e.2 i := (P1904.side_nonneg hR e.2 e.1).trans_lt hc.2.1
  have hne : y j ≠ y i := fun he => by
    have hij : i = j := by by_contra k; exact Y.ne i j k he.symm
    subst hij
    rw [P1904.between_self (m := (d, x, y)) hs H (Y.unit i)] at hu; exact lt_irrefl _ hu
  obtain ⟨R⟩ := P980.crossingChild_exists (c := c * heightGap) (w := P1904.inp (d, x, y) h j) F.matched hc
  have hRk : R.ch = k := Option.some.inj (R.selected.symm.trans hk.2)
  have hrim := P1904.crossed_rim F hu hc R
  have hpt : (parentComponent (P1904.mark j (d, x, y))).point (toBool e.2) (between (d, x, y) j e.2 i) = y i :=
    P1904.point_between (m := (d, x, y)) (h := h) hs H (Y.unit i) (Y.unit j) hne e.2
  rw [show (parentComponent (P1904.mark j (d, x, y), h).1).point (toBool e.2) (between (d, x, y) j e.2 i) = y i from hpt] at hrim
  obtain ⟨n', hn', ht', -⟩ := P229.component_mem hk'.2
  obtain ⟨raw', hr', rfl⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 (P1904.mark i (d, x, y)) (S44.geo (c * heightGap) x (y i) h) n').map
    (S05.pinchChild 2 (P1904.mark i (d, x, y)) (S44.geo (c * heightGap) x (y i) h)) = some k' from hn')
  have ht : (S05.quantumClock 2 (P1904.mark j (d, x, y)) (S44.geo (c * heightGap) x (y j) h) R.raw.time).toNNReal = e.1 := by
    have := R.time_eq
    rw [R.pinched] at this; exact this
  have hq : S05.quantumClock 2 (P1904.mark i (d, x, y)) (S44.geo (c * heightGap) x (y i) h) raw'.time <
      S05.quantumClock 2 (P1904.mark j (d, x, y)) (S44.geo (c * heightGap) x (y j) h) R.raw.time := by
    by_contra hn
    have h1 := Real.toNNReal_mono (not_lt.1 hn)
    rw [ht] at h1
    exact absurd (h1.trans_eq ht') (not_le.2 hlt)
  have h1 := nest_early (d := P1904.mark j (d, x, y)) (e := P1904.mark i (d, x, y)) rfl F.marks F'.marks F.fair F'.fair F.ends F'.ends rfl rfl
    (Y.fork j i hne) F'.mono R.raw_eq hrim hr' hq
  have hch : k.chart = R.raw.chart := by rw [← hRk, R.pinched]; rfl
  show Disjoint (raw'.chart '' IGBlueprint.D) (k.chart '' IGBlueprint.D)
  rw [hch]; exact h1

theorem after {e e' : ℝ≥0 × S07.Side} {k k' : S05.PinchDisk S05.D} (hk : Piece (d, x, y) c h j e k) (hS : Stay (d, x, y) c h j e i)
    (hlt : e.1 < e'.1) (hk' : Piece (d, x, y) c h i e' k') : childDomain k' ⊆ childDomain k :=
  P1904.nested (m := (d, x, y)) Y.unit (fun a b he => by by_contra k; exact Y.ne a b k he) Y.fork Y.fine Y.len hk hS hlt hk'

theorem off {e : ℝ≥0 × S07.Side} {k : S05.PinchDisk S05.D} (hk : Piece (d, x, y) c h j e k) :
    Disjoint (childDomain k) (P212.FS c x y h j) ∧ (childDomain k).Nonempty ∧ ∀ z ∈ childDomain k, P212.piece (P212.FS c x y h j) z = childDomain k := by
  obtain ⟨n, hn, -⟩ := P229.component_mem hk.2
  obtain ⟨a1, a2⟩ := P1905.child_piece Y.ctx (show (S10.fullFanBranch d c x (y j) h).exploration.offspring n = some k from hn)
  exact ⟨disjoint_left.2 fun w hw => (a1 hw).2, (nonempty_ball.2 one_pos).image _, a2⟩

/-- **Both branches cut the other target off at one time.** -/
theorem same_time {e e₀ : ℝ≥0 × S07.Side} {k k₀ : S05.PinchDisk S05.D} (hk : Piece (d, x, y) c h j e k)
    (hS : Stay (d, x, y) c h j e i) (hm : ¬ Disjoint (childDomain k) (P212.FS c x y h i)) (hk₀ : Piece (d, x, y) c h i e₀ k₀)
    (hS₀ : Stay (d, x, y) c h i e₀ j) (hm₀ : ¬ Disjoint (childDomain k₀) (P212.FS c x y h j)) : e₀.1 = e.1 := by
  rcases lt_trichotomy e₀.1 e.1 with hl | hl | hl
  · exact absurd ((Y.off hk₀).1.mono_left (Y.after hk₀ hS₀ hl hk)) hm
  · exact hl
  · exact absurd ((Y.off hk).1.mono_left (Y.after hk hS hl hk₀)) hm₀

/-- **Up to the cut** the pieces of the branch i are disjoint from the piece of j which carries the target i; and the branch i lives longer. -/
theorem early {e : ℝ≥0 × S07.Side} {k : S05.PinchDisk S05.D} (hk : Piece (d, x, y) c h j e k) (hn : ¬ 0 < sideJump (branchPath (br (d, x, y) c h j)) e.2 e.1)
    (hS : Stay (d, x, y) c h j e i) : (e.1 : ℝ≥0∞) < (branchPath (br (d, x, y) c h i)).1 ∧
      ∀ e' k', Piece (d, x, y) c h i e' k' → e'.1 ≤ e.1 → Disjoint (childDomain k') (childDomain k) := by
  have X := Y.ctx
  have hm := (P1905.stay_meets X Y.full Y.ne hk hn hS).2
  have hij : i ≠ j := by rintro rfl; exact hm (Y.off hk).1
  obtain ⟨e₀, k₀, hk₀, -, hS₀, hm₀⟩ := Y.stay_ex hij.symm
  have ht := Y.same_time hk hS hm hk₀ hS₀ hm₀
  refine ⟨ht ▸ hk₀.1.2.1, fun e' k' hk' hle => ?_⟩
  rcases hle.lt_or_eq with hl | hl
  · exact Y.before hk hS hl hk'
  have hs : e' = e₀ := by
    refine Prod.ext (hl.trans ht.symm) ?_
    have h1 := hk'.1.2.2
    have h2 := hk₀.1.2.2
    rw [hl] at h1; rw [ht] at h2
    have h3 := (Y.fine i).corner.2.2.2.2.2.2 e.1
    change sideJump (branchPath (br (d, x, y) c h i)) .left e.1 = 0 ∨ sideJump (branchPath (br (d, x, y) c h i)) .right e.1 = 0 at h3
    generalize e'.2 = a at h1
    generalize e₀.2 = b at h2
    cases a <;> cases b
    · rfl
    · exact (h3.elim h1 h2).elim
    · exact (h3.elim h2 h1).elim
    · rfl
  subst hs
  obtain rfl : k' = k₀ := Option.some.inj (hk'.2.symm.trans hk₀.2)
  by_contra hd
  obtain ⟨z, z1, z2⟩ := not_disjoint_iff.1 hd
  obtain ⟨A, V, W, hA⟩ := P212.apart_found (X.on i) (X.on j) X.loops (X.sep _ _ hij)
  have zi : z ∉ P212.FS c x y h i := disjoint_left.1 (Y.off hk').1 z1
  have zj : z ∉ P212.FS c x y h j := disjoint_left.1 (Y.off hk).1 z2
  have zD : z ∈ IGBlueprint.D := by
    obtain ⟨n, hn, -⟩ := P229.component_mem hk.2
    exact ((P1905.child_piece X (show (S10.fullFanBranch d c x (y j) h).exploration.offspring n = some k from hn)).1 z2).1
  rcases hA.beat zD zi zj with t | t
  · exact hm (by rwa [(Y.off hk).2.2 z z2] at t)
  · exact hm₀ (by rwa [(Y.off hk').2.2 z z1] at t)

end Disk

/-- **What the branches of one disk with its targets do.** -/
structure Fan (m : MarkSample) (c : ℝ) (h : Fld dWin) : Prop where
  corner : ∀ j, CornerRegular (branchPath (br m c h j))
  run : ∀ j, P1860.NiceRun (br m c h j)
  clock : ∀ j, IntrinsicClock (branchPath (br m c h j))
  matched : ∀ j, MatchedJumps (br m c h j)
  stay : ∀ i j, i ≠ j → ∃ e, IsJump (branchPath (br m c h j)) e ∧ Stay m c h j e i
  avoid : ∀ i j, i ≠ j → ∀ t : ℝ≥0, (t : ℝ≥0∞) < (branchPath (br m c h j)).1 → completedTrunk (br m c h j) t ≠ m.2.2 i
  early : ∀ i j e k, Piece m c h j e k → ¬ 0 < sideJump (branchPath (br m c h j)) e.2 e.1 → Stay m c h j e i →
    (e.1 : ℝ≥0∞) < (branchPath (br m c h i)).1 ∧ ∀ e' k', Piece m c h i e' k' → e'.1 ≤ e.1 → Disjoint (childDomain k') (childDomain k)
  inside : ∀ j e k, Piece m c h j e k → IsPreconnected (childDomain k) ∧ childDomain k ⊆ ball 0 1 ∧ IsOpen (childDomain k)
  fills : ∀ j (O : Set ℂ), IsOpen O → (O ∩ ball 0 1).Nonempty → ∃ e k, Piece m c h j e k ∧ (O ∩ childDomain k).Nonempty

theorem Disk.inside {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin} (Y : Disk d c x y h) {j : ℕ} {e : ℝ≥0 × S07.Side}
    {k : S05.PinchDisk S05.D} (hk : Piece (d, x, y) c h j e k) :
    IsPreconnected (childDomain k) ∧ childDomain k ⊆ ball 0 1 ∧ IsOpen (childDomain k) := by
  obtain ⟨-, ⟨z, hz⟩, h3⟩ := Y.off hk
  obtain ⟨n, hn, -⟩ := P229.component_mem hk.2
  refine ⟨h3 z hz ▸ P212.piece_conn _ _, fun w hw => ?_, h3 z hz ▸ (isOpen_ball.sdiff (Y.ctx.tour j).found_closed).connectedComponentIn⟩
  exact ((P1905.child_piece Y.ctx (show (S10.fullFanBranch d c x (y j) h).exploration.offspring n = some k from hn)).1 hw).1

theorem Disk.avoid {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin} (Y : Disk d c x y h) {i j : ℕ} (hij : i ≠ j) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (branchPath (br (d, x, y) c h j)).1) : completedTrunk (br (d, x, y) c h j) t ≠ y i := by
  obtain ⟨e, k, hk, hn, hS, -⟩ := Y.stay_ex hij
  obtain ⟨H, g, hg, E, hP⟩ := Y.full j
  have hbr : br (d, x, y) c h j = S07.cutReadout 2 (((d, x), y j), g) := P472.same_run (d := ((d, x), y j)) hg
  obtain ⟨hj, hc⟩ := hk
  unfold Stay at hS
  rw [hbr] at hj hc hn hS ht ⊢
  have hbet : between (d, x, y) j e.2 i = P1905.hgt (d.2.2 : Measure ℂ) (y j) e.2 (y i) := by
    obtain ⟨t, a⟩ := e; cases a <;> rfl
  rw [hbet] at hS
  exact (P1905.on_rim E hP hj hn hc (Y.unit i) (Y.ne i j hij) hS.1 hS.2).2 t ht

end CriticalFK.P2005
