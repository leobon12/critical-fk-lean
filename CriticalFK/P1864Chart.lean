import CriticalFK.P231Node
import CriticalFK.P231Charts
import CriticalFK.P231Glue
import CriticalFK.K13Defs

/-! P1864: **change of chart of one caller by a Möbius map of the disk.** Two callers of two explorations with the same region on the sphere and the
same real field have charts `f` and `f ∘ m`, `m` an automorphism of the disk (`exists_change`). Branches in corresponding marked disks have the same
length path, trunk and cut disks on the sphere: `branch_scalar` if the scalar fields correspond too (one field J'), `branch_similar` if only the
geometries correspond (two fields with the same loops). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open P231 S05 S11
open S04 (DiskAut autMap)
open S07 (MatchedJumps branchPath IsJump)
open P100 (Cov)

/-- Two branches, seen through the charts f and f', are the same: length path, trunk at the jumps, disks which are cut off. -/
def SameSeen (b b' : S07.CriticalBranch) (f f' : ℂ → Sph) : Prop :=
  branchPath b = branchPath b' ∧ ∀ (t : ℝ≥0) (s : S07.Side), IsJump (branchPath b) (t,s) →
    f (b.exploration.geometry.trunk t) = f' (b'.exploration.geometry.trunk t) ∧
    ∀ c c', S07.jumpComponent b t s = some c → S07.jumpComponent b' t s = some c' →
      c.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 ∧ c'.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 ∧
      f '' (c.chart '' Metric.ball 0 1) = f' '' (c'.chart '' Metric.ball 0 1)

section
variable {c c' : ℝ} {A : DiskAut} {d d' : MarkedD} {J J' : Fld dWin} {k : ℝ≥0}

theorem path_similar (h : GoodNode c d J) (h' : GoodNode c' d' J') (k1 : Cov 2 A k d d') (k2 : Similar k (gm c d J) (gm c' d' J')) :
    branchPath (S44.branchInField d c J) = branchPath (S44.branchInField d' c' J') := by
  have s1 := h.sound.regap h.proper
  have s2 := h'.sound.regap h'.proper
  have r := s1.twin s2 k1 k2.scaled
  have e : branchPath (S07.cutReadout 2 (d, regap (gm c d J))) = branchPath (S07.cutReadout 2 (d', regap (gm c' d' J'))) :=
    Prod.ext r.duration (Subtype.ext (funext fun t => congrArg (fun z : S05.LengthPath => z.val t) (s1.lengths_eq s2 k1 k2.scaled)))
  exact (path_regap h.proper).symm.trans (e.trans (path_regap h'.proper))

/-- Corresponding cut disks. -/
theorem cut_similar (h : GoodNode c d J) (h' : GoodNode c' d' J') (k1 : Cov 2 A k d d') (k2 : Similar k (gm c d J) (gm c' d' J')) {n : ℕ}
    {ch : PinchDisk S05.D} (hc : (S44.branchInField d c J).exploration.offspring n = some ch) :
    ∃ n' ch', (S44.branchInField d' c' J').exploration.offspring n' = some ch' ∧ ch.time = ch'.time ∧ ch.side = ch'.side ∧
      MoT.Conf ch.chart dWin dWin ∧ MoT.Conf ch'.chart dWin dWin ∧
      ∃ θ : DiskAut, ∀ z : ℂ, ‖z‖ ≤ 1 → ch.chart (autMap θ z) = autMap A (ch'.chart z) := by
  have s1 := h.sound.regap h.proper
  have s2 := h'.sound.regap h'.proper
  have r := s1.twin s2 k1 k2.scaled
  have o1 : (S44.branchInField d c J).exploration.offspring = (pinchRun 2 d (regap (gm c d J))).offspring := (offspring_regap h.proper).symm
  have o2 : (S44.branchInField d' c' J').exploration.offspring = (pinchRun 2 d' (regap (gm c' d' J'))).offspring := (offspring_regap h'.proper).symm
  rw [o1] at hc
  rw [o2]
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d _ n).map _ = some ch from hc)
  obtain ⟨n', x', hx', -, M⟩ := r.partner hx
  obtain ⟨θ, t1, -, -⟩ := M.chart
  refine ⟨n', pinchChild 2 d' (regap (gm c' d' J')) x', show (rawCut 2 d' _ n').map _ = _ by rw [hx']; rfl, ?_, M.side, (raw_conf h.marks s1.fin hx).1, (raw_conf h'.marks s2.fin hx').1, θ, t1⟩
  show (quantumClock 2 d (regap (gm c d J)) x.time).toNNReal = (quantumClock 2 d' (regap (gm c' d' J')) x'.time).toNNReal
  rw [M.time, r.clock]

theorem component_spec {b : S07.CriticalBranch} {t : ℝ≥0} {s : S07.Side} {x : PinchDisk S05.D} (h : S07.jumpComponent b t s = some x) :
    ∃ n, b.exploration.offspring n = some x ∧ x.time = t ∧ x.side = S07.toBool s := by
  unfold S07.jumpComponent at h
  split_ifs at h with h1
  obtain ⟨y, h2, h3⟩ := Nat.find_spec h1
  rw [h] at h2
  exact ⟨_, h, (Option.some.inj h2) ▸ h3⟩

theorem conf_ball {φ : ℂ → ℂ} (h : MoT.Conf φ dWin dWin) : φ '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  exact mem_ball_zero_iff.2 (P88.mem_disk.1 (h.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 hz))))

/-- **Corresponding geometries show the same branch.** The constants and scalar fields may be different. -/
theorem branch_similar (h : GoodNode c d J) (h' : GoodNode c' d' J') (k1 : Cov 2 A k d d') (k2 : Similar k (gm c d J) (gm c' d' J'))
    {f f' : ℂ → Sph} (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f' z = f (autMap A z)) :
    SameSeen (S44.branchInField d c J) (S44.branchInField d' c' J') f f' := by
  have e := path_similar h h' k1 k2
  have g := same_branch_similar h.proper h'.proper h.sound h'.sound k1 k2 hf
  refine ⟨e, fun t s hj => ⟨(g.2 t hj.2.1).2.1, fun x x' hx hx' => ?_⟩⟩
  obtain ⟨n, a1, a2, a3⟩ := component_spec hx
  obtain ⟨n', b1, b2, b3⟩ := component_spec hx'
  obtain ⟨m, y, c1, c2, c3, c4, c5, θ, hθ⟩ := cut_similar h h' k1 k2 a1
  have hm : m = n' := (h'.matched.2 (t,s) (e ▸ hj)).unique ⟨y, c1, c2 ▸ a2, c3 ▸ a3⟩ ⟨x', b1, b2, b3⟩
  subst hm
  obtain rfl : y = x' := Option.some.inj (c1.symm.trans b1)
  refine ⟨conf_ball c4, conf_ball c5, ?_⟩
  have hb : autMap θ '' Metric.ball 0 1 = Metric.ball 0 1 := P100.aut_image_D θ
  have e2 : x.chart '' Metric.ball 0 1 = (fun z => x.chart (autMap θ z)) '' Metric.ball 0 1 := by
    conv_lhs => rw [← hb]
    exact image_image _ _ _
  rw [e2, image_image, image_image]
  refine image_congr fun z hz => ?_
  have hz1 := mem_ball_zero_iff.1 hz
  have hy := conf_ball c5 (mem_image_of_mem _ hz)
  show f (x.chart (autMap θ z)) = f' (y.chart z)
  rw [hθ z hz1.le, hf _ (Metric.ball_subset_closedBall hy)]

/-- **Corresponding scalar fields show the same branch.** -/
theorem branch_scalar (h : GoodNode c d J) (h' : GoodNode c d' J') (m : Match A d d' J J')
    {f f' : ℂ → Sph} (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f' z = f (autMap A z)) :
    SameSeen (S44.branchInField d c J) (S44.branchInField d' c J') f f' := by
  obtain ⟨k, k1, k2⟩ := m.similar h h'
  exact branch_similar h h' k1 k2 hf
end

/-! ### Two callers with one region -/

section
open K13

/-- The chart of a caller fits its domain. -/
theorem fits_of {σ : Slice} {n : ℕ} (h : ValidQuantumChart depth (alone σ).1 0 n) : P223.Fits (quantum σ n) (caller σ n).node.domain :=
  fits_slot h

theorem mem_region {σ : Slice} {n : ℕ} (h : ValidQuantumChart depth (alone σ).1 0 n) {z : ℂ} :
    pt z ∈ callerRegion (alone σ) 0 n ↔ z ∈ points (caller σ n).node.domain := (fits_of h).mem_iff

/-- The region determines the domain. -/
theorem domain_eq {σ σ' : Slice} {n n' : ℕ} (h : ValidQuantumChart depth (alone σ).1 0 n) (h' : ValidQuantumChart depth (alone σ').1 0 n')
    (e : callerRegion (alone σ) 0 n = callerRegion (alone σ') 0 n') : (caller σ n).node.domain = (caller σ' n').node.domain := by
  refine SetLike.ext fun z => ?_
  show z ∈ points _ ↔ z ∈ points _
  rw [← mem_region h, ← mem_region h', e]

/-- **The change of chart.** One region and one real field: the charts are `f` and `f ∘ m`, and the disks correspond. -/
theorem exists_change {σ σ' : Slice} {n n' : ℕ} (h : ValidQuantumChart depth (alone σ).1 0 n) (h' : ValidQuantumChart depth (alone σ').1 0 n')
    (e : callerRegion (alone σ) 0 n = callerRegion (alone σ') 0 n') (hr : σ.1.2.1 = σ'.1.2.1) :
    ∃ A : DiskAut, ChartsVia A (quantum σ n).embed (quantum σ' n').embed ∧
      unitField 2 (quantum σ' n').disk = MoT.chg 2 dWin (autMap A) (unitField 2 (quantum σ n).disk) := by
  have f1 := fits_of h
  have f2 := fits_of h'
  rw [← domain_eq h h' e] at f2
  obtain ⟨A, hA⟩ := exists_relative f2 f1
  refine ⟨A, hA, ?_⟩
  have := reading_eq f1 f2 hA 2 le_top le_top (c := 0) (L := σ.1.2.1) (L' := σ'.1.2.1)
    (by rw [Q_two]; exact h.2.2) (by rw [Q_two]; exact h'.2.2) (by rw [hr, IGBlueprint.Lib.N25_2Pin.shift_zero])
  rwa [IGBlueprint.Lib.N25_2Pin.shift_zero] at this

/-- Marks with the same image on the sphere correspond. -/
theorem mark_change {σ σ' : Slice} {n n' : ℕ} (h : ValidQuantumChart depth (alone σ).1 0 n) {A : DiskAut}
    (hA : ChartsVia A (quantum σ n).embed (quantum σ' n').embed) {x y : ℂ} (hx : x ∈ S04.boundaryCircle) (hy : y ∈ S04.boundaryCircle)
    (e : (quantum σ n).embed x = (quantum σ' n').embed y) : autMap A y = x :=
  mark_eq hA h.2.1 (le_of_eq hx) (le_of_eq hy) e

end
end CriticalFK.P1864
