import CriticalFK.P469PlanDefs
import CriticalFK.P229Segment

/-! P766: proposed text for `S05.lengthReadout` at the critical value: the length path read from the cut disks.
It starts at the split of the marked disk itself and moves by the limits of the sums of the signed perimeters of the disks which are cut off.
No boundary measure of a remaining domain is read. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766
open S05 S07

/-! ## The proposed text -/

/-- The split of a marked disk, in its own boundary measure. -/
def ownSplit (d : MarkedD) : Split :=
  let x := (S04.arcMeasure (d.1.1.2.2 : Measure ℂ) d.1.2 d.2 univ).toReal
  (x, ((d.1.1.2.2 : Measure ℂ) univ).toReal - x)

/-- The disks of one side, larger than `δ`, which are cut off up to the quantum time `t`. -/
def cutsUpTo (γ : ℝ) (d : MarkedD) (g : Geometry) (i : Bool) (t : ℝ≥0) (δ : ℝ) : Set ℕ :=
  {n | ∃ x, rawCut γ d g n = some x ∧ x.side = i ∧ (quantumClock γ d g x.time).toNNReal ∈ Ioc 0 t ∧ δ < x.perimeter}

/-- The sum of their perimeters, with the sign of the jump. -/
def cutSum (γ : ℝ) (d : MarkedD) (g : Geometry) (i : Bool) (t : ℝ≥0) (δ : ℝ) : ℝ :=
  ∑ᶠ n ∈ cutsUpTo γ d g i t δ, (rawCut γ d g n).elim 0 fun x => if x.positive then x.perimeter else -x.perimeter

def jumpFun (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0) : Split :=
  if (t : ℝ≥0∞) < duration γ d g then
    ownSplit d + (limUnder (𝓝[>] (0 : ℝ)) (cutSum γ d g false t), limUnder (𝓝[>] (0 : ℝ)) (cutSum γ d g true t)) else 0

/-- **Proposed text of `S05.lengthReadout` at `γ = 2`.** -/
def jumpReadout (γ : ℝ) (d : MarkedD) (g : Geometry) : LengthPath :=
  if h : IsCadlag (jumpFun γ d g) then ⟨jumpFun γ d g, h⟩ else constantLengths 0

theorem jumpReadout_of {γ : ℝ} {d : MarkedD} {g : Geometry} {z : LengthPath} (h : ∀ t, jumpFun γ d g t = z.val t) :
    jumpReadout γ d g = z := by
  have e : jumpFun γ d g = z.val := funext h
  unfold jumpReadout
  rw [dite_eq_left (by rw [e]; exact z.2)]
  exact Subtype.ext e

/-! ## The path which has the cut disks as jumps -/

/-- The branch with another length path. -/
def withPath (b : CriticalBranch) (v : CornerPath) : CriticalBranch :=
  { b with exploration := { b.exploration with lengths := v.2, lifetime := v.1 } }

theorem withPath_path (b : CriticalBranch) (v : CornerPath) : branchPath (withPath b v) = v := rfl
theorem withPath_offspring (b : CriticalBranch) (v : CornerPath) :
    (withPath b v).exploration.offspring = b.exploration.offspring := rfl
theorem withPath_self (b : CriticalBranch) : withPath b (branchPath b) = b := rfl

theorem toBool_inj : Function.Injective S07.toBool := by
  intro a b h; cases a <;> cases b <;> simp_all [S07.toBool]

variable {d : MarkedD} {g : Geometry} {v : CornerPath}

theorem cut_offspring {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    (withPath (cutReadout 2 (d, g)) v).exploration.offspring n = some (pinchChild 2 d g x) := by
  change (rawCut 2 d g n).map (pinchChild 2 d g) = _
  rw [hx]; rfl

/-- Every cut disk is a jump with its signed size. -/
theorem cut_jump (hM : MatchedJumps (withPath (cutReadout 2 (d, g)) v)) {n : ℕ} {x : PinchDisk S05.D}
    (hx : rawCut 2 d g n = some x) : ∃ a, toBool a = x.side ∧ IsJump v ((quantumClock 2 d g x.time).toNNReal, a) ∧
      0 < x.perimeter ∧ x.perimeter = |sideJump v a (quantumClock 2 d g x.time).toNNReal| ∧
      (if x.positive then x.perimeter else -x.perimeter) = sideJump v a (quantumClock 2 d g x.time).toNNReal := by
  obtain ⟨a, h1, h2, h3, h4⟩ := hM.1 n _ (cut_offspring hx)
  change x.perimeter = |sideJump v a (quantumClock 2 d g x.time).toNNReal| at h3
  change x.positive = true ↔ 0 < sideJump v a (quantumClock 2 d g x.time).toNNReal at h4
  refine ⟨a, h1, h2, ?_, h3, ?_⟩
  · rw [h3]; exact abs_pos.2 h2.2.2
  · by_cases hp : x.positive = true
    · rw [ite_eq_left hp, h3, abs_of_pos (h4.1 hp)]
    · rw [ite_eq_right hp, h3, abs_of_nonpos (not_lt.1 (mt h4.2 hp)), neg_neg]

/-- Every jump is one cut disk. -/
theorem jump_cut (hM : MatchedJumps (withPath (cutReadout 2 (d, g)) v)) {u : ℝ≥0} {a : S07.Side} (hj : IsJump v (u, a)) :
    ∃! n, ∃ x, rawCut 2 d g n = some x ∧ (quantumClock 2 d g x.time).toNNReal = u ∧ x.side = toBool a := by
  have e : ∀ n, (∃ c, (withPath (cutReadout 2 (d, g)) v).exploration.offspring n = some c ∧ c.time = u ∧ c.side = toBool a) ↔
      ∃ x, rawCut 2 d g n = some x ∧ (quantumClock 2 d g x.time).toNNReal = u ∧ x.side = toBool a := by
    intro n
    constructor
    · rintro ⟨c, hc, h1, h2⟩
      change (rawCut 2 d g n).map (pinchChild 2 d g) = some c at hc
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
      exact ⟨x, hx, h1, h2⟩
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨_, cut_offspring hx, h1, h2⟩
  obtain ⟨n, h1, h2⟩ := hM.2 _ hj
  exact ⟨n, (e n).1 h1, fun m hm => h2 m ((e m).2 hm)⟩

/-- The sum over the cut disks is the sum of the large jumps. -/
theorem cutSum_eq (hM : MatchedJumps (withPath (cutReadout 2 (d, g)) v)) (a : S07.Side) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < v.1) {δ : ℝ} (hδ : 0 < δ) :
    cutSum 2 d g (toBool a) t δ = P151.largeSum (sidePath v a) δ t := by
  let q : ℕ → ℝ≥0 := fun n => (rawCut 2 d g n).elim 0 fun x => (quantumClock 2 d g x.time).toNNReal
  have hq : ∀ {n x}, rawCut 2 d g n = some x → q n = (quantumClock 2 d g x.time).toNNReal := fun hx => by
    simp only [q, hx, Option.elim_some]
  refine finsum_mem_eq_of_bijOn q ⟨?_, ?_, ?_⟩ ?_
  · rintro n ⟨x, hx, hs, h1, h2⟩
    obtain ⟨b, c1, -, -, c4, -⟩ := cut_jump hM hx
    obtain rfl : b = a := toBool_inj (c1.trans hs)
    rw [hq hx]
    exact ⟨h1, c4 ▸ h2⟩
  · rintro n ⟨x, hx, hs, -⟩ m ⟨y, hy, hs', -⟩ e
    obtain ⟨b, c1, c2, -⟩ := cut_jump hM hx
    obtain rfl : b = a := toBool_inj (c1.trans hs)
    refine (jump_cut hM c2).unique ⟨x, hx, rfl, hs⟩ ⟨y, hy, ?_, hs'⟩
    rw [← hq hx, ← hq hy]; exact e.symm
  · rintro u ⟨h1, h2⟩
    change δ < |sideJump v a u| at h2
    have hj : IsJump v (u, a) := ⟨h1.1, (ENNReal.coe_le_coe.2 h1.2).trans_lt ht, fun h0 => by
      rw [h0, abs_zero] at h2; exact lt_asymm hδ h2⟩
    obtain ⟨n, ⟨x, hx, hu, hs⟩, -⟩ := jump_cut hM hj
    obtain ⟨b, c1, -, -, c4, -⟩ := cut_jump hM hx
    obtain rfl : b = a := toBool_inj (c1.trans hs)
    refine ⟨n, ⟨x, hx, hs, hu ▸ h1, ?_⟩, (hq hx).trans hu⟩
    rw [c4, hu]; exact h2
  · rintro n ⟨x, hx, hs, -⟩
    obtain ⟨b, c1, -, -, -, c5⟩ := cut_jump hM hx
    obtain rfl : b = a := toBool_inj (c1.trans hs)
    rw [hq hx, hx, Option.elim_some, c5]
    rfl

theorem cutSum_limit (hM : MatchedJumps (withPath (cutReadout 2 (d, g)) v)) (hR : P229.PathRecovery v) (a : S07.Side) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < v.1) :
    limUnder (𝓝[>] (0 : ℝ)) (cutSum 2 d g (toBool a) t) = sidePath v a t - sidePath v a 0 := by
  refine Tendsto.limUnder_eq (Metric.tendsto_nhds.2 fun η hη => ?_)
  filter_upwards [hR t ht a η hη, self_mem_nhdsWithin] with δ h (hδ : 0 < δ)
  rw [cutSum_eq hM a ht hδ, dist_comm, Real.dist_eq]
  exact h t le_rfl

/-- **The length path is read from the cut disks**: any path which starts at the split of the disk, vanishes after its life, has the cut disks
as its jumps, and is the limit of the symmetric sums of its jumps. -/
theorem jumpReadout_eq (hdur : duration 2 d g = v.1) (h0 : v.2.val 0 = ownSplit d)
    (hz : ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0)
    (hR : P229.PathRecovery v) (hM : MatchedJumps (withPath (cutReadout 2 (d, g)) v)) : jumpReadout 2 d g = v.2 := by
  refine jumpReadout_of fun t => ?_
  unfold jumpFun
  by_cases ht : (t : ℝ≥0∞) < v.1
  · rw [ite_eq_left (hdur ▸ ht), ← h0]
    have h1 := cutSum_limit hM hR .left ht
    have h2 := cutSum_limit hM hR .right ht
    change limUnder (𝓝[>] (0 : ℝ)) (cutSum 2 d g false t) = (v.2.val t).1 - (v.2.val 0).1 at h1
    change limUnder (𝓝[>] (0 : ℝ)) (cutSum 2 d g true t) = (v.2.val t).2 - (v.2.val 0).2 at h2
    rw [h1, h2]
    exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
  · rw [ite_eq_right (hdur ▸ ht), hz t (not_lt.1 ht)]

/-- **Nothing changes where the present path is right**: on every sample with the conclusions of `S44.Q15_path` (with the start and the
recovery, which hold for almost every path of `cornerLaw`) the proposed path is the present one, whichever present text is installed. -/
theorem jumpReadout_same (h0 : (lengthReadout 2 d g).val 0 = ownSplit d)
    (hreg : CornerRegular (branchPath (cutReadout 2 (d, g)))) (hR : P229.PathRecovery (branchPath (cutReadout 2 (d, g))))
    (hM : MatchedJumps (cutReadout 2 (d, g))) : jumpReadout 2 d g = lengthReadout 2 d g :=
  jumpReadout_eq (v := branchPath (cutReadout 2 (d, g))) rfl h0 hreg.2.2.2.2.2.1 hR hM

end CriticalFK.P766

#print axioms CriticalFK.P766.jumpReadout_eq
#print axioms CriticalFK.P766.jumpReadout_same
