import CriticalFK.P730Clock
import CriticalFK.P468LoopRoot
import MoT.S31B3C

/-! P730, part 3: the place of an odd disk on the trunk, and its chart in the plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P730
open P25 S44 P468

/-- An occupied disk of odd level, with everything that is known of the tree and the tour. -/
structure Site (ω : Om) (ψ : HField) (g : S05.Geometry) (s : Side) (σ : List ℕ) (k : ℕ) : Prop where
  loops : LoopMatch ω ψ
  geom : TreeGeometry ω
  pock : TreePockets ω
  tour : IsTour ψ g
  dom : LoopDomains ψ
  dis : DisjointRings ψ
  ne : σ ≠ []
  odd : ¬ Even σ.length
  occ : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)

/-- The chart of the bead, and the chart of the disk. -/
abbrev bt (ω : Om) (s : Side) (σ : List ℕ) : SphereMap := cuttingTree.ch (beadAddress s σ) ω
abbrev ct (ω : Om) (s : Side) (σ : List ℕ) (k : ℕ) : SphereMap := cuttingTree.ch ((s, k) :: beadAddress s σ) ω

/-- `r` is the trunk time of the first mark; the trunk meets the closed bead only later, on the bank of the trunk. -/
structure Place (ω : Om) (ψ : HField) (s : Side) (σ : List ℕ) (r : ℝ≥0) : Prop where
  tip : IGBlueprint.pt (trunkAt ψ r) = bt ω s σ (IGBlueprint.pt 0)
  bank : ∀ c, IGBlueprint.pt (trunkAt ψ c) ∈ closure (bt ω s σ '' half) →
    r ≤ c ∧ IGBlueprint.pt (trunkAt ψ c) ∈ bt ω s σ '' closure s.opp.physicalRay

theorem clock_mem (c : ℝ≥0) : (c : ℝ) / (1 + c) ∈ Ico (0 : ℝ) 1 := by
  have h : (0 : ℝ) < 1 + c := by positivity
  exact ⟨div_nonneg c.coe_nonneg h.le, (div_lt_one h).2 (by linarith)⟩

theorem clock_le {c d : ℝ≥0} (h : (c : ℝ) / (1 + c) ≤ (d : ℝ) / (1 + d)) : c ≤ d := by
  have h1 : (0 : ℝ) < 1 + c := by positivity
  have h2 : (0 : ℝ) < 1 + d := by positivity
  rw [div_le_div_iff₀ h1 h2] at h
  rw [← NNReal.coe_le_coe]; nlinarith

theorem trunk_inj {ψ : HField} (hg : N4_5I.Good (line ψ)) {c d : ℝ≥0} (h : trunkAt ψ c = trunkAt ψ d) : c = d := by
  have h1 : (line ψ).run ((c : ℝ) / (1 + c)) = (line ψ).run ((d : ℝ) / (1 + d)) := by
    rw [← trunkAt_pt hg, ← trunkAt_pt hg, h]
  have h2 := hg.1 ⟨(clock_mem c).1, (clock_mem c).2.le⟩ ⟨(clock_mem d).1, (clock_mem d).2.le⟩ h1
  exact le_antisymm (clock_le h2.le) (clock_le h2.ge)

theorem pt_bar {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) : IGBlueprint.pt z ∈ closure half := by
  have h : z ∈ closure H := by
    have := InteractingSLE.closure_H; exact this ▸ hz
  exact OnePoint.continuous_coe.continuousAt.continuousWithinAt.mem_closure_image h

variable {ω : Om} {ψ : HField} {g : S05.Geometry} {s : Side} {σ : List ℕ} {k : ℕ} (S : Site ω ψ g s σ k)
include S

theorem Site.good : N4_5I.Good (line ψ) := S.loops.1.symm ▸ (S.pock .left []).1

theorem Site.place : ∃ r, Place ω ψ s σ r := by
  obtain ⟨a, b, v, ha, hb, hv, ht⟩ := bead_bank_segment S.geom s S.ne S.occ.1
  have ha1 : a < 1 := hv.2.1.trans hb
  let r : ℝ≥0 := ⟨a / (1 - a), div_nonneg ha.le (sub_pos.2 ha1).le⟩
  have hr : (r : ℝ) / (1 + r) = a := by
    change (a / (1 - a)) / (1 + a / (1 - a)) = a
    have hne : 1 - a ≠ 0 := ne_of_gt (sub_pos.2 ha1)
    field_simp
    ring
  refine ⟨r, ?_, fun c hc => ?_⟩
  · rw [trunkAt_pt S.good, hr, S.loops.1]
    exact (along_marks (cuttingTree_ok.gd _ _) hv).1.symm
  · rw [trunkAt_pt S.good, S.loops.1] at hc ⊢
    have h := (ht _ ⟨(clock_mem c).1, (clock_mem c).2.le⟩).1 hc
    refine ⟨clock_le (hr.symm ▸ h.1), ?_⟩
    rw [along_closed_bank (cuttingTree_ok.gd _ _) hv]
    exact mem_image_of_mem _ h

/-- The pocket of the disk in its bead. -/
theorem Site.pocket : ∃ q : Pocket, q.ofChord (ω (beadAddress s σ)) ∧ q.side = s ∧ q.first = 0 ∧ q.last = 1 ∧
    q.base = s.physicalRay ∧ ct ω s σ k = bt ω s σ ∘ q.chart := by
  have hk := bead_child_occupied S.occ
  obtain ⟨h0, h1, hb⟩ := old_pocket_full S.ne S.geom S.occ
  exact ⟨_, hk.1.1, hk.1.2.1, h0, h1, hb, by rw [ct, bead_child_chart, kd_eq hk]⟩

theorem Site.fin {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) :
    ct ω s σ k (IGBlueprint.pt z) = IGBlueprint.pt (localCoord (ct ω s σ k) z) := by
  have hgd := cuttingTree_ok.gd ((s, k) :: beadAddress s σ) ω
  have h : ct ω s σ k (IGBlueprint.pt z) ∈ closure (ct ω s σ k '' half) := by
    rw [hgd.closure_image subset_closure]; exact mem_image_of_mem _ (pt_bar hz)
  rw [hgd.pt_V, MoT.S31B3.shut_no_pole (old_disk_bounded S.ne S.geom S.occ)] at h
  obtain ⟨w, -, hw⟩ := h
  have h2 : localCoord (ct ω s σ k) z = w := by
    change value (ct ω s σ k (IGBlueprint.pt z)) = w
    rw [← hw]; rfl
  rw [h2, ← hw]

theorem Site.corner : ct ω s σ k (IGBlueprint.pt 0) = bt ω s σ (IGBlueprint.pt 0) :=
  (old_disk_marks S.ne S.geom S.occ).1

theorem Site.tip {r : ℝ≥0} (P : Place ω ψ s σ r) : localCoord (ct ω s σ k) 0 = trunkAt ψ r := by
  have h := S.fin (z := 0) (by simp [QuantumZipper.Hbar])
  rw [S.corner, ← P.tip] at h
  exact (OnePoint.coe_injective h).symm

theorem Site.inj : InjOn (localCoord (ct ω s σ k)) QuantumZipper.Hbar := fun z hz w hw h => by
  have h1 : ct ω s σ k (IGBlueprint.pt z) = ct ω s σ k (IGBlueprint.pt w) := by rw [S.fin hz, S.fin hw, h]
  exact OnePoint.coe_injective ((cuttingTree_ok.gd _ ω).inj (pt_bar hz) (pt_bar hw) h1)

theorem Site.cont : ContinuousOn (localCoord (ct ω s σ k)) QuantumZipper.Hbar := by
  have h1 : ContinuousOn (fun z : ℂ => ct ω s σ k (IGBlueprint.pt z)) QuantumZipper.Hbar :=
    (cuttingTree_ok.gd ((s, k) :: beadAddress s σ) ω).cont.comp OnePoint.continuous_coe.continuousOn
      fun _ hz => pt_bar hz
  have h2 : ContinuousOn (fun z : ℂ => IGBlueprint.pt (localCoord (ct ω s σ k) z)) QuantumZipper.Hbar :=
    h1.congr fun z hz => (S.fin hz).symm
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.2 h2

/-- The old bank of the disk is the old bank of the bead. -/
theorem Site.old {x : ℝ} (hx : x ∈ s.ray) : ct ω s σ k (realPt x) ∈ bt ω s σ '' s.physicalRay := by
  obtain ⟨q, hq, hs, -, -, hb, he⟩ := S.pocket
  rw [he]
  refine ⟨q.chart (realPt x), ?_, rfl⟩
  rw [← hb]
  simp only [Pocket.base, bank]
  exact ⟨realPt x, hs.symm ▸ ⟨x, hx, rfl⟩, rfl⟩

theorem Site.ring_sub {n : ℕ} (hn : Met ψ n) : ring ψ n ⊆ H :=
  frontier_subset_closure.trans (S.dom n hn.1).2.2.2

end CriticalFK.P730

#print axioms CriticalFK.P730.Site.place
#print axioms CriticalFK.P730.Site.old
