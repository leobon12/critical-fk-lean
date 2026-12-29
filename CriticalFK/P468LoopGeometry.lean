import CriticalFK.P468LoopChart
import CriticalFK.P468TourOrder
import CriticalFK.P468ParentComponents

/-! Compact loop fillings and their images in the parent disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P468
open S44 P25

theorem toHalf_diff : DifferentiableOn ℂ toHalf IGBlueprint.D := by
  rw [← S10.points_dWin]
  exact (ig_diff loopCoord_conf).congr ig_loopCoord.symm

theorem toHalf_right {z : ℂ} (hz : z ∈ IGBlueprint.D) :
    toHalf z ∈ H ∧ loopCoord (toHalf z) = z := by
  rw [← S10.points_dWin] at hz
  rw [← ig_loopCoord hz]
  exact ig_right loopCoord_conf hz

theorem toHalf_inj : InjOn toHalf IGBlueprint.D := by
  intro x hx y hy he
  exact (toHalf_right hx).2.symm.trans ((congrArg loopCoord he).trans (toHalf_right hy).2)

theorem chart_frontier {f : ℂ → ℂ} {V : Set ℂ}
    (ho : IsOpen V) (hk : IsCompact (closure V))
    (hc : ContinuousOn f (closure V)) (hi : InjOn f (closure V))
    (hd : DifferentiableOn ℂ f V) :
    frontier (f '' V) = f '' frontier V := by
  rw [(P25.Disc.isOpen_image ho hd (hi.mono subset_closure)).frontier_eq,
    ho.frontier_eq, hi.image_sdiff_subset subset_closure,
    image_closure_of_isCompact hk hc]

def LoopDomains (ψ : HField) : Prop :=
  ∀ n, S10.CellIndex dWin (loopLayer ψ) n →
    IsOpen (filling ψ n) ∧ IsConnected (filling ψ n) ∧
      IsCompact (closure (filling ψ n)) ∧ closure (filling ψ n) ⊆ H

theorem loop_domains {ψ : HField}
    (hv : S10.ValidLayer dWin (loopLayer ψ))
    (hc : ∀ n, S10.CellIndex dWin (loopLayer ψ) n →
      closure (points (S10.cell dWin (loopLayer ψ) n)) ⊆ IGBlueprint.D) :
    LoopDomains ψ := by
  intro n hn
  let V := points (S10.cell dWin (loopLayer ψ) n)
  have hV : V ⊆ IGBlueprint.D := subset_closure.trans (hc n hn)
  have hk : IsCompact (closure V) :=
    ((isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1)).subset hV).isCompact_closure
  have hcont : ContinuousOn toHalf (closure V) := toHalf_diff.continuousOn.mono (hc n hn)
  have he : closure (filling ψ n) = toHalf '' closure V :=
    (image_closure_of_isCompact hk hcont).symm
  refine ⟨P25.Disc.isOpen_image (S10.cell dWin (loopLayer ψ) n).isOpen
    (toHalf_diff.mono hV) (toHalf_inj.mono hV),
    (hv.2.2.1 n hn).image _ (toHalf_diff.continuousOn.mono hV), ?_, ?_⟩
  · rw [he]
    exact hk.image_of_continuousOn hcont
  · rw [he]
    rintro _ ⟨z, hz, rfl⟩
    exact (toHalf_right (hc n hn hz)).1

theorem loop_closures_disjoint {ψ : HField}
    (hc : ∀ n, S10.CellIndex dWin (loopLayer ψ) n →
      closure (points (S10.cell dWin (loopLayer ψ) n)) ⊆ IGBlueprint.D)
    (hdis : ∀ n m, S10.CellIndex dWin (loopLayer ψ) n →
      S10.CellIndex dWin (loopLayer ψ) m → n ≠ m →
      Disjoint (closure (points (S10.cell dWin (loopLayer ψ) n)))
        (closure (points (S10.cell dWin (loopLayer ψ) m))))
    {n m : ℕ} (hn : S10.CellIndex dWin (loopLayer ψ) n)
    (hm : S10.CellIndex dWin (loopLayer ψ) m) (hnm : n ≠ m) :
    Disjoint (closure (filling ψ n)) (closure (filling ψ m)) := by
  have he : ∀ k, S10.CellIndex dWin (loopLayer ψ) k →
      closure (filling ψ k) = toHalf '' closure (points (S10.cell dWin (loopLayer ψ) k)) := by
    intro k hk
    exact (image_closure_of_isCompact
      (((isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1)).subset
        (subset_closure.trans (hc k hk))).isCompact_closure)
      (toHalf_diff.continuousOn.mono (hc k hk))).symm
  rw [he n hn, he m hm]
  apply disjoint_left.2
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hxy := toHalf_inj (hc m hm hy) (hc n hn hx) he
  exact disjoint_left.1 (hdis n m hn hm hnm) hx (hxy ▸ hy)

theorem rings_disjoint {ψ : HField}
    (hdis : ∀ n m, S10.CellIndex dWin (loopLayer ψ) n →
      S10.CellIndex dWin (loopLayer ψ) m → n ≠ m →
      Disjoint (closure (filling ψ n)) (closure (filling ψ m))) : DisjointRings ψ :=
  fun n m hn hm hne => (hdis n m hn.1 hm.1 hne).mono frontier_subset_closure frontier_subset_closure

theorem filling_full_free {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g)
    (hl : LoopDomains ψ)
    (hdis : ∀ n m, S10.CellIndex dWin (loopLayer ψ) n →
      S10.CellIndex dWin (loopLayer ψ) m → n ≠ m →
      Disjoint (closure (filling ψ n)) (closure (filling ψ m)))
    (ht : ∀ n, S10.CellIndex dWin (loopLayer ψ) n → ∀ u, trunkAt ψ u ∉ filling ψ n)
    {n : ℕ} (hn : S10.CellIndex dWin (loopLayer ψ) n) :
    filling ψ n ⊆ H \ range g.full := by
  intro z hz
  refine ⟨(hl n hn).2.2.2 (subset_closure hz), ?_⟩
  rw [tour_range hg]
  rintro (⟨u, rfl⟩ | hr)
  · exact ht n hn u hz
  · obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 hr
    by_cases he : n = m
    · subst m
      change z ∈ frontier (filling ψ n) at hzm
      rw [(hl n hn).1.frontier_eq] at hzm
      exact hzm.2 hz
    · exact disjoint_left.1 (hdis n m hn hm.1 he) (subset_closure hz)
        (frontier_subset_closure hzm)

theorem parent_loop_domain {d : S05.MarkedD} (hd : P112.Marks d)
    {ψ : HField} (hl : LoopDomains ψ) {n : ℕ}
    (hn : S10.CellIndex dWin (loopLayer ψ) n) :
    IsOpen (P114.Ma d '' filling ψ n) ∧ IsConnected (P114.Ma d '' filling ψ n) ∧
      closure (P114.Ma d '' filling ψ n) ⊆ IGBlueprint.D ∧
      frontier (P114.Ma d '' filling ψ n) = P114.Ma d '' ring ψ n := by
  obtain ⟨ho, hco, hk, hs⟩ := hl n hn
  have hd' : DifferentiableOn ℂ (P114.Ma d) (closure (filling ψ n)) :=
    fun z hz => (P114.ma_diff hd (hs hz).le).differentiableWithinAt
  have hi : InjOn (P114.Ma d) (closure (filling ψ n)) :=
    fun z hz w hw he => P114.ma_inj hd
      (show 0 ≤ z.im from (hs hz).le) (show 0 ≤ w.im from (hs hw).le) he
  refine ⟨P25.Disc.isOpen_image ho (hd'.mono subset_closure) (hi.mono subset_closure),
    hco.image _ (hd'.continuousOn.mono subset_closure), ?_,
    chart_frontier ho hk hd'.continuousOn hi (hd'.mono subset_closure)⟩
  rw [← image_closure_of_isCompact hk hd'.continuousOn]
  exact image_subset_iff.2 fun z hz => (P114.ma_bij hd).mapsTo (hs hz)

end CriticalFK.P468

#print axioms CriticalFK.P468.loop_domains
#print axioms CriticalFK.P468.parent_loop_domain
