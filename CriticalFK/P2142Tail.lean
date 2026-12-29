import CriticalFK.P2142Seat
import CriticalFK.P2141Tree
import CriticalFK.P1579
import CriticalFK.P1471Term

/-! P2142: the exploration of a caller which is stopped before the step f is the tail of the exploration of the caller, with the same disks. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2142
open S08 I01 P1159

variable {x : PalmSample} {l : S12.Address} {f : ℕ} {d ca : FanCaller (ST1.representative x.2.1.1.1)}

/-- What is used of the stopped caller d. -/
structure Tail (x : PalmSample) (l : S12.Address) (f : ℕ) (d ca : FanCaller (ST1.representative x.2.1.1.1)) : Prop where
  caller : finiteCaller x l = some ca
  trace : ∀ m : ℕ, (callerTrace x.2.1 d)[m]? = (requestTrace x l)[f + m]?
  kid : ∀ (m : ℕ) e, (callerTrace x.2.1 d)[m]? = some e → detachedCaller x.2.1 d e = detachedCaller x.2.1 ca e
  state : ∀ m z, P2046.stateAt x.2.1 d m = some z → ∃ z', requestState x l (f + m) = some z' ∧ (∀ s ∈ z.disk.sides, s ∈ z'.disk.sides) ∧ (0 < m → z = z')
  disk : ∃ z', requestState x l f = some z' ∧ d.disk.cell = z'.disk.cell

theorem tail_of {z} (hca : finiteCaller x l = some ca) (hz : P872.before (P872.start x.2.1 ca) (callerTrace x.2.1 ca) f = some z)
    (h : (d = ca ∧ f = 0) ∨ d = P1291.stopped (x := x.2.1) ca z) : Tail x l f d ca := by
  have hreq : requestTrace x l = callerTrace x.2.1 ca := by simp [requestTrace, hca]
  have hst : ∀ m, requestState x l m = P872.before (P872.start x.2.1 ca) (callerTrace x.2.1 ca) m := fun m => by
    unfold requestState; rw [hca]; rfl
  have hc := P872.exact_caller _ _ hca
  have hx : P872.Exact z.disk := by
    unfold P872.before at hz
    split_ifs at hz with h0
    · cases hz; exact hc
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hz
      exact (P872.exact_after hc (List.mem_of_getElem? he')).2
  have hcv := P964.finite_valid hca
  have main : (∀ m : ℕ, (callerTrace x.2.1 d)[m]? = (callerTrace x.2.1 ca)[f + m]?) ∧
      (∀ (m : ℕ) e, (callerTrace x.2.1 d)[m]? = some e → detachedCaller x.2.1 d e = detachedCaller x.2.1 ca e) ∧
      range d.disk.dart = range z.disk.dart ∧ d.disk.cell = z.disk.cell := by
    rcases h with ⟨rfl, rfl⟩ | rfl
    · cases hz
      exact ⟨fun m => by rw [zero_add], fun _ _ _ => rfl, rfl, rfl⟩
    · refine ⟨fun m => by rw [P1579.stopped_tail hcv hz, List.getElem?_drop], fun m e he => P1579.stopped_detached hcv hz (List.mem_of_getElem? he), ?_⟩
      exact P1471.reroot_same z.disk hx _
  obtain ⟨h1, h2, h3, h4⟩ := main
  refine ⟨hca, fun m => by rw [h1, hreq], h2, fun m w hw => ?_, z, (hst f).trans hz, h4⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨z, (hst f).trans hz, fun s hs => ?_, fun h => absurd h (lt_irrefl _)⟩
    unfold P2046.stateAt at hw
    rw [ite_eq_left rfl] at hw
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 hw
    obtain ⟨a, ha⟩ := P2141.mem_sides.1 hs
    obtain ⟨b, hb⟩ : s ∈ range z.disk.dart := h3 ▸ ⟨a, ha⟩
    exact P2141.mem_sides.2 ⟨b, hb⟩
  · unfold P2046.stateAt at hw
    rw [ite_eq_right hm.ne', h1] at hw
    refine ⟨w, ?_, fun s hs => hs, fun _ => rfl⟩
    rw [hst]
    unfold P872.before
    rw [ite_eq_right (by omega), show f + m - 1 = f + (m - 1) by omega]
    exact hw

end CriticalFK.P2142
#print axioms CriticalFK.P2142.tail_of
