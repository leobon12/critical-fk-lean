import CriticalFK.P2155Lays
import CriticalFK.P2155Code
import CriticalFK.P2119Plan

/-! P2155: `P2119.Gap2`. A map with the steps of a realized chart and one unexplored filling exchanged is a realized chart of the same code. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2155
open I01 S03 P873 P872 P865 P2119 P564
open P1302 (callers childStep entered stopStep readsTarget)
open P1598 (rq pc pc_request pc_mem mem_pc)
open P1983 (address_mem Region pairwise_pc interior_y reuse_y prefix_mem)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {N : ℕ} {x y : PalmSample}

namespace Two
variable (T : Two c P m N x y)
include T

theorem admissible (hP : 1 < P) : finiteMosaicAdmissible y P c.key.requests m := by
  have L := T.lay
  obtain ⟨h1, -, -, -, -, -, h7, h8, -, -⟩ := T.real.1
  refine ⟨h1, fun p hp => ?_, pairwise_pc L.sep, ?_, interior_y hP L.valid, mosaic_ordered _ _ _ _, reuse_y h7, h8, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨i, r, hi, rfl, -⟩ := mem_pc hp
    exact L.valid i r hi
  · refine eq_univ_of_forall fun q => ?_
    have hq : q ∈ Region c P m y := L.cover ▸ mem_univ q
    obtain ⟨i, r, hi, hq⟩ := hq
    exact mem_iUnion₂.2 ⟨_, pc_mem hi, hq⟩
  · exact pairwise_pc fun i r j s hi hj hij => (apart_of_stuff (L.apart hi hj hij)).1
  · intro p hp a t hr
    obtain ⟨i, r, hi, rfl, h⟩ := mem_pc hp
    obtain rfl := h.symm.trans hr
    exact L.alive hi
  · exact pairwise_pc fun i r j s hi hj hij => (apart_of_stuff (L.apart hi hj hij)).2
  · intro r hr s hs i _ j _ d e hd he hk
    by_contra hne
    exact L.keys (prefix_mem L.nil hr i) (prefix_mem L.nil hs j) hne d e hd he hk

theorem marks : chartMarkKeys y c.key.requests = chartMarkKeys x c.key.requests := by
  unfold chartMarkKeys
  congr 1
  refine List.flatMap_congr fun q hq => ?_
  have hc : q.address ∈ callers c := P1597.mem_callers.2 ⟨q, hq, .refl⟩
  have key : readsTarget c q.address → callerMarkKeys y q.address = callerMarkKeys x q.address := by
    intro h
    unfold callerMarkKeys
    rw [T.pair.kin.index hc (.inl h), T.pair.kin.birth hc]
  split
  · rfl
  · rfl
  · rename_i h1 h2
    exact key ⟨q, hq, rfl, fun h => h1 _ h, fun t u h => h2 t u h⟩

theorem ring_step {i r} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) {e e'} (he : (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e)
    (he' : (mosaicTrace y r.address)[(pc c x P m i r).first]? = some e') : e'.step = e.step := by
  have h1 : (pc c x P m i r).last = (pc c x P m i r).first + 1 := (P1514.jump_first hj hi (T.x_term.adm.valid i r hi)).2
  have h2 := last_le (x := x) (P := P) (m := m) hi
  exact T.pair.same _ (address_mem hi) _ (by omega) e e' he he'

theorem same : Match c P m x y (stopStep c x P m) (seen c N x) where
  kin := T.pair.kin
  nil := T.nil_mem
  red := T.shut.2.2
  validx := T.x_term.adm.valid
  validy := fun i r hi => T.valid_y hi
  first := fun i r hi => T.first hi
  last := fun i r hi => T.last hi
  here := fun i r hi hr => by
    have h := last_le (x := x) (P := P) (m := m) hi
    refine ⟨address_mem hi, le_trans ?_ h, h⟩
    have hv := T.x_term.adm.valid i r hi
    by_cases hj : r.isJump = true
    · have h1 : (pc c x P m i r).last = (pc c x P m i r).first + 1 := (P1514.jump_first hj hi hv).2
      omega
    · cases r with
      | sweep a t u => exact (hv.2.2.2.2.2.1).le
      | terminal a t => exact le_rfl
      | fresh a => exact le_rfl
      | central t u => exact le_rfl
      | _ => exact (hj rfl).elim
  jump := fun i r hi hj e e' he he' => by rw [T.ring_step hi hj he he']
  ring := fun i r hi hr e e' s runs runs' he he' hs hs' => by
    have h := T.ring_step hi (ring_jump hr).1 he he'
    rw [hs, hs'] at h
    cases h
    exact ⟨rfl, rfl⟩
  mid := fun i t u hi => by rw [T.pair.runs]; exact ⟨rfl, rfl⟩
  marks := T.marks

theorem realized (hP : 1 < P) : c.Realized y P m := ⟨T.admissible hP, (T.same.code_eq c.groups).trans T.real.2⟩

end Two

/-- **`P2119.Gap2`.** -/
theorem Gap2_of : CriticalFK.P2119.Gap2 := fun _ _ hs _ hP _ _ _ _ hx hy p E =>
  Two.realized ⟨hx.1, hs, hy.2.2.1, p, E⟩ hP

end CriticalFK.P2155
#print axioms CriticalFK.P2155.Gap2_of
