import CriticalFK.P1340Entry
import CriticalFK.P1587Local
import CriticalFK.P506Joined
import CriticalFK.K20Tapes

/-! P2001: a block which is one terminal, at one finite map. If its entry is a fresh caller, this caller is the one with the address of the
terminal, whatever the size; the disk and the tape of the block are those of the caller. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2001
open I01 P1587

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem zero_rank (h : c.rows[b] = [.terminal i]) (a : BlockAtom c b) : (blockDiskAt a 0).2 = (false,0,0) := by
  have h1 : (compiledLayout c b).terminals.length = 1 := by rw [terminals_one h]; rfl
  unfold blockDiskAt blockDisks
  rw [List.getElem?_append_left (by rw [List.length_ofFn, h1]; exact one_pos),
    List.getElem?_ofFn, dite_eq_left (by rw [h1]; exact one_pos)]
  rfl

/-- The caller of a fresh entry has the address of the terminal. -/
theorem entry_named (h : c.rows[b] = [.terminal i]) {d} (hd : blockEntry c b x P m 0 = some d) (hf : d.fresh = true) :
    ∃ q, (mosaicRequests c.key.requests)[i]? = some q ∧ mosaicCaller x q.address = some d := by
  unfold blockEntry at hd
  split_ifs at hd with hi
  dsimp only at hd
  rw [zero_rank h] at hd
  simp only [Bool.false_eq_true, ite_false, terminals_one h, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some] at hd
  obtain ⟨p,hp,hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨q,k,hq,rfl⟩ := P1295.read_shape hp
  refine ⟨q,hq,?_⟩
  unfold terminalEntry at hd
  obtain ⟨c',hc',hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨D,-,hd⟩ := Option.bind_eq_some_iff.1 hd
  rw [P873.read_request] at hc'
  split_ifs at hd with h0
  · rw [← hd]; exact hc'
  · obtain rfl := Option.some.inj hd
    cases hf

theorem joined_exists {p : ℕ} (hp : 0 < p) (D : S03.Disk p) : ∃ J, joinedDisk D = some J := by
  obtain ⟨J,hb,h,hr⟩ := P481.exists_joined ⟨p,D⟩ hp false
  have he : ∃ J : JoinedDisk p D, J.Exact := ⟨J,hb,h.flip,h.face,h.cross,hr⟩
  exact ⟨he.choose,dite_eq_left he⟩

/-- Disk and tape of the block. -/
theorem entry_disk (hx : x.2.2.2 = false) (hr : c.Realized x P m) {d} (hd : blockEntry c b x P m 0 = some d) (hf : d.fresh = true)
    (hp : 0 < d.disk.filling.1) : ∃ J : JoinedDisk d.disk.filling.1 d.disk.filling.2, joinedDisk d.disk.filling.2 = some J ∧
      d = freshCaller x.2.1 d.disk d.positive ∧ (blockDiskAt (actualBlockAtom c b x P m) 0).1 = d.disk.filling ∧
      actualBlockSeeds c b x P m 0 = localizedDiskSeeds x.2.1 d.disk J := by
  obtain ⟨h1,-,h3,h4⟩ := P1340.entry_fresh hx hr hd hf
  obtain ⟨J,hJ⟩ := joined_exists hp d.disk.filling.2
  refine ⟨J,hJ,h1,h4,?_⟩
  exact K20.seeds_disk h3 hJ

/-- What the cut shows of an entry. -/
theorem cut_entry (hm : ((finiteChartCut c x P m).2.1 (some b) 0).1 = true) {v} (ht : (finiteChartCut c x P m).2.2 (some b) 0 [] = .inr v) :
    ∃ d, blockEntry c b x P m 0 = some d ∧ d.fresh = true ∧
      (finiteChartCut c x P m).2.2 (some b) 0 = callerTree x.2.1 d P (pairAreaUnit P) := by
  change (((blockEntry c b x P m 0).map fun d => callerTree x.2.1 d P (pairAreaUnit P)).getD S12.emptyPrimary) [] = _ at ht
  change (signedMode _ (((blockEntry c b x P m 0).map (callerMode x.2.1)).getD freshMode)).1 = true at hm
  change ∃ d, _ ∧ _ ∧ ((blockEntry c b x P m 0).map fun d => callerTree x.2.1 d P (pairAreaUnit P)).getD S12.emptyPrimary = _
  cases he : blockEntry c b x P m 0 with
  | none => rw [he] at ht; cases ht
  | some d =>
    refine ⟨d,rfl,?_,rfl⟩
    rw [he] at hm
    cases h : d.fresh with
    | true => rfl
    | false => simp [signedMode, callerMode, h] at hm

end CriticalFK.P2001
#print axioms CriticalFK.P2001.entry_named
#print axioms CriticalFK.P2001.entry_disk
#print axioms CriticalFK.P2001.cut_entry
