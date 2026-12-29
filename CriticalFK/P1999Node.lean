import CriticalFK.P1999Turn
import CriticalFK.P964Pool

/-! P1999: the turned first node of a capped disk, and with it the whole turned tree, does not see the root (`Kin.view`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 S08 S48 I01 P526 P656 P659 P1948 P490

variable {p : ℕ} {hp : 0 < p} {D E : Disk p} {i : ℕ} {r : DiskDart E ≃ DiskDart D} {hr : S48.IsReroot ⟨p,E⟩ ⟨p,D⟩ i r} {J : JoinedDisk p D}
  {s s' : Seeds} {k : ℕ} (K : Kin hp hr J s s' k) (hJ : J.Exact) (hne : callerTrace (J.sample,s) (capCaller J s) ≠ [])

theorem volume_turned (r : DiskDart E ≃ DiskDart D) : diskVolume E = diskVolume D := by
  have h := Nat.card_congr r
  rw [P494.card_diskDart, P494.card_diskDart] at h
  omega

include hr hJ in
theorem around_side (hp : 0 < p) : physicalLoopKey (representative J.sample.1) (side hp hr J).outerFlag =
    physicalLoopKey (representative J.sample.1) J.interior.outerFlag := by
  rw [cap_around hJ hp]
  obtain ⟨a, ha⟩ := P490.bd_exists E hp 0
  have hs : P490.Slot D (r a) := ⟨(0 + i) % p, by
    have := hr.2.2.2.2 0 hp
    rw [← this]
    exact congrArg (Option.map r) ha⟩
  obtain ⟨q, hq, h1⟩ := slot_around hJ hs
  rw [← h1]
  unfold EmbeddedDisk.outerFlag
  have : boundaryDart (side hp hr J).filling.2 0 = some a := ha
  rw [this]
  dsimp only
  have h2 : (side hp hr J).dart a = .inr q := hq
  rw [h2]

theorem capTree_map {p : ℕ} {D : Disk p} (J : JoinedDisk p D) (s : Seeds) (P unit : ℝ) (a : List ℕ) : capTree J s P unit a =
    ((descendCaller (J.sample,s) (capCaller J s) a).map fun e => callerNode (J.sample,s) e (Encodable.encode a) P unit).elim (Sum.inl ()) Sum.inr := by
  unfold capTree
  cases descendCaller (J.sample,s) (capCaller J s) a <;> rfl

theorem turn_ext {t t' : ℝ} {v w : S12.PrimaryNode} (h1 : v.1 = w.1) (h2 : v.2.1 = w.2.1) (h3 : v.2.2.1 = w.2.2.1)
    (h5 : v.2.2.2.2.1 = w.2.2.2.2.1) (h6 : v.2.2.2.2.2.1 = w.2.2.2.2.2.1) (h7 : v.2.2.2.2.2.2.1 = w.2.2.2.2.2.2.1)
    (h8 : ∀ j, (v.2.2.2.2.2.2.2.1 j).map (id : Unit → Unit) (fun y => Int.fract (y - t)) =
      (w.2.2.2.2.2.2.2.1 j).map (id : Unit → Unit) (fun y => Int.fract (y - t'))) :
    P1768.turnFrom t v = P1768.turnFrom t' w := by
  unfold P1768.turnFrom
  rw [h1, h2, h3, h5, h6, h7, funext h8]

include K hJ

theorem Kin.direction : callerDirection (k := J.index) (J.sample,s') (other hp hr J s') = callerDirection (J.sample,s) (capCaller J s) := by
  change (true && physicalDirection (k := J.index) (J.sample,s') (side hp hr J).outerFlag) = (true && physicalDirection (J.sample,s) J.interior.outerFlag)
  rw [K.but.sign]
  unfold physicalDirection
  rw [around_side (hr := hr) hJ hp]

omit hJ in
theorem Kin.path (P : ℝ) : callerPath (k := J.index) (J.sample,s') (other hp hr J s') P = callerPath (J.sample,s) (capCaller J s) P := by
  have h1 : frameAt (other hp hr J s').disk.boundary (other hp hr J s').sourceIndex
      ((other hp hr J s').disk.boundary.idxOf (((other hp hr J s').target (J.sample,s')).getD (other hp hr J s').active)) =
      frameAt (capCaller J s).disk.boundary (capCaller J s).sourceIndex
        ((capCaller J s).disk.boundary.idxOf (((capCaller J s).target (J.sample,s)).getD (capCaller J s).active)) := by
    rw [K.targets.2, K.active]; exact K.frame K.start_mem
  unfold callerPath
  rw [K.trace, h1]

omit hJ in
theorem Kin.label {j t : ℕ} (ht : (capCaller J s).targetAt (J.sample,s) j = some t) :
    Int.fract ((J.interior.boundary.idxOf t : ℝ) / p - ((capCaller J s).sourceIndex : ℝ) / p) =
      Int.fract (((side hp hr J).boundary.idxOf t : ℝ) / p - ((other hp hr J s').sourceIndex : ℝ) / p) := by
  have hm : t ∈ J.interior.boundary := by
    have h1 : t ∈ J.interior.boundary.rotate (capCaller J s).sourceIndex := P964.rim_of_target ht
    exact List.mem_rotate.1 h1
  rw [K.src, K.src', side_boundary, ← idx_rotate (rim_length J) (boundary_nodup _ (P1118.joined_injective J)) i hm]
  exact fract_turn hp

/-- **The turned first nodes are equal.** -/
theorem Kin.node (b : ℕ) (P unit : ℝ) :
    P1768.turnFrom ((capCaller J s).sourceIndex / p) (callerNode (J.sample,s) (capCaller J s) b P unit) =
      P1768.turnFrom ((other hp hr J s').sourceIndex / p) (callerNode (k := J.index) (J.sample,s') (other hp hr J s') b P unit) := by
  have hv : diskVolume (capCaller J s).disk.filling.2 = diskVolume (other hp hr J s').disk.filling.2 := (volume_turned r).symm
  refine turn_ext rfl rfl (K.direction hJ).symm
    (congrArg (fun l : List (PeelEvent (representative J.sample.1)) => ENNReal.ofReal ((l.length : ℝ) / F05.peelingTime P)) K.trace.symm)
    (congrArg (fun m : ℕ => ENNReal.ofReal (unit * (m : ℝ))) hv) (K.path P).symm fun j => ?_
  have hT := congrFun K.targets.1 j
  unfold callerNode
  dsimp only
  rw [hT]
  cases ht : (capCaller J s).targetAt (J.sample,s) j with
  | none => rfl
  | some t => exact congrArg Sum.inr (K.label ht)

include hne in
/-- **The turned trees are equal.** -/
theorem Kin.view (P unit : ℝ) : capTurned J s P unit = capTurned (turned hp hr J) s' P unit := by
  funext a
  unfold capTurned
  cases a with
  | nil =>
    rw [Function.update_self, Function.update_self]
    exact congrArg Sum.inr (K.node hJ _ P unit)
  | cons m a =>
    rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
    have hq := forall₂_get (near_kids K.but (K.steps hJ hne)) m
    have h3 : (descendCaller (k := J.index) (J.sample,s) (capCaller J s) (m::a)).map
          (fun e => callerNode (k := J.index) (J.sample,s) e (Encodable.encode (m::a)) P unit) =
        (descendCaller (k := J.index) (J.sample,s') (other hp hr J s') (m::a)).map
          (fun e => callerNode (k := J.index) (J.sample,s') e (Encodable.encode (m::a)) P unit) := by
      simp only [descendCaller]
      cases h1 : (callerChildren (k := J.index) (J.sample,s) (capCaller J s))[m]? <;>
        cases h2 : (callerChildren (k := J.index) (J.sample,s') (other hp hr J s'))[m]? <;> rw [h1, h2] at hq
      · rfl
      · cases hq
      · cases hq
      · cases hq with
        | some hq => exact near_tree K.but hq a _ P unit
    rw [capTree_map, capTree_map]
    exact congrArg (fun o : Option S12.PrimaryNode => o.elim (Sum.inl ()) Sum.inr) h3
end CriticalFK.P1999
