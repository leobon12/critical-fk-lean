import CriticalFK.P1999Near
import CriticalFK.P1999Reroot
import CriticalFK.P1999Frame
import CriticalFK.P1999Cap
import CriticalFK.P1999Small
import CriticalFK.P494Geometry

/-! P1999: the root of a capped disk is turned, and the source seed with it. If the first exploration takes a step, the fresh callers are the
same caller, and the turned trees are equal. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 S08 S48 I01 P526 P656 P659 P1948 P490 P955 P1193

section one
variable {k : ℕ} {y0 : ST1.Sample (ST4.size k)} {u v : Seeds} {R : EmbeddedDisk (representative y0.1)}
  {c d : FanCaller (representative y0.1)}

theorem image_one (A : Set (FlagSphere (representative y0.1).1.val)) : home (carries_one (representative y0.1)) '' A = A := by
  have : (home (carries_one (representative y0.1)) : _ → _) = id := funext (home_one _)
  rw [this, image_id]

theorem Near.placed (N : Near R c d) : Placed (x := (y0,u)) (y := (y0,v)) (carries_one (representative y0.1)) c.disk d.disk := by
  rw [N.disk]
  refine ⟨⟨rfl, fun a => ?_⟩, fun _ => (home_one _ _).symm⟩
  change c.disk.dart a = sideOf 1 _ _ (c.disk.dart a)
  cases c.disk.dart a with
  | inl t => rfl
  | inr q => exact congrArg Sum.inr (P70.triangleOf_triangleFlag _ q).symm

theorem Near.local_ (hs : But R.key u v) (N : Near R c d) : Local (x := (y0,u)) (y := (y0,v)) (carries_one (representative y0.1)) (Near R) c d := by
  have H := N.steps (k := k) hs
  have hT := (same_targets (k := k) hs N.pool N.rim N.elig N.active).2
  refine ⟨fun t => by rw [N.disk]; rfl, by rw [N.disk], ?_, near_kids hs H, raw_near hs H, by rw [H.trace], ?_, ?_, ⟨N.faith, N.loc⟩,
    ⟨N.disk ▸ N.faith, N.disk ▸ N.loc⟩⟩
  · rw [image_one, N.disk]
  · intro l e e' z z' he he' hz hz'
    have h1 : P872.start (k := k) (y0,v) d = P872.start (k := k) (y0,u) c := by
      unfold P872.start; rw [hT, N.active, N.disk, N.src]
    rw [H.trace] at he' hz'
    rw [h1] at hz'
    rw [he] at he'
    rw [hz] at hz'
    cases he'; cases hz'
    exact image_one _
  · rw [image_one]; unfold lastDisk; rw [H.trace, N.disk]

theorem Near.same (hs : But R.key u v) (N : Near R c d) : Same (k := k) (y0,u) (y0,v) (carries_one (representative y0.1)) c d :=
  bisim_same (fun _ _ N => N.placed) (fun _ _ N => N.local_ hs) N

theorem event_congr (hs : But R.key u v) (z) (a) : IsPeelEvent (k := k) (y0,v) z a ↔ IsPeelEvent (k := k) (y0,u) z a := by
  unfold IsPeelEvent EmbeddedFace
  simp only [hs.sign]
end one

section turn
variable {p : ℕ} (hp : 0 < p) {D E : Disk p} {i : ℕ} {r : DiskDart E ≃ DiskDart D} (hr : S48.IsReroot ⟨p,E⟩ ⟨p,D⟩ i r) (J : JoinedDisk p D)

/-- The disk in the turned cap, in the map of J. -/
def side : EmbeddedDisk (representative J.sample.1) := (turned hp hr J).interior

/-- Its fresh caller. -/
def other (s' : Seeds) : FanCaller (representative J.sample.1) := freshCaller (k := J.index) (J.sample,s') (side hp hr J) true

theorem side_turned : Turned J.interior (side hp hr J) i r := ⟨hr, turned_dart hp hr J, rfl, hp⟩
theorem side_boundary : (side hp hr J).boundary = J.interior.boundary.rotate i := turned_boundary hp hr J
theorem side_injective : Function.Injective (side hp hr J).dart := P1118.joined_injective (turned hp hr J)
theorem rim_length : J.interior.boundary.length = p := boundary_length J.interior

/-- The tapes: the source of the turned cap is at the same place. -/
structure Kin (s s' : Seeds) (k : ℕ) : Prop where
  but : But J.interior.key s s'
  lt : k < p
  src : (capCaller J s).sourceIndex = (i + k) % p
  src' : (other hp hr J s').sourceIndex = k

variable {hp hr J} {s s' : Seeds} {k : ℕ} (K : Kin hp hr J s s' k)
include K

theorem Kin.rim : (other hp hr J s').originalRim = (capCaller J s).originalRim := by
  change (side hp hr J).boundary.rotate (other hp hr J s').sourceIndex = J.interior.boundary.rotate (capCaller J s).sourceIndex
  rw [K.src', K.src, side_boundary, List.rotate_rotate]
  conv_lhs => rw [← List.rotate_mod, rim_length]

theorem Kin.active : (other hp hr J s').active = (capCaller J s).active := by
  change ((side hp hr J).boundary[(other hp hr J s').sourceIndex]?).getD 0 = (J.interior.boundary[(capCaller J s).sourceIndex]?).getD 0
  rw [K.src', K.src, side_boundary, get_rotate (rim_length J) i K.lt]

theorem Kin.active_mem : (capCaller J s).active ∈ J.interior.boundary := by
  change (J.interior.boundary[(capCaller J s).sourceIndex]?).getD 0 ∈ _
  rw [K.src]
  have : (i + k) % p < J.interior.boundary.length := by rw [rim_length]; exact Nat.mod_lt _ hp
  rw [List.getElem?_eq_getElem this]
  exact List.getElem_mem _

omit K in
theorem Kin.elig (t) : t ∈ (other hp hr J s').eligible ↔ t ∈ (capCaller J s).eligible := by
  change t ∈ (side hp hr J).boundary ↔ t ∈ J.interior.boundary
  rw [side_boundary, List.mem_rotate]

theorem Kin.targets : (other hp hr J s').targetAt (J.sample,s') = (capCaller J s).targetAt (J.sample,s) ∧
    (other hp hr J s').target (J.sample,s') = (capCaller J s).target (J.sample,s) :=
  same_targets (R := J.interior) K.but (turned_key hp hr J) K.rim Kin.elig K.active

theorem Kin.frame {t : ℕ} (ht : t ∈ J.interior.boundary) :
    frameAt (side hp hr J).boundary (other hp hr J s').sourceIndex ((side hp hr J).boundary.idxOf t) =
      frameAt J.interior.boundary (capCaller J s).sourceIndex (J.interior.boundary.idxOf t) := by
  have hn : J.interior.boundary.Nodup := boundary_nodup _ (P1118.joined_injective J)
  have hi : (J.interior.boundary.rotate i).idxOf t < p := by
    have := List.idxOf_lt_length_iff.2 (List.mem_rotate (n := i).2 ht)
    rwa [List.length_rotate, rim_length] at this
  rw [K.src', K.src, side_boundary, frameAt_rotate (rim_length J) hp i hi, idx_rotate (rim_length J) hn i ht]

theorem Kin.start_mem : ((capCaller J s).target (J.sample,s)).getD (capCaller J s).active ∈ J.interior.boundary := by
  cases ht : (capCaller J s).target (J.sample,s) with
  | none => exact K.active_mem
  | some t => exact (target_spec ht).1

theorem Kin.start : P872.start (J.sample,s') (other hp hr J s') = ⟨side hp hr J, (P872.start (J.sample,s) (capCaller J s)).frame⟩ := by
  unfold P872.start
  rw [K.targets.2, K.active]
  exact congrArg (PeelState.mk _) (K.frame K.start_mem)

theorem Kin.trace : callerTrace (J.sample,s') (other hp hr J s') = callerTrace (J.sample,s) (capCaller J s) := by
  have hT := K.targets.2
  cases ht : (capCaller J s).target (J.sample,s) with
  | none => rw [ht] at hT; simp [callerTrace, ht, hT]
  | some t =>
    rw [ht] at hT
    have v1 := caller_initial (fresh_valid (x := (J.sample,s)) J.interior (P1118.joined_injective J) true) ht
    have v2 := caller_initial (fresh_valid (x := (J.sample,s')) (side hp hr J) (side_injective hp hr J) true) hT
    have e1 : callerTrace (J.sample,s) (capCaller J s) = peelTrace (J.sample,s) (6 * (J.index+1) + 1) (P872.start (J.sample,s) (capCaller J s)) := by
      simp [callerTrace, ht, routeTrace, P872.start]
    have e2 : callerTrace (J.sample,s') (other hp hr J s') =
        peelTrace (J.sample,s') (6 * (J.index+1) + 1) (P872.start (J.sample,s') (other hp hr J s')) := by
      simp [callerTrace, hT, routeTrace, P872.start]
    have w1 : (P872.start (J.sample,s) (capCaller J s)).Valid := by
      unfold P872.start; rw [ht]; exact v1
    have w2 : (P872.start (J.sample,s') (other hp hr J s')).Valid := by
      unfold P872.start; rw [hT]; exact v2
    rw [e1, e2, P800.peelTrace_congr J.sample s' s K.but.sign]
    rw [K.start] at w2 ⊢
    have hn : nextPeel (k := J.index) (J.sample,s) ⟨side hp hr J, (P872.start (J.sample,s) (capCaller J s)).frame⟩ =
        nextPeel (k := J.index) (J.sample,s) (P872.start (J.sample,s) (capCaller J s)) := by
      have hE : IsPeelEvent (k := J.index) (J.sample,s) ⟨side hp hr J, (P872.start (J.sample,s) (capCaller J s)).frame⟩ =
        IsPeelEvent (k := J.index) (J.sample,s) (P872.start (J.sample,s) (capCaller J s)) := (side_turned hp hr J).event w1 w2
      unfold nextPeel
      rw [hE]
    simp only [peelTrace, hn]

variable (hJ : J.Exact) (hne : callerTrace (J.sample,s) (capCaller J s) ≠ [])
include hJ hne

theorem Kin.steps : Steps (k := J.index) s s' J.interior (capCaller J s) (other hp hr J s') :=
  ⟨turned_key hp hr J, K.rim, Kin.elig, K.active, K.trace, .inl rfl, faith_cap hJ, cap_located (D := ⟨p,D⟩) hJ, fun h => absurd h hne⟩

theorem Kin.local_ : Local (x := (J.sample,s)) (y := (J.sample,s')) (carries_one (representative J.sample.1)) (Near J.interior)
    (capCaller J s) (other hp hr J s') := by
  have H := K.steps hJ hne
  have T := side_turned hp hr J
  have eJ' : (turned hp hr J).Exact := P911.turnCap_exact hr hp J hJ
  refine ⟨T.flags, rfl, by rw [image_one]; exact T.cell.symm, near_kids K.but H, raw_near K.but H, by rw [H.trace], ?_, ?_,
    ⟨faith_cap hJ, cap_located (D := ⟨p,D⟩) hJ⟩, ⟨faith_cap eJ', cap_located (D := ⟨p,E⟩) eJ'⟩⟩
  · intro l e e' z z' he he' hz hz'
    have a1 := (caller_step (cap_located (D := ⟨p,D⟩) hJ) he hz).1
    have a2 := (caller_step (cap_located (D := ⟨p,E⟩) eJ') he' hz').1
    rw [H.trace] at he' hz'
    rw [he] at he'
    cases he'
    rw [image_one]
    unfold P872.before at hz hz'
    split_ifs at hz hz' with h0
    · cases hz; cases hz'
      rw [K.start] at a2 ⊢
      exact (T.exposed (x := (J.sample,s)) (D := J.interior) a1 ((event_congr K.but _ _).1 a2)).symm
    · rw [hz] at hz'; cases hz'; rfl
  · rw [image_one]
    unfold lastDisk
    rw [H.trace]
    cases hl : (callerTrace (J.sample,s) (capCaller J s)).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hne
    | some e => rfl

theorem Kin.same : Same (k := J.index) (J.sample,s) (J.sample,s') (carries_one (representative J.sample.1)) (capCaller J s) (other hp hr J s') :=
  (K.local_ hJ hne).same (fun _ _ N => N.placed) (fun _ _ N => N.same K.but)
end turn
end CriticalFK.P1999
