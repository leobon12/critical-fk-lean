import CriticalFK.P1483
import CriticalFK.P962Fan
import CriticalFK.P1115Congr
import CriticalFK.P536Keys

/-! P1821: seeds of sources which no caller reads can be changed: callers, limit nodes, admissibility and chart code stay. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1821
open I01

/-- The sample with another tape. -/
def reseed (x : PalmSample) (v : Seeds) : PalmSample := ⟨x.1, ((x.2.1.1, v), x.2.2)⟩

/-- The tape `v` agrees with the tape of `x` wherever `x` reads it. -/
structure Same (x : PalmSample) (v : Seeds) : Prop where
  sign : ∀ q, v (0, q) = x.2.1.2 (0, q)
  target : ∀ q, v (2, q) = x.2.1.2 (2, q)
  source : ∀ A c, finiteCaller x A = some c → c.fresh = true → sourceSeed v c.disk.key = sourceSeed x.2.1.2 c.disk.key

/-- A sample from its parts. -/
abbrev smp {k : ℕ} (y : ST1.Sample (ST4.size k)) (u : Seeds) (t : ST1.Flag (ST4.size k)) : PalmSample := ⟨k, ((y, u), t)⟩

section one
variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Seeds}
variable (H : Same (smp y u t) v)
include H

theorem targetAt_same (c : FanCaller (ST1.representative y.1)) : c.targetAt (k := k) (y, v) = c.targetAt (k := k) (y, u) := by
  funext j
  have := H.target (c.poolKey, j)
  dsimp only at this
  simp only [FanCaller.targetAt, targetSeed, this]

theorem target_same (c : FanCaller (ST1.representative y.1)) : c.target (k := k) (y, v) = c.target (k := k) (y, u) := by
  unfold FanCaller.target
  rw [targetAt_same H c]

theorem dir_same (f : ST1.Flag (ST4.size k)) : physicalDirection (k := k) (y, v) f = physicalDirection (k := k) (y, u) f := by
  have := fun q => H.sign q
  dsimp only at this
  simp only [physicalDirection, loopSign, this]

theorem trace_same (c : FanCaller (ST1.representative y.1)) : callerTrace (k := k) (y, v) c = callerTrace (k := k) (y, u) c := by
  unfold callerTrace
  rw [target_same H c]
  cases c.target (k := k) (y, u) with
  | none => rfl
  | some t => exact P962.peelTrace_congr y (dir_same H) _ _

theorem terminal_same (c : FanCaller (ST1.representative y.1)) : terminalCaller (k := k) (y, v) c = terminalCaller (k := k) (y, u) c := by
  unfold terminalCaller
  rw [target_same H c, trace_same H c]

omit H in
theorem fresh_same (D : EmbeddedDisk (ST1.representative y.1)) (b : Bool) (h : sourceSeed v D.key = sourceSeed u D.key) :
    freshCaller (k := k) (y, v) D b = freshCaller (k := k) (y, u) D b := by
  simp only [freshCaller, h]

omit H in
theorem detached_same (c : FanCaller (ST1.representative y.1)) (a : PeelEvent (ST1.representative y.1))
    (h : (detachedCaller (k := k) (y, u) c a).fresh = true → sourceSeed v a.child.key = sourceSeed u a.child.key) :
    detachedCaller (k := k) (y, v) c a = detachedCaller (k := k) (y, u) c a := by
  unfold detachedCaller at h ⊢
  cases hs : a.step with
  | face => simp only [hs] at h ⊢; exact fresh_same _ _ (h rfl)
  | bridge =>
    simp only [hs] at h ⊢
    split_ifs at h ⊢
    · exact fresh_same _ _ (h rfl)
    · rfl

/-- The step of a caller of the tree. -/
theorem detached_tree {A : S12.Address} {c} (hc : finiteCaller (smp y u t) A = some c) {a} (ha : a ∈ callerTrace (k := k) (y, u) c) :
    detachedCaller (k := k) (y, v) c a = detachedCaller (k := k) (y, u) c a ∧
      ∃ i, finiteCaller (smp y u t) (P873.child A i) = some (detachedCaller (k := k) (y, u) c a) := by
  obtain ⟨s, hs⟩ := List.getElem?_of_mem ha
  obtain ⟨i, hi⟩ := P1483.kid_name hc (s := s) (e := a) (by simp only [requestTrace, hc, Option.map_some, Option.getD_some]; exact hs)
  refine ⟨detached_same c a fun h => ?_, i, hi⟩
  have := H.source _ _ hi h
  rwa [P505.detachedCaller_disk] at this

theorem children_same {A : S12.Address} {c} (hc : finiteCaller (smp y u t) A = some c) :
    callerChildren (k := k) (y, v) c = callerChildren (k := k) (y, u) c := by
  unfold callerChildren
  rw [trace_same H c, terminal_same H c, List.map_congr_left fun a ha => (detached_tree H hc ha).1]

theorem descend_same (a : List ℕ) : ∀ {A : S12.Address} {c}, finiteCaller (smp y u t) A = some c →
    descendCaller (k := k) (y, v) c a = descendCaller (k := k) (y, u) c a := by
  induction a with
  | nil => intro A c _; rfl
  | cons i a ih =>
    intro A c hc
    simp only [descendCaller]
    rw [children_same H hc]
    cases hd : (callerChildren (k := k) (y, u) c)[i]? with
    | none => rfl
    | some d => exact ih (A := P873.child A i) (by rw [P873.finiteCaller_child, hc]; exact hd)

theorem finite_same (A : S12.Address) : finiteCaller (smp y v t) A = finiteCaller (smp y u t) A := by
  have h0 : embeddedCut (markedLoop (smp y v t)) = embeddedCut (markedLoop (smp y u t)) := rfl
  unfold finiteCaller
  rw [h0]
  cases hp : embeddedCut (markedLoop (smp y u t)) with
  | none => rfl
  | some pair =>
    have r1 : finiteCaller (smp y u t) [] = some (freshCaller (k := k) (y, u) pair.1 true) := by unfold finiteCaller; rw [hp]; rfl
    have r2 : finiteCaller (smp y u t) [0] = some (freshCaller (k := k) (y, u) pair.2 true) := by unfold finiteCaller; rw [hp]; rfl
    have e1 := fresh_same (k := k) (y := y) pair.1 true (H.source _ _ r1 rfl)
    have e2 := fresh_same (k := k) (y := y) pair.2 true (H.source _ _ r2 rfl)
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases A with
    | nil => exact congrArg some e1
    | cons i a =>
      cases i with
      | zero => exact (congrArg (fun c => descendCaller (k := k) (y, v) c a) e2).trans (descend_same H a r2)
      | succ i => exact (congrArg (fun c => descendCaller (k := k) (y, v) c (i :: a)) e1).trans (descend_same H (i :: a) r1)

theorem mosaic_descend (a : List ℕ) : ∀ {A : S12.Address} {c}, finiteCaller (smp y u t) A = some c →
    descendMosaicCaller (smp y v t) c a = descendMosaicCaller (smp y u t) c a := by
  induction a with
  | nil => intro A c _; rfl
  | cons i a ih =>
    intro A c hc
    have hb : palmBlue (smp y v t) = palmBlue (smp y u t) := rfl
    simp only [descendMosaicCaller, trace_same H c, hb]
    refine congrArg _ (funext fun q => ?_)
    split_ifs
    · rfl
    refine congrArg _ (funext fun j => ?_)
    cases he : (callerTrace (k := k) (y, u) c)[j]? with
    | none => rfl
    | some e =>
      obtain ⟨h1, l, h2⟩ := detached_tree H hc (List.mem_of_getElem? he)
      simp only [Option.bind_eq_bind, Option.bind_some, h1]
      exact ih h2

theorem mosaic_same (A : S12.Address) : mosaicCaller (smp y v t) A = mosaicCaller (smp y u t) A := by
  have h0 : embeddedCut (markedLoop (smp y v t)) = embeddedCut (markedLoop (smp y u t)) := rfl
  unfold mosaicCaller
  rw [h0]
  cases hp : embeddedCut (markedLoop (smp y u t)) with
  | none => rfl
  | some pair =>
    have r1 : finiteCaller (smp y u t) [] = some (freshCaller (k := k) (y, u) pair.1 true) := by unfold finiteCaller; rw [hp]; rfl
    have r2 : finiteCaller (smp y u t) [0] = some (freshCaller (k := k) (y, u) pair.2 true) := by unfold finiteCaller; rw [hp]; rfl
    have e1 := fresh_same (k := k) (y := y) pair.1 true (H.source _ _ r1 rfl)
    have e2 := fresh_same (k := k) (y := y) pair.2 true (H.source _ _ r2 rfl)
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases A with
    | nil => exact congrArg some e1
    | cons i a =>
      cases i with
      | zero => exact (congrArg (fun c => descendMosaicCaller (smp y v t) c a) e2).trans (mosaic_descend H a r2)
      | succ i => exact (congrArg (fun c => descendMosaicCaller (smp y v t) c (i :: a)) e1).trans (mosaic_descend H (i :: a) r1)

/-- The nodes of the finite tree. -/
theorem primary_same (P unit : ℝ) (A : S12.Address) : finitePrimary (smp y v t) P unit A = finitePrimary (smp y u t) P unit A := by
  simp only [finitePrimary]
  rw [finite_same H A]
  cases hc : finiteCaller (smp y u t) A with
  | none => rfl
  | some c =>
    refine congrArg Sum.inr ?_
    have h1 : callerPath (k := k) (y, v) c P = callerPath (k := k) (y, u) c P := by
      unfold callerPath; rw [target_same H c, trace_same H c]
    have h2 : (if c.fresh = true ∧ 0 < c.disk.filling.1 then sourceSeed v c.disk.key else 0) =
        if c.fresh = true ∧ 0 < c.disk.filling.1 then sourceSeed u c.disk.key else 0 := by
      split_ifs with h
      · exact H.source _ _ hc h.1
      · rfl
    simp only [callerNode, callerDirection, trace_same H c, h1, h2, targetAt_same H c, dir_same H]

theorem trace_request (A : S12.Address) : requestTrace (smp y v t) A = requestTrace (smp y u t) A := by
  have h : callerTrace (k := k) (y, v) = callerTrace (k := k) (y, u) := funext (trace_same H)
  simp only [requestTrace, finite_same H A, h]

theorem keys_same (h : ℕ) : chartMarkKeys (smp y v t) h = chartMarkKeys (smp y u t) h := by
  have h1 : ∀ a, poolBirth (smp y v t) a = poolBirth (smp y u t) a := fun a => by
    unfold poolBirth
    simp only [mosaic_same H]
    cases mosaicCaller (smp y u t) a <;> rfl
  have h2 : ∀ a, targetPoolIndex (smp y v t) a = targetPoolIndex (smp y u t) a := fun a => by
    unfold targetPoolIndex
    rw [mosaic_same H a]
    cases mosaicCaller (smp y u t) a with
    | none => rfl
    | some c => simp only [targetAt_same H c]
  have h3 : callerMarkKeys (smp y v t) = callerMarkKeys (smp y u t) := funext fun a => by unfold callerMarkKeys; rw [h1, h2]
  unfold chartMarkKeys
  rw [h3]

/-- The two tapes agree at all requests. -/
theorem agree_same (hu : ∀ q, u q ∈ Ioo (0:ℝ) 1) (hv : ∀ q, v q ∈ Ioo (0:ℝ) 1) (h : ℕ) :
    P1115.Agree (M := y.1) h (y.2, u) (y.2, v) t := by
  have h1 : ∀ a, mosaicCaller (P564.tapeAt y.1 t (y.2, v)) a = mosaicCaller (P564.tapeAt y.1 t (y.2, u)) a := mosaic_same H
  refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ i _ => (h1 _).symm⟩
  · refine Prod.ext (h1 _).symm (Prod.ext ?_ ?_)
    · change (mosaicCaller (smp y u t) q.address).bind (fun c : FanCaller (ST1.representative y.1) => c.target (k := k) (y, u)) =
        (mosaicCaller (smp y v t) q.address).bind (fun c : FanCaller (ST1.representative y.1) => c.target (k := k) (y, v))
      rw [mosaic_same H]
      exact congrArg _ (funext fun c => (target_same H c).symm)
    · change ((mosaicCaller (smp y u t) q.address).map (callerTrace (k := k) (y, u))).getD [] =
        ((mosaicCaller (smp y v t) q.address).map (callerTrace (k := k) (y, v))).getD []
      rw [mosaic_same H, show callerTrace (k := k) (y, v) = callerTrace (k := k) (y, u) from funext (trace_same H)]
  · unfold P1115.sourceOk
    rw [h1]
    cases mosaicCaller (P564.tapeAt y.1 t (y.2, u)) q.address with
    | none => rfl
    | some c => exact iff_of_true (hu _) (hv _)

theorem admissible_same (hu : ∀ q, u q ∈ Ioo (0:ℝ) 1) (hv : ∀ q, v q ∈ Ioo (0:ℝ) 1) (P : ℝ) (h : ℕ) (m : MosaicMarks) :
    finiteMosaicAdmissible (smp y v t) P h m = finiteMosaicAdmissible (smp y u t) P h m :=
  (P1115.admissible_congr (agree_same H hu hv h) P m).symm

theorem code_same (hu : ∀ q, u q ∈ Ioo (0:ℝ) 1) (hv : ∀ q, v q ∈ Ioo (0:ℝ) 1) (P : ℝ) (h : ℕ) (m : MosaicMarks) (G : List (List ℕ)) :
    finiteChartCode (smp y v t) P h m G = finiteChartCode (smp y u t) P h m G := by
  refine P536.chartCode_congr ?_ (keys_same H h)
  have e : finiteMosaicPieces (smp y v t) P h m = _ := P1115.pieces_agree (agree_same H hu hv h) P m
  have e' : (finiteMosaicPieces (smp y v t) P h m).map (P536.toBase (smp y v t)) =
      (finiteMosaicPieces (smp y u t) P h m).map (P536.toBase (smp y u t)) := by
    refine (congrArg (List.map (P536.toBase (smp y v t))) e).trans ?_
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    have hb : P536.freshBit (smp y v t) (P564.conv (M := y.1) (t := t) (y.2, u) (y.2, v) p) = P536.freshBit (smp y u t) p :=
      congrArg (fun o : Option (FanCaller (ST1.representative y.1)) => (o.map fun c : FanCaller (ST1.representative y.1) => c.fresh).getD false)
        (mosaic_same H p.request.address)
    exact congrArg (fun s => P536.withBit (smp y u t) s p) hb
  exact congrArg (fun l => (⟨k, y.1, t, l⟩ : P536.Code)) e'

end one
end CriticalFK.P1821
