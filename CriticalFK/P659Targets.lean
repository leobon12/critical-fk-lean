import CriticalFK.P659Traces
import CriticalFK.P659Lists
import CriticalFK.P656Initial

/-! P659: sources and inherited target lists under an ambient correspondence. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

structure Marked (S : Across x y) (twist : Bool) : Prop where
  seeds : ∀ D E, DiskRel S.rel D E → E.blue=(twist ^^ D.blue) →
    0<D.filling.1 → sourceSeed x.2 D.key=sourceSeed y.2 E.key ∧
      ∀ j, targetSeed x.2 D.key j=targetSeed y.2 E.key j

structure CallerRel (S : Across x y) (twist : Bool)
    (c : FanCaller (ST1.representative x.1.1))
    (d : FanCaller (ST1.representative y.1.1)) : Prop where
  disks : DiskRel S.rel c.disk d.disk
  blue : d.disk.blue=(twist ^^ c.disk.blue)
  source : d.sourceIndex=c.sourceIndex
  fresh : d.fresh=c.fresh
  positive : d.positive=c.positive
  rim : d.originalRim=c.originalRim.map S.names
  eligible : d.eligible=c.eligible.map S.names
  pool : 0<c.disk.filling.1 → ∀ j, targetSeed x.2 c.poolKey j=targetSeed y.2 d.poolKey j

variable {S : Across x y} {twist : Bool}
  {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}

theorem CallerRel.per (h : CallerRel S twist c d) : d.disk.filling.1=c.disk.filling.1 :=
  (congrArg Sigma.fst h.disks.choose).symm

theorem fresh_related (hM : Marked S twist) {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)} (h : DiskRel S.rel D E)
    (hb : E.blue=(twist ^^ D.blue)) (pos : Bool) :
    CallerRel S twist (freshCaller x D pos) (freshCaller y E pos) := by
  have hp := congrArg Sigma.fst h.choose
  have hsource : (freshCaller y E pos).sourceIndex=(freshCaller x D pos).sourceIndex := by
    rcases Nat.eq_zero_or_pos D.filling.1 with h0 | h0
    · simp [freshCaller,← hp,h0,cyclicSlot]
    · simp [freshCaller,cyclicSlot,← hp,(hM.seeds D E h hb h0).1]
  refine ⟨h,hb,hsource,rfl,rfl,?_,h.boundary S.number,?_⟩
  · change E.boundary.rotate (freshCaller y E pos).sourceIndex=
      (D.boundary.rotate (freshCaller x D pos).sourceIndex).map S.names
    rw [hsource,h.boundary S.number,List.map_rotate]
  · exact fun hp => (hM.seeds D E h hb hp).2

theorem CallerRel.active (h : CallerRel S twist c d) (hv : CallerValid c)
    (hp : 0<c.disk.filling.1) : d.active=S.names c.active := by
  unfold FanCaller.active
  rw [h.source,h.disks.boundary S.number]
  exact getD_map_of_lt (by rw [boundary_length]; exact hv.2.2.resolve_right (by omega)) _

theorem CallerRel.targetAt (h : CallerRel S twist c d) (hp : 0<c.disk.filling.1) (j : ℕ) :
    d.targetAt y j=(c.targetAt x j).map S.names := by
  unfold FanCaller.targetAt
  rw [h.rim,List.length_map,← h.pool hp]
  cases hi : cyclicSlot c.originalRim.length (targetSeed x.2 c.poolKey j) with
  | none => rfl
  | some i => simp [List.getElem?_map]

theorem target_zero (hv : CallerValid c) (hp : c.disk.filling.1=0) : c.target x=none := by
  have hb : c.disk.boundary=[] := List.length_eq_zero_iff.mp ((boundary_length c.disk).trans hp)
  unfold FanCaller.target
  split_ifs with ht
  · obtain ⟨j,t,ht,hm,hne⟩ := ht
    have := hv.2.1 t hm
    simp [hb] at this
  · rfl

theorem CallerRel.target (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) : d.target y=(c.target x).map S.names := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · rw [target_zero hv hp,target_zero hv' (h.per.trans hp)]; rfl
  have ha := h.active hv hp
  have he (j : ℕ) : (∃ t, d.targetAt y j=some t ∧ t∈d.eligible ∧ t≠d.active) ↔
      (∃ t, c.targetAt x j=some t ∧ t∈c.eligible ∧ t≠c.active) := by
    rw [h.targetAt hp,h.eligible,ha]
    constructor
    · rintro ⟨t,ht,hm,hne⟩
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp ht
      exact ⟨u,hu,by simpa using hm,fun hh => hne (congrArg S.names hh)⟩
    · rintro ⟨t,ht,hm,hne⟩
      exact ⟨S.names t,by simp [ht],List.mem_map.mpr ⟨t,hm,rfl⟩,
        fun hh => hne (S.names.injective hh)⟩
  have heq : (fun j => ∃ t, d.targetAt y j=some t ∧ t∈d.eligible ∧ t≠d.active)=
      (fun j => ∃ t, c.targetAt x j=some t ∧ t∈c.eligible ∧ t≠c.active) :=
    funext fun j => propext (he j)
  unfold FanCaller.target
  simp only [heq]
  split_ifs with hex
  · exact h.targetAt hp _
  · rfl

theorem CallerRel.split (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) : callerSplit y d=callerSplit x c := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · have hb : c.disk.boundary=[] := List.length_eq_zero_iff.mp ((boundary_length c.disk).trans hp)
    simp [callerSplit,h.disks.boundary S.number,hb,frameAt,SlotFrame.lengths]
  · have ha := h.active hv hp
    unfold callerSplit
    rw [h.disks.boundary S.number,h.source,h.target hv hv',ha,Option.getD_map,
      idxOf_map_perm,frameAt_map (by rw [boundary_length]; exact hp),frameMap_lengths]

#print axioms CallerRel.target
end CriticalFK.P659
