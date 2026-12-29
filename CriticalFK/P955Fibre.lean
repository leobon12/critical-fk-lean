import CriticalFK.P955Geometry
import CriticalFK.P955Swap
import CriticalFK.P842Keys

/-! P955: one filling. The trace and the root numbers do not read the copied coordinates. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P955
open I01 S48 P657 P842 P656 P659

section trace
variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Window)

abbrev Trace := List (PeelEvent (ST1.representative J.sample.1))

def trace (u : Seeds) : Trace J := callerTrace (seeded J u) (startCaller J u w)

variable {J}

def keyOf (tr : Trace J) (a : Slots) : Option SeedKey :=
  match tr[a.1]? with
  | none => none
  | some ev => if 0 < ev.child.filling.1 then
      (sideOption ev.child).bind fun A => localKeys A.loopsMap A.births a.2 else none

theorem copiedKey_eq (hJ : joinedDisk D.2 = some J) (u : Seeds) (i : ℕ) (q : SeedKey) :
    copiedKey w (D,u) i q = keyOf (trace J w u) (i,q) := by
  simp only [copiedKey,hJ,keyOf,trace]
  cases (callerTrace (seeded J u) (startCaller J u w))[i]? <;> rfl

theorem rawTapes_eq (hJ : joinedDisk D.2 = some J) (u : Seeds) (v : Tapes) :
    rawTapes w ((D,u),v) = mix (keyOf (trace J w u)) (u,v) := by
  funext i q
  simp only [rawTapes,mix,copiedKey_eq w hJ]
  cases keyOf (trace J w u) (i,q) <;> rfl

theorem keyOf_spec {tr : Trace J} {i q r} (h : keyOf tr (i,q) = some r) :
    ∃ ev B, tr[i]? = some ev ∧ 0 < ev.child.filling.1 ∧ sideOption ev.child = some B ∧
      localKeys B.loopsMap B.births q = some r := by
  unfold keyOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i ev hev
    split_ifs at h with hp
    obtain ⟨B,hB,hq⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨ev,B,hev,hp,hB,hq⟩

theorem target_congr {k : ℕ} (y : ST1.Sample (ST4.size k)) {u v : Seeds}
    (c : FanCaller (ST1.representative y.1))
    (h : ∀ j, u (2,c.poolKey,j) = v (2,c.poolKey,j)) : c.target (y,u) = c.target (y,v) := by
  have ha : c.targetAt (y,u) = c.targetAt (y,v) := by
    funext j
    simp only [FanCaller.targetAt,targetSeed,h]
  unfold FanCaller.target
  rw [ha]

theorem start_disk (u : Seeds) : (startCaller J u w).disk = J.interior ∧
    (startCaller J u w).poolKey = J.interior.key := by
  cases w <;> exact ⟨rfl,rfl⟩

theorem start_congr {u v : Seeds}
    (h : u (1,J.interior.key,0) = v (1,J.interior.key,0)) :
    startCaller J u w = startCaller J v w := by
  rw [P800.startCaller_eq,P800.startCaller_eq]
  simp only [sourceSeed,h]

/-- Equality of the root numbers and of the coins outside all children. -/
theorem trace_congr (hJ : J.Exact) {u v : Seeds}
    (h1 : ∀ (c : Fin 6) j, c = 1 ∨ c = 2 → u (c,J.interior.key,j) = v (c,J.interior.key,j))
    (h0 : ∀ t, (∀ a ∈ trace J w u, ∀ b, a.child.dart b ≠ .inl t) →
      physicalDirection (seeded J u) t = physicalDirection (seeded J v) t) :
    trace J w u = trace J w v := by
  have hs : startCaller J u w = startCaller J v w := start_congr w (h1 1 0 (.inl rfl))
  obtain ⟨hd,hk⟩ := start_disk (J:=J) w u
  unfold trace at h0 ⊢
  rw [← hs]
  generalize startCaller J u w = c at *
  have ht : c.target (seeded J u) = c.target (seeded J v) :=
    target_congr J.sample c fun j => by rw [hk]; exact h1 2 j (.inr rfl)
  unfold callerTrace at h0 ⊢
  rw [← ht]
  cases hc : c.target (seeded J u) with
  | none => rfl
  | some t =>
    simp only [hc] at h0
    refine trace_transfer J.sample _ ?_ fun t _ hh => h0 t hh
    change Located c.disk
    rw [hd]
    exact cap_located hJ

theorem trace_child_located (hJ : J.Exact) (u : Seeds) :
    ∀ a ∈ trace J w u, Located a.child := by
  intro a ha
  unfold trace callerTrace routeTrace at ha
  split at ha
  · simp at ha
  · have hl : Located (startCaller J u w).disk := by
      rw [(start_disk w u).1]
      exact cap_located hJ
    exact (trace_located (x := seeded J u) _ (z := ⟨(startCaller J u w).disk,_⟩) hl a ha).1

/-- A copied loop coordinate belongs to a loop which stays inside the child. -/
theorem copied_loop (hJ : J.Exact) (u : Seeds) {a : Slots} {t}
    (h : keyOf (trace J w u) a =
      some (0,[],physicalLoopKey (ST1.representative J.sample.1) t)) :
    ∃ ev ∈ trace J w u, ∃ b, ev.child.dart b = .inl t := by
  obtain ⟨ev,B,hev,_,_,hq⟩ := keyOf_spec h
  have hm : ev ∈ trace J w u := List.mem_of_getElem? hev
  refine ⟨ev,hm,?_⟩
  rcases localKeys_cases hq with ⟨i,j,_,hv,hi⟩ | ⟨c,b,b',j,hc,_,hv,_⟩
  · have hj : physicalLoopKey (ST1.representative J.sample.1) t = j :=
      congrArg (fun q : SeedKey => q.2.2) hv
    change translatedLoop ev.child B.cap i = some j at hi
    unfold translatedLoop at hi
    split at hi
    · rename_i hex
      have he := Option.some.inj hi
      obtain ⟨_,_,hd⟩ := hex.choose_spec.choose_spec.choose_spec
      exact loop_closed (trace_child_located w hJ u ev hm) ⟨_,hd⟩ (he.trans hj.symm)
    · cases hi
  · have he := congrArg Prod.fst hv
    rcases hc with rfl | rfl <;> norm_num at he

variable (hc : CapGeometry) (hk : 2 ≤ D.1) (hw : ValidWindow D.1 w)
  (hJ : joinedDisk D.2 = some J)
include hc hk hw hJ

theorem cap_keys (u : Seeds) : ∃ K : TraceChild J u w → SeedKey → Option SeedKey,
    (∀ e B, sideOption e.val.2.child = some B → localKeys B.loopsMap B.births = K e) ∧
    (∀ e f q r v, K e q = some v → K f r = some v → e = f ∧ q = r) ∧
    ∀ e q (c : Fin 6) j, c = 1 ∨ c = 2 → K e q ≠ some (c,J.interior.key,j) := by
  obtain ⟨A,ha,hi,hr⟩ := hc D hk u w hw J hJ
  refine ⟨fun e => localKeys (A e).loopsMap (A e).births,fun e B hB => ?_,hi,hr⟩
  obtain ⟨B',hB',he⟩ := canonical_keys J u w A ha e
  obtain rfl := Option.some.inj (hB.symm.trans hB')
  exact he

theorem keyOf_injective (u : Seeds) (a b : Slots) (r : SeedKey)
    (ha : keyOf (trace J w u) a = some r) (hb : keyOf (trace J w u) b = some r) : a = b := by
  obtain ⟨K,hK,hi,_⟩ := cap_keys w hc hk hw hJ u
  obtain ⟨i,q⟩ := a
  obtain ⟨j,s⟩ := b
  obtain ⟨ev,B,h1,h2,h3,h4⟩ := keyOf_spec ha
  obtain ⟨ev',B',h1',h2',h3',h4'⟩ := keyOf_spec hb
  rw [hK ⟨(i,ev),h1,h2⟩ B h3] at h4
  rw [hK ⟨(j,ev'),h1',h2'⟩ B' h3'] at h4'
  obtain ⟨he,hq⟩ := hi _ _ _ _ _ h4 h4'
  exact Prod.ext (congrArg (fun e => e.val.1) he) hq

theorem keyOf_root (u : Seeds) (a : Slots) (c : Fin 6) (j : ℕ) (h : c = 1 ∨ c = 2) :
    keyOf (trace J w u) a ≠ some (c,J.interior.key,j) := by
  intro ha
  obtain ⟨K,hK,_,hr⟩ := cap_keys w hc hk hw hJ u
  obtain ⟨ev,B,h1,h2,h3,h4⟩ := keyOf_spec ha
  rw [hK ⟨(a.1,ev),h1,h2⟩ B h3] at h4
  exact hr _ _ c j h h4

/-- The complete stability statement. -/
theorem stable (u v : Seeds)
    (h : ∀ r, (∀ a, keyOf (trace J w u) a ≠ some r) → u r = v r) :
    trace J w u = trace J w v ∧ rootNumbers (D,u) = rootNumbers (D,v) := by
  have hE : J.Exact := by
    unfold joinedDisk at hJ
    split at hJ
    · rename_i hh
      cases hJ
      exact hh.choose_spec
    · cases hJ
  have h1 : ∀ (c : Fin 6) j, c = 1 ∨ c = 2 → u (c,J.interior.key,j) = v (c,J.interior.key,j) :=
    fun c j hcj => h _ fun a => keyOf_root w hc hk hw hJ u a c j hcj
  refine ⟨trace_congr w hE h1 fun t ht => ?_,?_⟩
  · have hh := h (0,[],physicalLoopKey (ST1.representative J.sample.1) t) fun a ha => by
      obtain ⟨ev,hm,b,hb⟩ := copied_loop w hE u ha
      exact ht ev hm b hb
    simp only [physicalDirection,loopSign]
    simp only [hh]
  · simp only [rootNumbers,hJ,sourceSeed]
    exact Prod.ext (h1 1 0 (.inl rfl)) (funext fun j => h1 2 j (.inr rfl))

end trace
end CriticalFK.P955

#print axioms CriticalFK.P955.stable
#print axioms CriticalFK.P955.keyOf_injective
