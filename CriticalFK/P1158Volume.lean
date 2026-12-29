import CriticalFK.P1158Lift

/-! P1158: volumes. The triangles of a disk are counted by its crossed darts, which are links of the map;
so volumes are nested, and no disk has more triangles than the sphere. This holds for every sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1158
open I01 P594 S03

/-- Crossed darts of the disk are links of the map. -/
def Crosses {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : Prop :=
  ∀ a, diskCrossed D.filling.2 a ↔ ∃ t, D.dart a = .inl t

variable {k : ℕ} {x : FiniteSample k}

theorem bridge_crosses {z : PeelState (ST1.representative x.1.1)} {D E} (hz : Crosses z.disk)
    (h : EmbeddedBridge z D E) : Crosses D ∧ Crosses E := by
  obtain ⟨e, ⟨-, -, hc, -⟩, hD, hE, -⟩ := h
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [hD, ← hz, ← hc]; rfl
  · rw [hE, ← hz, ← hc]; rfl

theorem event_crosses {z : PeelState (ST1.representative x.1.1)} {a} (hz : Crosses z.disk)
    (h : IsPeelEvent x z a) : Crosses a.child ∧ Crosses a.after.disk := by
  obtain ⟨-, -, -, -, h⟩ := h
  rcases a with ⟨s, ins, C, E⟩
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨-, -, -, hB, -⟩ := h
    split_ifs at hB
    · exact bridge_crosses hz hB
    · exact (bridge_crosses hz hB).symm
  · obtain ⟨-, -, hF, -⟩ := h
    obtain ⟨-, -, -, e, ⟨-, -, hc, -⟩, hD, hE, -⟩ := hF
    refine ⟨fun a => ?_, fun a => ?_⟩
    · dsimp only at hD ⊢
      rw [hD, ← hz, ← hc]; rfl
    · dsimp only at hE ⊢
      rw [hE, ← hz, ← hc]; rfl

theorem trace_crosses (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)} (hz : Crosses z.disk) {a}
    (ha : a ∈ peelTrace x fuel z) : Crosses a.child ∧ Crosses a.after.disk := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
      simp only [peelTrace, hn, List.mem_cons] at ha
      have hb := event_crosses hz (P656.nextPeel_some hn)
      rcases ha with rfl | ha
      · exact hb
      · exact ih hb.2 ha

theorem caller_trace_crosses {c : FanCaller (ST1.representative x.1.1)} (hc : Crosses c.disk) {a}
    (ha : a ∈ callerTrace x c) : Crosses a.child ∧ Crosses a.after.disk := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact trace_crosses _ hc ha

theorem child_crosses {c : FanCaller (ST1.representative x.1.1)} (hc : Crosses c.disk) {e}
    (he : e ∈ callerChildren x c) : Crosses e.disk := by
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at he
  rcases he with ⟨a, ha, rfl⟩ | he
  · rw [P505.detachedCaller_disk]; exact (caller_trace_crosses hc ha).1
  · unfold terminalCaller at he
    cases ht : c.target x with
    | none => simp [ht] at he
    | some t =>
      simp only [ht, bind, Option.bind] at he
      cases hl : (callerTrace x c).getLast? with
      | none =>
        simp only [hl, Option.map_none, Option.getD_none] at he
        split_ifs at he; cases he; exact hc
      | some a =>
        simp only [hl, Option.map_some, Option.getD_some] at he
        split_ifs at he; cases he
        exact (caller_trace_crosses hc (List.mem_of_getLast? hl)).2

theorem descend_crosses (a : List ℕ) {c d : FanCaller (ST1.representative x.1.1)} (hc : Crosses c.disk)
    (h : descendCaller x c a = some d) : Crosses d.disk := by
  induction a generalizing c with
  | nil => cases h; exact hc
  | cons i a ih =>
    simp only [descendCaller, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, h⟩ := h
    exact ih (child_crosses hc (List.mem_of_getElem? he)) h

theorem cut_crosses {n : ℕ+} {m : MarkedLoop n} {pair} (h : embeddedCut m = some pair) :
    Crosses pair.1 ∧ Crosses pair.2 := by
  unfold embeddedCut at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨q, -, h⟩ := h
  split_ifs at h with he
  cases h
  have hc := he.choose_spec.2.2.1
  refine ⟨fun a => ?_, fun a => ?_⟩
  · dsimp only
    rw [hc, Equiv.apply_symm_apply]; rfl
  · dsimp only
    rw [hc, Equiv.apply_symm_apply]; rfl

theorem finiteCaller_crosses {y : PalmSample} {a : S12.Address} {c} (h : finiteCaller y a = some c) :
    Crosses c.disk := by
  unfold finiteCaller at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨pair, hp, h⟩ := h
  have hi := cut_crosses hp
  rcases a with _ | ⟨_ | i, a⟩
  · cases h; exact hi.1
  · exact descend_crosses (x := y.2.1) a hi.2 h
  · exact descend_crosses (x := y.2.1) (i :: a) hi.1 h

/-- Two flags for every triangle. -/
theorem crosses_card {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (hc : Crosses D)
    (hi : Function.Injective D.dart) :
    Nat.card {t : ST1.Flag n // Sum.inl t ∈ range D.dart} = 2 * diskVolume D.filling.2 := by
  rw [← P84.crossed_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun a : {d // diskCrossed D.filling.2 d} =>
      ⟨((hc a.1).1 a.2).choose, a.1, ((hc a.1).1 a.2).choose_spec⟩) ⟨fun a b h => ?_, ?_⟩)
  · have h1 := congrArg (Sum.inl (β := TutteTriangle M)) (Subtype.ext_iff.1 h)
    exact Subtype.ext (hi (((hc a.1).1 a.2).choose_spec.trans
      (h1.trans ((hc b.1).1 b.2).choose_spec.symm)))
  · rintro ⟨t, a, ha⟩
    refine ⟨⟨a, (hc a).2 ⟨t, ha⟩⟩, Subtype.ext ?_⟩
    exact Sum.inl_injective (((hc a).1 ((hc a).2 ⟨t, ha⟩)).choose_spec.symm.trans ha)

theorem volume_mono {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M} (hD : Crosses D)
    (hE : Crosses E) (iD : Function.Injective D.dart) (iE : Function.Injective E.dart)
    (h : range D.dart ⊆ range E.dart) : diskVolume D.filling.2 ≤ diskVolume E.filling.2 := by
  have h1 := Nat.card_le_card_of_injective
    (fun t : {t : ST1.Flag n // Sum.inl t ∈ range D.dart} =>
      (⟨t.1, h t.2⟩ : {t : ST1.Flag n // Sum.inl t ∈ range E.dart}))
    fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  rw [crosses_card hD iD, crosses_card hE iE] at h1
  omega

theorem diskSize_le (a : S12.Address) (y : PalmSample) : diskSize a y ≤ sphereSize y := by
  unfold diskSize sphereSize
  cases h : finiteCaller y a with
  | none => simp
  | some c =>
    have h1 := crosses_card (finiteCaller_crosses h) (P505.finiteCaller_injective y a h)
    have h2 := Nat.card_le_card_of_injective
      (Subtype.val : {t : ST1.Flag (ST4.size y.1) // Sum.inl t ∈ range c.disk.dart} → _)
      Subtype.val_injective
    have h3 : Nat.card (ST1.Flag (ST4.size y.1)) = 4 * (y.1 + 1) := by
      simp [ST1.Flag, ST1.Dart, ST4.size]; ring
    rw [h1, h3] at h2
    simp only [Option.map_some, Option.getD_some]
    omega

theorem descend_append {c : FanCaller (ST1.representative x.1.1)} (a b : List ℕ) :
    descendCaller x c (a ++ b) = (descendCaller x c a).bind fun d => descendCaller x d b := by
  induction a generalizing c with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, descendCaller]
    cases (callerChildren x c)[i]? with
    | none => rfl
    | some e => simpa using ih

/-- The disk at l lies in the disk at a. -/
theorem above_subset {y : PalmSample} {a l : S12.Address} (h : Above a l) {d} (hd : finiteCaller y l = some d) :
    ∃ c, finiteCaller y a = some c ∧ range d.disk.dart ⊆ range c.disk.dart := by
  have h0 := hd
  unfold finiteCaller at hd ⊢
  simp only [bind, Option.bind_eq_some_iff] at hd ⊢
  obtain ⟨pair, hp, hd⟩ := hd
  rcases h with ⟨rfl, hl, hh⟩ | ⟨ha, ⟨b, rfl⟩, -⟩
  · rcases l with _ | ⟨_ | i, l⟩
    · exact absurd rfl hl
    · exact absurd rfl hh
    · exact ⟨_, ⟨pair, hp, rfl⟩, P913.descend_subset (x := y.2.1) (i :: l) hd⟩
  · rcases a with _ | ⟨_ | i, a⟩
    · exact absurd rfl ha
    · have h2 : descendCaller y.2.1 (freshCaller y.2.1 pair.2 true) (a ++ b) = some d := hd
      rw [descend_append, Option.bind_eq_some_iff] at h2
      obtain ⟨c, hc, h2⟩ := h2
      exact ⟨c, ⟨pair, hp, hc⟩, P913.descend_subset (x := y.2.1) b h2⟩
    · have h2 : descendCaller y.2.1 (freshCaller y.2.1 pair.1 true) ((i :: a) ++ b) = some d := hd
      rw [descend_append, Option.bind_eq_some_iff] at h2
      obtain ⟨c, hc, h2⟩ := h2
      exact ⟨c, ⟨pair, hp, hc⟩, P913.descend_subset (x := y.2.1) b h2⟩

theorem diskSize_nested {y : PalmSample} {a l : S12.Address} (h : Above a l) :
    diskSize l y ≤ diskSize a y := by
  unfold diskSize
  cases hd : finiteCaller y l with
  | none => simp
  | some d =>
    obtain ⟨c, hc, hs⟩ := above_subset h hd
    rw [hc]
    exact volume_mono (finiteCaller_crosses hd) (finiteCaller_crosses hc)
      (P505.finiteCaller_injective y l hd) (P505.finiteCaller_injective y a hc) hs

end CriticalFK.P1158
