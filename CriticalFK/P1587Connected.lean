import CriticalFK.P1587Ring
import CriticalFK.P506Repair
import CriticalFK.P661Root

/-! P1587: the cell of a disk of the fan is connected, and the central loop lies outside of the cells of all callers. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1587
open I01 S03 S08 S48 ST1 P490 P84 P872

variable {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M} {L : Interface M.1.val M.2}

theorem bary_connected (i : Fin 3) : IsPreconnected {p : Triangle | barycentric p i = 0} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have h : Convex ℝ {q : ℝ × ℝ | (![1 - q.1 - q.2, q.1, q.2] : Fin 3 → ℝ) i = 0} := by
    intro p hp q hq a b _ _ hab
    fin_cases i
    · simp only [mem_ofPred_eq, Fin.zero_eta, Matrix.cons_val_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hp hq ⊢
      linear_combination a * hp + b * hq - hab
    · simp at hp hq ⊢; simp [hp, hq]
    · simp at hp hq ⊢; simp [hp, hq]
  have e : (Subtype.val '' {p : Triangle | barycentric p i = 0}) =
      triangleSet ∩ {q : ℝ × ℝ | (![1 - q.1 - q.2, q.1, q.2] : Fin 3 → ℝ) i = 0} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨q, h1⟩, h2, rfl⟩
  rw [e]
  exact (P84.triangle_convex.inter h).isPreconnected

theorem side_connected (i : Fin 3) (t : Flag n) : IsPreconnected (side M i t) :=
  (bary_connected i).image _ (inclusion_continuous _ t).continuousOn

theorem trace_connected (a : TutteSide M) : IsPreconnected (tutteSideTrace M a) := by
  cases a with
  | inl t => exact side_connected 1 t
  | inr q =>
    rw [base_trace (triangle_flag q)]
    set t := triangleFlag M q
    set i : Fin 3 := if t.1.1 ∈ M.2 then 2 else 0 with hi
    -- the common corner is the edge midpoint
    refine (side_connected i t).union (flagInclusion M.1.val t (triangleCorner 1)) ⟨_, ?_, rfl⟩ ?_ (side_connected i _)
    · change barycentric (triangleCorner 1) i = 0
      rw [hi]; split_ifs <;> simp [barycentric, triangleCorner]
    · refine ⟨triangleCorner 1, ?_, ?_⟩
      · change barycentric (triangleCorner 1) i = 0
        rw [hi]; split_ifs <;> simp [barycentric, triangleCorner]
      · unfold seam
        split_ifs
        · exact P84.inclusion_side M t 0 _ (by simp [barycentric, triangleCorner])
        · exact P84.inclusion_side M t 2 _ (by simp [barycentric, triangleCorner])

/-- **The cell is connected.** -/
theorem Ringed.connected (H : Ringed D L) : IsPreconnected D.cell := by
  obtain ⟨b, hb⟩ := P490.bd_exists D.filling.2 H.pos 0
  set p := sideOrigin M (D.dart b) with hp
  have hor : ∀ a, sideOrigin M (D.dart a) ∈ tutteSideTrace M (D.dart a) := fun a => P506.sideOrigin_mem_trace M _
  have hpc : p ∈ D.cell := mem_edge b (hor b)
  have key : ∀ a, sideOrigin M (D.dart a) ∈ connectedComponentIn D.cell p := by
    have hfl : ∀ a, sideOrigin M (D.dart a) ∈ connectedComponentIn D.cell p →
        tutteSideTrace M (D.dart a) ⊆ connectedComponentIn D.cell p := fun a ha => by
      rw [connectedComponentIn_eq ha]
      exact (trace_connected _).subset_connectedComponentIn (hor a) (mem_edge a)
    have h2 : ∀ a, sideOrigin M (D.dart a) ∈ connectedComponentIn D.cell p →
        sideOrigin M (D.dart (diskFlip D.filling.2 a)) ∈ connectedComponentIn D.cell p := fun a ha => by
      refine hfl a ha ?_
      have h := hor (diskFlip D.filling.2 a)
      rw [H.loc.flip] at h ⊢
      cases hd : D.dart a with
      | inl t =>
        rw [hd] at h
        exact (side_across 1 t).subset h
      | inr q => rw [hd] at h; rwa [base_flip] at h
    refine P490.connected D.filling.2 (fun a ha => ?_) (fun a ha => ?_) h2
    · cases hb.symm.trans ha
      exact mem_connectedComponentIn hpc
    · have h := Turn.next H.loc.vertex a
      rw [h]; exact h2 a ha
  have hall : D.cell ⊆ connectedComponentIn D.cell p := by
    intro y hy
    rcases hy with (hy | hy) | ⟨h0, -⟩
    · obtain ⟨t, ⟨a, -, u, hu, ht⟩, hy⟩ := mem_iUnion₂.1 hy
      have hfl : ∀ v, InD D v → range (flagInclusion M.1.val v) ⊆ connectedComponentIn D.cell p := by
        rintro v ⟨a, ha⟩
        have h1 := key a
        rw [connectedComponentIn_eq h1]
        refine (isPreconnected_range (inclusion_continuous _ v)).subset_connectedComponentIn ?_ (H.flags_sub ⟨a, ha⟩)
        rw [ha]; exact ⟨_, rfl⟩
      rcases (P70.triangleOf_eq_iff M u t).1 ht with rfl | rfl
      · exact hfl _ ⟨a, hu⟩ hy
      · exact hfl _ (H.seam_in ⟨a, hu⟩) hy
    · obtain ⟨a, hy⟩ := mem_iUnion.1 hy
      have h1 := key a
      rw [connectedComponentIn_eq h1]
      exact (trace_connected _).subset_connectedComponentIn (hor a) (mem_edge a) hy
    · exact absurd h0 H.pos.ne'
  have : D.cell = connectedComponentIn D.cell p := hall.antisymm (connectedComponentIn_subset _ _)
  rw [this]; exact isPreconnected_connectedComponentIn

/-! ## The central loop -/

theorem descend_sub {k : ℕ} {x : FiniteSample k} (l : List ℕ) :
    ∀ {c d : FanCaller (representative x.1.1)}, descendCaller x c l = some d → range d.disk.dart ⊆ range c.disk.dart := by
  induction l with
  | nil => intro c d h; cases Option.some.inj h; exact subset_rfl
  | cons i l ih =>
    intro c d h
    simp only [descendCaller, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, h⟩ := h
    exact (ih h).trans ((P913.children_split c).2 e (List.mem_of_getElem? he))

/-- All flags of the marked loop are in the ring of the cut. -/
theorem ring_all {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {A : Disk k} {B : Disk l}
    {e : TutteSide (representative m.map) ≃ RingDart A B} (H : RingInOriginal m w A B e) {t : Flag n}
    (ht : comp (representative m.map) t = comp (representative m.map) m.start) : ∃ q, e (.inl t) = .inr q := by
  obtain ⟨h1, h2, h3, i, -, h0⟩ := H
  obtain ⟨q, hq⟩ := P952.ring_complete (M := representative m.map) (fun q => e.symm (.inr q)) w.val
    (fun i b => by
      obtain ⟨t, ht⟩ := (h3 (e.symm (.inr (i, b)))).2 (by rw [e.apply_symm_apply]; trivial)
      exact ⟨t, ht⟩)
    (fun i b => by
      have h := h1 (e.symm (.inr (i, b)))
      rw [e.apply_symm_apply] at h
      cases b
      · exact ⟨_, (e.eq_symm_apply.2 h)⟩
      · exact ⟨_, (e.eq_symm_apply.2 h)⟩)
    (fun i => by
      have h := h2 (e.symm (.inr (i, w.val i)))
      rw [e.apply_symm_apply] at h
      refine e.eq_symm_apply.2 (h.trans ?_)
      simp [ringNext])
    (i := i) (b := true) (v := m.start) (t := t) (by rw [← h0, e.symm_apply_apply])
    ((P659.loopKey_iff _ _ _).2 ht.symm)
  exact ⟨q, by rw [← hq, e.apply_symm_apply]⟩

/-- **No flag of the central loop is in a caller.** -/
theorem central_off {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c) {d t}
    (hd : c.disk.dart d = .inl t) :
    comp (representative x.2.1.1.1) t ≠ (markedLoop x).loop := by
  intro ht
  have ht' : comp (representative (markedLoop x).map) t = comp (representative (markedLoop x).map) (markedLoop x).start := ht
  unfold finiteCaller at hc
  obtain ⟨pair, hp, hc⟩ := Option.bind_eq_some_iff.1 hc
  have key : ∀ (E : EmbeddedDisk (representative x.2.1.1.1)), (E = pair.1 ∨ E = pair.2) → Sum.inl t ∉ range E.dart := by
    unfold embeddedCut at hp
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨q, -, hp⟩ := hp
    split_ifs at hp with hex
    obtain ⟨r, hr⟩ := ring_all hex.choose_spec ht'
    cases Option.some.inj hp
    rintro E (rfl | rfl) ⟨b, hb⟩
    · have := (Equiv.symm_apply_eq _).1 hb
      cases this.trans hr
    · have := (Equiv.symm_apply_eq _).1 hb
      cases this.trans hr
  rcases a with _ | ⟨_ | i, l⟩
  · cases Option.some.inj hc; exact key _ (.inl rfl) ⟨d, hd⟩
  · exact key _ (.inr rfl) (descend_sub (c := freshCaller x.2.1 pair.2 true) l hc ⟨d, hd⟩)
  · exact key _ (.inl rfl) (descend_sub (c := freshCaller x.2.1 pair.1 true) (i :: l) hc ⟨d, hd⟩)

end CriticalFK.P1587
#print axioms CriticalFK.P1587.central_off
#print axioms CriticalFK.P1587.Ringed.connected
