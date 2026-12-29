import CriticalFK.P84Direct
import CriticalFK.P84Loop
import CriticalFK.P70Colored
import CriticalFK.S03StatementsCombinatorics

/-! The first clause of the ring statement: every marked loop has exactly one cut. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

/-- Global facts of the Tutte permutations: connected, planar, triangular. -/
structure SideFacts {n : ℕ+} (M : Decorated n) : Prop where
  conn : Conn (tutteFlip M) (tutteNext M)
  euler : 2 * (cyc (P70.tutteNextPerm M) + cyc (rot (P70.tutteFlipPerm M) (P70.tutteNextPerm M))) =
    Nat.card (TutteSide M) + 4
  tri : ∀ y, Tri (tutteNext M) (fun y => ∃ u, y = .inl u) y

abbrev linkSide {n : ℕ+} (M : Decorated n) : TutteSide M → Prop := fun y => ∃ u, y = .inl u

theorem relation_iso {n : ℕ+} {M : Decorated n} {T : ColoredSphere} (h : TutteRelation M T) :
    ∃ e : Dart T.1 ≃ TutteSide M, Iso (edgeFlip T.1) (faceRotation (representative T.2.val).1.val)
      (dcr (representative T.2.val)) (tutteFlip M) (tutteNext M) (linkSide M) e ∧
      e (root T.1) = .inl (root n, false) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h
  exact ⟨e, ⟨h1, h2, h3⟩, h4⟩

theorem sideFacts_of {n : ℕ+} {M : Decorated n} {T : ColoredSphere} (h : TutteRelation M T) :
    SideFacts M := by
  obtain ⟨e, he, -⟩ := relation_iso h
  obtain ⟨c, hc⟩ := sphere_abs T
  refine ⟨orbS_congr e he.flip he.face hc.conn, ?_, fun y => ?_⟩
  · rw [← cyc_conj (faceRotation (representative T.2.val).1.val) (P70.tutteNextPerm M) e he.face,
      ← cyc_conj (rot (edgeFlip T.1) (faceRotation (representative T.2.val).1.val))
        (rot (P70.tutteFlipPerm M) (P70.tutteNextPerm M)) e
        (rot_conj (a' := P70.tutteFlipPerm M) (p' := P70.tutteNextPerm M) e he.flip he.face),
      ← Nat.card_congr e]
    exact hc.euler
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact (Tri.map e e.injective he.face he.cross).mp (hc.tri x)

theorem side_facts (ht : U3_tutte) {n : ℕ+} (M : ST1.F n) : SideFacts (representative M) :=
  sideFacts_of ((ht.1 n).choose_spec M).1

theorem side_col {n : ℕ+} (M : Decorated n) :
    Col (tutteFlip M) (tutteNext M) (linkSide M) (P70.sideColor M) := by
  constructor
  · intro y
    have h := P70.sideColor_rotate M (tutteNext M y)
    rw [P70.tutteRotate_apply, P70.tutteNext_cube] at h
    exact h
  · exact fun y => (P70.sideColor_flip M y).symm

theorem loopCut_at {n : ℕ+} (M : Decorated n) {t : Flag n} (ht : t.2 = false) (N : ℕ)
    (hN : N = Function.minimalPeriod (step M) t) :
    ∃ C : RingCut (Outside M t) (Fin N) (TutteSide M),
      C.al = P70.tutteFlipPerm M ∧ C.ph = P70.tutteNextPerm M ∧ C.s = cycP N ∧
      (∀ i b, C.F (.inr (i, b)) = .inl (link M t i.val b)) ∧
      (Finset.univ.filter (fun i => C.w i = true)).card = bluePerimeter M (comp M t) ∧
      ∀ i, ∃ q, C.F (.inl (C.base i)) = .inr q := by
  subst hN
  refine ⟨loopCut M ht, rfl, rfl, rfl, fun _ _ => rfl, ?_, fun i => ⟨_, rfl⟩⟩
  rw [← blue_count M ht]
  congr 1; ext i
  simp [loopCut]

/-- Triangles outside from triangles of the glued map. -/
theorem RingData.tri_unglue {R I : Type} [Finite I] (G : RingData R I) (cr : G.Y → Prop)
    {x : R} (hx : ∀ i, G.base i ≠ x) (h : Tri G.gNext cr (.inl x)) :
    Tri G.p (fun x => cr (.inl x)) x := by
  have h2 := G.p_out x hx
  have h3 := G.p_out _ h2
  unfold Tri at h
  rw [G.gNext_out x hx, G.gNext_out _ h2, G.gNext_out _ h3] at h
  exact ⟨Sum.inl.inj h.1, fun he => h.2.1 (congrArg _ he), h.2.2⟩

theorem cut_exists {n : ℕ+} (M : Decorated n) (hM : SideFacts M) {t : Flag n} (ht : t.2 = false)
    {k l : ℕ} (hk : k = bluePerimeter M (comp M t)) (hl : l = redPerimeter M (comp M t)) :
    ∃ (w : RingWord k l) (D : Disk k) (E : Disk l),
      Cut (tutteFlip M) (tutteNext M) (linkSide M) (.inl t) w D E := by
  have hkl : 0 < k + l := by rw [hk, hl]; exact P70.interface_perimeter_positive M _
  obtain ⟨C, hal, hph, hs, hF, hcard, hbase⟩ := loopCut_at M ht (k+l) (by
    rw [hk, hl]; exact (period_eq M ht).symm)
  let G := C.ring
  let W : RingWord k l := ⟨C.w, hcard.trans hk.symm⟩
  let cr : Outside M t → Prop := fun x => linkSide M (C.F (.inl x))
  let c : Outside M t → Bool := fun x => P70.sideColor M (C.F (.inl x))
  have FI : Iso G.gFlip G.gNext (fun y => linkSide M (C.F y)) (tutteFlip M) (tutteNext M)
      (linkSide M) C.F := by
    refine ⟨fun y => ?_, fun y => ?_, fun _ => Iff.rfl⟩
    · rw [C.F_flip, hal]; rfl
    · rw [C.F_next, hph]; rfl
  have hcolor : ∀ i b, P70.sideColor M (C.F (.inr (i, b))) = b := by
    intro i b
    rw [hF]
    change (!(link M t i.val b).2) = b
    rw [link_bit M ht, Bool.not_not]
  have hcol := side_col M
  have hcF : ∀ y, P70.sideColor M (C.F (G.gFlip y)) = P70.sideColor M (C.F (G.gNext y)) := by
    intro y; rw [FI.flip, FI.face]; exact hcol.1 _
  have hbc : ∀ i, c (C.base i) = C.w i := by
    intro i
    have h1 := hcF (.inr (i, !C.w i))
    rw [show G.gNext (.inr (i, !C.w i)) = .inl (C.base i) from G.gNext_diff i] at h1
    change _ = c (C.base i) at h1
    rw [← h1]
    cases C.w i
    · exact hcolor _ _
    · exact hcolor _ _
  have H : Outer G W cr c := by
    refine ⟨hs, rfl, ?_, ?_, ?_, ?_, ?_, hbc, ?_, ?_, ?_⟩
    · intro x
      have h1 := FI.flip (G.gFlip (.inl x))
      have h2 : C.F (G.gFlip (.inl x)) = tutteFlip M (C.F (.inl x)) := FI.flip (.inl x)
      have h3 := h1.trans ((congrArg (tutteFlip M) h2).trans (P70.tutteFlip_involutive M _))
      exact Sum.inl.inj (C.F.injective h3)
    · intro x hx
      have h1 := FI.flip (.inl x)
      change C.F (.inl (G.a x)) = _ at h1
      rw [hx] at h1
      exact P70.tutteFlip_ne M _ h1.symm
    · exact orbS_congr C.F.symm FI.symm.flip FI.symm.face hM.conn
    · rw [cyc_conj G.nextP (P70.tutteNextPerm M) C.F FI.face,
        cyc_conj (rot G.flipP G.nextP) (rot (P70.tutteFlipPerm M) (P70.tutteNextPerm M)) C.F
          (rot_conj (a := G.flipP) (p := G.nextP) (a' := P70.tutteFlipPerm M)
            (p' := P70.tutteNextPerm M) C.F FI.flip FI.face), Nat.card_congr C.F]
      exact hM.euler
    · rintro i ⟨u, hu⟩
      obtain ⟨q, hq⟩ := hbase i
      have hu' : C.F (.inl (C.base i)) = .inl u := hu
      rw [hq] at hu'; cases hu'
    · intro x
      change P70.sideColor M (C.F (G.gFlip (.inl x))) = _
      rw [hcF]
      by_cases hx : ∃ i, G.base i = x
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, h1, h2⟩ := G.p_base i
        rw [G.gNext_base, hcolor, h2]
        exact h1.symm.trans (hbc j).symm
      · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]
    · intro x
      have h1 := hcol.2 (C.F (.inl x))
      rw [← FI.flip] at h1
      exact h1
    · intro x hx
      refine G.tri_unglue (fun y => linkSide M (C.F y)) hx ?_
      exact (Tri.map C.F C.F.injective FI.face FI.cross).mpr (hM.tri _)
  obtain ⟨D, E, f, hf⟩ := cut_disks hkl H
  obtain ⟨G', ha', hp', hw', hs', hb', hf', hn'⟩ := glue_exists hkl W D E
  have hbb : ∀ i, f (G'.base i) = G.base i := by
    intro i
    obtain ⟨x, h1, h2⟩ := hf.base i
    rw [hb'] at h1
    rw [Sum.inl.inj (Option.some.inj h1), h2]
  have hm := ring_map G G' f (fun x => by rw [ha']; exact hf.flip x)
    (fun x => by rw [hp']; exact hf.next x) hbb hw' (hs'.trans hs.symm) (ringCrossed D E)
    (fun y => linkSide M (C.F y)) (fun x => by
      refine Iff.trans ?_ (hf.cross x)
      rcases x with x | x <;> exact Iff.rfl)
    (fun y => iff_of_true (by rcases y with ⟨i, b⟩; trivial) ⟨_, hF y.1 y.2⟩)
  have hg := (hm.trans FI).symm
  refine ⟨W, D, E, ((Equiv.sumCongr f (Equiv.refl _)).trans C.F).symm, ⟨fun y => ?_, fun y => ?_, hg.cross⟩,
    ⟨0, hkl⟩, rfl, ?_⟩
  · rw [← hf']; exact hg.flip y
  · rw [← hn']; exact hg.face y
  · rw [Equiv.symm_apply_eq]
    exact (hF ⟨0, hkl⟩ true).symm

theorem ringCut_iff (ht : U3_tutte) {n : ℕ+} (m : MarkedLoop n) {k l : ℕ} (w : RingWord k l)
    (D : Disk k) (E : Disk l) : IsRingCut m w D E ↔
      k = bluePerimeter (representative m.map) m.loop ∧
      l = redPerimeter (representative m.map) m.loop ∧
      Cut (tutteFlip (representative m.map)) (tutteNext (representative m.map))
        (linkSide (representative m.map)) (.inl m.start) w D E := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨T, e, h1, h2, h3, h4, hkl, e', g1, g2, g3, i, hi, h0⟩
    exact ⟨e.symm.trans e', (Iso.symm (f := e) ⟨h1, h2, h3⟩).trans ⟨g1, g2, g3⟩, i, hi, h0⟩
  · rintro ⟨g, hg, i, hi, h0⟩
    obtain ⟨e, he, hr⟩ := relation_iso ((ht.1 n).choose_spec m.map).1
    have h := he.trans hg
    refine ⟨_, e, he.flip, he.face, he.cross, hr, by have := i.isLt; omega, e.trans g, h.flip,
      h.face, h.cross, i, hi, ?_⟩
    change g (e (e.symm _)) = _
    rw [Equiv.apply_symm_apply, h0]

theorem ring_cut_unique (ht : U3_tutte) (n : ℕ+) (m : MarkedLoop n) (hm : m.start.2 = false) :
    let k := bluePerimeter (representative m.map) m.loop
    let l := redPerimeter (representative m.map) m.loop
    ∃! q : RingWord k l × (Disk k × Disk l), IsRingCut m q.1 q.2.1 q.2.2 := by
  intro k l
  obtain ⟨w, D, E, h⟩ := cut_exists (representative m.map) (side_facts ht m.map) hm
    (k := k) (l := l) (congrArg (bluePerimeter _) m.onLoop.symm)
    (congrArg (redPerimeter _) m.onLoop.symm)
  refine ⟨(w, D, E), (ringCut_iff ht m w D E).mpr ⟨rfl, rfl, h⟩, ?_⟩
  rintro ⟨w', D', E'⟩ h'
  obtain ⟨h1, h2, h3⟩ := cut_unique h ((ringCut_iff ht m w' D' E').mp h').2.2
  rw [h1, h2, h3]

#print axioms ring_cut_unique
end CriticalFK.P84
