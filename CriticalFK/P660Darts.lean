import CriticalFK.P495CollarRegions
import CriticalFK.P495RingClock
import CriticalFK.P489RDisk
import CriticalFK.P489Cap
import CriticalFK.P489Choice

/-! P660: a dart of a filling inside of the cut sphere and the same dart in the capped disk. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P660
open ST1 S03 S48 S09

section one
variable {n : ℕ+} (M : Decorated n)

/-- A flag of the triangle at a Tutte dart. -/
def Attached (s : TutteSide M) (v : ST1.Flag n) : Prop := s = .inl v ∨ ∃ q, s = .inr q ∧ v = triangleFlag M q

/-- The flags `u` and `v` have a common point. -/
def Touch (u v : ST1.Flag n) : Prop := ∃ r r', flagInclusion M.1.val u r = flagInclusion M.1.val v r'

theorem touch_self (u : ST1.Flag n) : Touch M u u := ⟨triangleCorner 0, triangleCorner 0, rfl⟩
theorem touch_symm {u v : ST1.Flag n} (h : Touch M u v) : Touch M v u := let ⟨r, r', h⟩ := h; ⟨r', r, h.symm⟩

theorem touch_seam (u : ST1.Flag n) : Touch M (seam M u) u := by
  refine ⟨triangleCorner 1, triangleCorner 1, ?_⟩
  unfold seam
  split_ifs
  · exact P84.inclusion_side M u 0 _ (by simp [barycentric, triangleCorner])
  · exact P84.inclusion_side M u 2 _ (by simp [barycentric, triangleCorner])

theorem touch_of_triangle {u v : ST1.Flag n} (h : triangleOf M u = triangleOf M v) : Touch M u v := by
  have h1 : ∀ a b, Relation.EqvGen (fun t u : ST1.Flag n => seam M t = u) a b → b = a ∨ b = seam M a := by
    intro a b h
    induction h with
    | rel a b h => exact Or.inr h.symm
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (P70.seam_involutive M a).symm
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (P70.seam_involutive M a)
  rcases h1 u v (Quotient.exact h) with rfl | rfl
  · exact touch_self M _
  · exact touch_symm M (touch_seam M u)

theorem trace_touch {s : TutteSide M} {v : ST1.Flag n} (hv : Attached M s v) {p : FlagSphere M.1.val}
    (hp : p ∈ I01.tutteSideTrace M s) : ∃ u q, p = flagInclusion M.1.val u q ∧ Touch M u v := by
  rcases hv with rfl | ⟨q, rfl, rfl⟩
  · obtain ⟨r, -, rfl⟩ := hp
    exact ⟨v, r, rfl, touch_self M v⟩
  · rcases hp with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · exact ⟨_, r, rfl, touch_self M _⟩
    · exact ⟨_, r, rfl, touch_seam M _⟩

theorem cell_touch {D : I01.EmbeddedDisk M} (h0 : 0 < D.filling.1) {p : FlagSphere M.1.val} (hp : p ∈ D.cell) :
    ∃ a, ∀ v, Attached M (D.dart a) v → ∃ u q, p = flagInclusion M.1.val u q ∧ Touch M u v := by
  rcases hp with (hp | hp) | hp
  · simp only [mem_iUnion] at hp
    obtain ⟨u, hu, q, rfl⟩ := hp
    obtain ⟨a, -, t, ht, he⟩ := hu
    refine ⟨a, fun v hv => ⟨u, q, rfl, ?_⟩⟩
    rcases hv with hv | ⟨q', hv, -⟩
    · rw [ht] at hv
      obtain rfl := Sum.inl.inj hv
      exact touch_of_triangle M he.symm
    · rw [ht] at hv; cases hv
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    exact ⟨a, fun v hv => trace_touch M hv ha⟩
  · exact absurd hp.1 h0.ne'

theorem exists_attached (s : TutteSide M) : ∃ v, Attached M s v := by
  rcases s with v | q
  · exact ⟨v, Or.inl rfl⟩
  · exact ⟨_, Or.inr ⟨q, rfl, rfl⟩⟩
end one

theorem base_blue {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {i : Fin (k + l)} {d : DiskDart D}
    (h : ringBase w D E i = some (.inl (.inl d))) : boundaryDart D (wordRank w i true) = some d := by
  unfold ringBase at h
  split_ifs at h with hw
  · obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact h1.trans (congrArg some (Sum.inl.inj (Sum.inl.inj h2)))
  · obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases Sum.inl.inj h2

theorem base_red {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {i : Fin (k + l)} {d : DiskDart E}
    (h : ringBase w D E i = some (.inl (.inr d))) : boundaryDart E ((l - wordRank w i false) % l) = some d := by
  unfold ringBase at h
  split_ifs at h with hw
  · obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases Sum.inl.inj h2
  · obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact h1.trans (congrArg some (Sum.inr.inj (Sum.inl.inj h2)))

theorem next_blue {k l : ℕ} (w : RingWord k l) (D : Disk k) (E : Disk l) (d : DiskDart D) :
    ringNext w D E (.inl (.inl d)) = .inl (.inl (diskNext D d)) ∨
      ∃ i, ringNext w D E (.inl (.inl d)) = .inr (i, w.val i) ∧ boundaryDart D (wordRank w i true) = some d := by
  by_cases H : ∃ i, ringBase w D E i = some (.inl (.inl d))
  · exact Or.inr ⟨H.choose, dite_eq_left H, base_blue H.choose_spec⟩
  · exact Or.inl (dite_eq_right H)

theorem next_red {k l : ℕ} (w : RingWord k l) (D : Disk k) (E : Disk l) (d : DiskDart E) :
    ringNext w D E (.inl (.inr d)) = .inl (.inr (diskNext E d)) ∨
      ∃ i, ringNext w D E (.inl (.inr d)) = .inr (i, w.val i) ∧ boundaryDart E ((l - wordRank w i false) % l) = some d := by
  by_cases H : ∃ i, ringBase w D E i = some (.inl (.inr d))
  · exact Or.inr ⟨H.choose, dite_eq_left H, base_red H.choose_spec⟩
  · exact Or.inl (dite_eq_right H)

theorem side_next (c : P191.CutCode) (side : Bool) (d : DiskDart (codeDisk c side).2) :
    ringNext c.2.1 c.2.2.1 c.2.2.2 (sideDart c side d) = sideDart c side (diskNext _ d) ∨
    ∃ i b, ringNext c.2.1 c.2.2.1 c.2.2.2 (sideDart c side d) = .inr (i, b) ∧
      boundaryDart (codeDisk c side).2 (ringSlot c side i) = some d := by
  cases side
  · rcases next_blue c.2.1 c.2.2.1 c.2.2.2 d with h | ⟨i, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, _, h1, h2⟩
  · rcases next_red c.2.1 c.2.2.1 c.2.2.2 d with h | ⟨i, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, _, h1, h2⟩

theorem cap_next (D : S08.Filling) (d : DiskDart D.2) :
    ringNext (I01.capWord D.1) D.2 pointDisk (.inl (.inl d)) = .inl (.inl (diskNext _ d)) ∨
    ∃ i, ringNext (I01.capWord D.1) D.2 pointDisk (.inl (.inl d)) = .inr (i, true) ∧ boundaryDart D.2 i.val = some d := by
  rcases next_blue (I01.capWord D.1) D.2 pointDisk d with h | ⟨i, h1, h2⟩
  · exact Or.inl h
  · rw [P489.cap_rank] at h2
    exact Or.inr ⟨i, h1, h2⟩

theorem cap_next_of {D : S08.Filling} {d : DiskDart D.2} {j : ℕ} (hj : j < D.1) (h : boundaryDart D.2 j = some d) :
    ∃ i : Fin (D.1 + 0), ringNext (I01.capWord D.1) D.2 pointDisk (.inl (.inl d)) = .inr (i, true) ∧ i.val = j := by
  have H : ∃ i, ringBase (I01.capWord D.1) D.2 pointDisk i = some (.inl (.inl d)) := by
    refine ⟨⟨j, hj⟩, (ite_eq_left (show (I01.capWord D.1).val _ = true from rfl)).trans ?_⟩
    rw [P489.cap_rank, h]
    rfl
  have h1 : ringNext (I01.capWord D.1) D.2 pointDisk (.inl (.inl d)) = .inr (H.choose, true) := dite_eq_left H
  have h2 := base_blue H.choose_spec
  rw [P489.cap_rank] at h2
  exact ⟨_, h1, P489.R.bd_inj D.2 H.choose.isLt hj (h2.trans h.symm)⟩

/-- In a ring with word `w` the slot of a side is below its perimeter, as soon as a slot of this side is there. -/
theorem slot_reduce (c : P191.CutCode) (side : Bool) (i : Fin (c.1.1 + c.1.2)) {d : DiskDart (codeDisk c side).2}
    (h : boundaryDart (codeDisk c side).2 (ringSlot c side i) = some d) :
    boundaryDart (codeDisk c side).2 (ringSlot c side i % (codeDisk c side).1) = some d := by
  rw [P160.boundary_mod, h]

/-- Data which connect a dart of the filling in the cut sphere with the same dart in the cap. -/
theorem dart_pair {x : FiniteMarked} {t : ST1.Flag x.1.1} {c : P191.CutCode} {e} (hcut : CutDarts x t c e) {side : Bool}
    {F : Frame (codeDisk c side)} {G : Source x.1 ≃ₜ ST3.Sphere} {η : SourceLoop x.1 → ST3.ParametrizedLoop}
    (hc : Collar x c e side F G η) {s s'} {d : DiskDart (codeDisk c side).2} (hs : e s = sideDart c side d)
    (hs' : F.cap.darts s' = .inl (.inl d)) :
    ∃ v, Attached (representative x.1.2.1) s v ∧ ∃ p' ∈ I01.tutteSideTrace (representative F.cap.sample.1) s',
      ((∃ q, G (flagInclusion _ v q) = F.place p' ∧ G (flagInclusion _ v q) ∈ closedDisc) ∨
        ∃ i b, e (.inl v) = .inr (i, b) ∧ F.place p' ∈ closedDisc ∧
          ∃ b' t' q, ringFlag F.cap (ringSlot c side i % (codeDisk c side).1) b' = some t' ∧ p' = spot F.cap t' q) := by
  obtain ⟨hJ0, -, hJn, hJx, -⟩ := F.exact
  have hp : 0 < (codeDisk c side).1 := P489.R.pos_of_dart d
  have direct : ∀ u d', e (.inl u) = sideDart c side d' → ∀ i : Fin 3, ∀ (r : Triangle), ∃ t₀, F.cap.darts (.inl t₀) = .inl (.inl d') ∧
      ∃ q, G (flagInclusion _ u q) = F.place (spot F.cap t₀ r) ∧ G (flagInclusion _ u q) ∈ closedDisc := by
    intro u d' hu _ r
    obtain ⟨t₀, h1, h2, -⟩ := hc.2.2.2.2.1 u d' hu
    obtain ⟨q, hq⟩ : F.place (spot F.cap t₀ r) ∈ range fun p => G (flagInclusion _ u p) := h2 ▸ ⟨r, rfl⟩
    refine ⟨t₀, h1, q, hq, ?_⟩
    have := P495.collar_flag_inside hcut hc ⟨d', hu⟩ q
    exact image_mono Metric.ball_subset_closedBall this
  rcases s with u | q
  · obtain ⟨t₀, h1, q, h2, h3⟩ := direct u d hs 0 (triangleCorner 0)
    have : s' = .inl t₀ := F.cap.darts.injective (hs'.trans h1.symm)
    subst this
    exact ⟨u, Or.inl rfl, _, ⟨triangleCorner 0, by simp [barycentric, triangleCorner], rfl⟩, Or.inl ⟨q, h2, h3⟩⟩
  · refine ⟨_, Or.inr ⟨q, rfl, rfl⟩, ?_⟩
    have hn := hcut.2.2.2.2.2.1 (.inr q)
    change e (.inl (triangleFlag _ q)) = _ at hn
    rw [hs] at hn
    -- the partner is a triangle, too
    obtain ⟨q', rfl⟩ : ∃ q', s' = .inr q' := by
      rcases s' with t' | q'
      · exfalso
        have h1 := (hJx (.inl t')).1 ⟨t', rfl⟩
        rw [hs'] at h1
        have h2 : ringCrossed c.2.2.1 c.2.2.2 (sideDart c side d) := by cases side <;> exact h1
        rw [← hs] at h2
        obtain ⟨u, hu⟩ := (hcut.2.2.2.2.2.2.1 (.inr q)).2 h2
        cases hu
      · exact ⟨q', rfl⟩
    have hn' := hJn (.inr q')
    change F.cap.darts (.inl (triangleFlag _ q')) = _ at hn'
    rw [hs'] at hn'
    rcases side_next c side d with h | ⟨i, b, h, hb⟩
    · rw [h] at hn
      obtain ⟨t₀, h1, r, h2, h3⟩ := direct _ _ hn 0 (triangleCorner 1)
      have h4 : t₀ = triangleFlag _ q' := by
        rcases cap_next (codeDisk c side) d with h5 | ⟨i, h5, h6⟩
        · exact Sum.inl.inj (F.cap.darts.injective (h1.trans (h5.symm.trans hn'.symm)))
        · exfalso
          have h7 := (hJx (.inl t₀)).1 ⟨t₀, rfl⟩
          rw [h1] at h7
          exact (P489.R.Slot.next ⟨_, h6⟩).uncrossed h7
      subst h4
      refine ⟨_, Or.inl ⟨triangleCorner 1, ?_, rfl⟩, Or.inl ⟨r, h2, h3⟩⟩
      change barycentric _ _ = 0
      split_ifs <;> simp [barycentric, triangleCorner]
    · rw [h] at hn
      have hlt := Nat.mod_lt (ringSlot c side i) hp
      obtain ⟨i₀, h1, h2⟩ := cap_next_of hlt (slot_reduce c side i hb)
      rw [h1] at hn'
      -- the second flag of the ring triangle of the cap
      have hn2 := hJn (.inl (triangleFlag _ q'))
      rw [hn'] at hn2
      have h3 : ringNext (I01.capWord (codeDisk c side).1) (codeDisk c side).2 pointDisk (.inr (i₀, true)) = .inr (i₀, false) :=
        P489.next_true i₀
      rw [h3] at hn2
      have h4 : F.cap.darts (.inl (seam (representative F.cap.sample.1) (triangleFlag (representative F.cap.sample.1) q'))) = .inr (i₀, false) := by
        rcases P84.next_cases (representative F.cap.sample.1) (triangleFlag _ q') with ⟨h5, -⟩ | ⟨h5, -⟩
        · rw [h5] at hn2; exact hn2
        · rw [h5] at hn2
          obtain ⟨u, hu⟩ := (hJx _).2 (show ringCrossed _ _ (F.cap.darts _) by rw [hn2]; trivial)
          cases hu
      have h5 := P489.origin_side F.exact d
      have h6 := P490.origin_eq (J := F.cap) hs'
      rw [h6] at h5
      have hbit := P481.triangleFlag_bit (representative F.cap.sample.1) q'
      refine ⟨_, Or.inr ⟨triangleCorner (if (triangleFlag (representative F.cap.sample.1) q').2 then 2 else 0), ?_, rfl⟩,
        Or.inr ⟨i, b, hn, (P481.frame_side F _).1 h5, false, _, _, ?_, rfl⟩⟩
      · change barycentric _ _ = 0
        rw [hbit]
        by_cases h7 : (triangleFlag (representative F.cap.sample.1) q').1.1 ∈ (representative F.cap.sample.1).2 <;>
          simp [h7, barycentric, triangleCorner]
      · unfold ringFlag
        rw [dite_eq_left (show ringSlot c side i % (codeDisk c side).1 < (codeDisk c side).1 + 0 from hlt)]
        have h8 : (⟨ringSlot c side i % (codeDisk c side).1, hlt⟩ : Fin ((codeDisk c side).1 + 0)) = i₀ := Fin.ext h2.symm
        rw [h8, ← h4, Equiv.symm_apply_apply]

end CriticalFK.P660
#print axioms CriticalFK.P660.dart_pair
