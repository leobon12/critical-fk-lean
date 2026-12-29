import CriticalFK.P1688Obst
import CriticalFK.P1648Outer
import CriticalFK.P1648Reach

/-! P1688: every list which a piece above `b` reads meets the rim of `b` in finitely many arcs (`arcs`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1688
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n b : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- A piece works at `b` or below. -/
def Fed (h : ℕ) (b : S12.Address) : Prop :=
  ∃ (j0 : ℕ) (r0 : MosaicRequest), (mosaicRequests h)[j0]? = some r0 ∧ ¬ IsCentral r0 ∧ (∀ a, r0 ≠ .fresh a) ∧ Under b r0.address

theorem Fed.up (F : Fed h b) (hu : Under n b) : Fed h n := by
  obtain ⟨j, r, h1, h2, h3, h4⟩ := F
  exact ⟨j, r, h1, h2, h3, .trans hu h4⟩

theorem Fed.occurs (F : Fed h b) : Occurs (mosaicRequests h) b := by
  obtain ⟨j, r, h1, h2, h3, h4⟩ := F
  exact (occurs_of h1 h2).up h4

theorem Fed.down (E : Env p ω h m) (F : Fed h b) (hu : Under n b) (A : RimOK p ω h m S n) : RimOK p ω h m S b := by
  obtain ⟨j, r, h1, h2, h3, h4⟩ := F
  exact A.down E hu h1 h2 h3 h4

/-- Labels on darts which are not in the disk of `b`. -/
theorem far_rim (E : Env p ω h m) (F : Fed h b) (H : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), ∃ d, sideNumber d = v ∧ d ∉ P873.nameDarts (p.finite j ω) b) :
    RimOK p ω h m S b := by
  refine .none ?_
  filter_upwards [H, trace_pos E (named_of_occurs F.occurs)] with j h1 ⟨c, h2, h3⟩
  refine ⟨c, h2, h3, fun d hd hm => ?_⟩
  obtain ⟨d', h4, h5⟩ := h1 _ hm
  obtain rfl := P656.sideNumber_injective h4
  exact h5 (by rw [nameDarts_eq h2]; exact hd)

/-- Labels at a time `t` of `n`, seen at the rim of a child. -/
theorem kid_or_none (E : Env p ω h m) {t : MosaicTime} (A : Anch p ω h m S n t) {w0 : Lab} (hw : IsLab (mosaicRequests h) n w0)
    (hv : ∀ᶠ j in atTop, vl p ω h m n w0 j = stp p ω h m n t j)
    (mem : ∀ᶠ j in atTop, ∃ w, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some w ∧ ∀ v ∈ Lb (S j), v ∈ w.disk.boundary)
    {s : ℕ} (F : Fed h b) (hu : Under (P873.child n s) b) : RimOK p ω h m S b := by
  have T := typ_of E.set
  have hoc := (F.up hu).occurs
  refine F.down E hu ?_
  obtain ⟨j0, r0, h1, h2, h3, h4⟩ := F.up hu
  rcases order T (named_parent hoc) (u := w0) (w := .birth s) hw hoc with k | k | k
  · exact A.kid E h1 h2 h3 h4 (.inl (by filter_upwards [k, hv] with j a b; change _ < birthStep _ _ _ at a; omega))
  · exact A.kid E h1 h2 h3 h4 (.inr (by filter_upwards [k, hv] with j a b; change _ = birthStep _ _ _ at a; omega))
  · refine far_rim E (F.up hu) ?_
    filter_upwards [mem, k, trace_pos E (named_of_occurs hoc), hv] with j ⟨w, h5, h6⟩ h7 ⟨c', h8, _⟩ h9 v hv
    obtain ⟨d, hd, hdv⟩ := slot_of (h6 v hv)
    obtain ⟨e, c1, hc1, -, -, k1, k2, -⟩ := birth_data h8
    refine ⟨d, hdv, fun hn => ?_⟩
    rw [k1] at hn
    change birthStep _ _ _ < _ at h7
    exact Set.disjoint_left.mp (at_st hc1 (by omega)) (k2 hn) ⟨w, h5, hd⟩

/-- Labels on darts which a designated jump takes off. -/
theorem born_or_none (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true)
    (off : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), ∃ d ∈ At (p.finite j ω) r.address (stp p ω h m r.address (.beforeJump i) j), sideNumber d = v)
    (R : ∀ n', Named (mosaicRequests h) n' → (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e) → RimOK p ω h m S n')
    {s : ℕ} (F : Fed h b) (hu : Under (P873.child r.address s) b) : RimOK p ω h m S b := by
  have T := typ_of E.set
  have hoc := (F.up hu).occurs
  have w0 : IsLab (mosaicRequests h) r.address (.first i) := ⟨r, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E hi hj
  refine F.down E hu ?_
  have far : (∀ᶠ j in atTop, stp p ω h m r.address (.beforeJump i) j ≠ birthStep (p.finite j ω) r.address s) → RimOK p ω h m S (P873.child r.address s) := by
    intro k
    refine far_rim E (F.up hu) ?_
    filter_upwards [off, k, trace_pos E (named_of_occurs hoc)] with j h3 h6 ⟨c', h7, h8⟩ v hv
    obtain ⟨d, h9, h10⟩ := h3 v hv
    obtain ⟨e, c1, hc1, -, -, k1, k2, -⟩ := birth_data h7
    refine ⟨d, h10, fun hn => ?_⟩
    rw [k1] at hn
    exact Set.disjoint_left.mp (at_disj hc1 h6) h9 (k2 hn)
  rcases order T (named_parent hoc) (u := .first i) (w := .birth s) w0 hoc with k | k | k
  · exact far (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega)
  · refine R _ (named_of_occurs hoc) ?_
    filter_upwards [k, V, trace_pos E (named_of_occurs hoc)] with j a b ⟨d, hd, _⟩
    change _ = birthStep _ _ _ at a
    have h1 : stp p ω h m r.address (.beforeJump i) j = birthStep (p.finite j ω) r.address s := by omega
    obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h2 h3
    exact ⟨z, e, ⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩
  · exact far (by filter_upwards [k, V] with j a b; change birthStep _ _ _ < _ at a; omega)

/-- The labels of one side at a cut. -/
def sideAt (x : PalmSample) (n : S12.Address) (l : ℕ) (s0 : F14.Side) : List (ℕ × ℕ) :=
  ((mosaicState x n l).map fun z => (z.frame.sideList s0).zipIdx).getD []

theorem sideAt_eq {x : PalmSample} {l : ℕ} {s0 : F14.Side} {z} (hz : mosaicState x n l = some z) : sideAt x n l s0 = (z.frame.sideList s0).zipIdx := by
  unfold sideAt; rw [hz]; rfl

theorem has_zip {l : List ℕ} {v : ℕ} {d : ℤ} : Has l.zipIdx v d ↔ ∃ e : ℕ, (e : ℤ) = d ∧ l[e]? = some v := by
  unfold Has
  simp only [List.mem_zipIdx_iff_getElem?]

theorem lb_zip (l : List ℕ) : Lb l.zipIdx = l := List.zipIdx_map_fst ..

/-- **A side at a cut**, anchored there. -/
theorem side_anch (E : Env p ω h m) {t : MosaicTime} (ht : IsCut h n t) (hl : Live p ω h m n t) (s0 : F14.Side) :
    Anch p ω h m (fun j => sideAt (p.finite j ω) n (stp p ω h m n t j) s0) n t ∧
    ∀ᶠ j in atTop, ∃ w, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some w ∧
      ∀ v ∈ Lb (sideAt (p.finite j ω) n (stp p ω h m n t j) s0), v ∈ w.disk.boundary := by
  have C := cls E.set n
  have G : ∀ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ z.Valid :=
    hl.mono fun j ⟨c, z, h1, h2, h3⟩ => ⟨z, h3, valid_state h1 h2 h3⟩
  have mem : ∀ {j : ℕ} {z : PeelState (ST1.representative (p.finite j ω).2.1.1.1)}, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → z.Valid →
      ∀ v ∈ Lb (sideAt (p.finite j ω) n (stp p ω h m n t j) s0), v ∈ z.disk.boundary := by
    intro j z hz hv v hm
    rw [sideAt_eq hz, lb_zip] at hm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    exact (mem_boundary hv).2 (.inr (.inr ⟨s0, k, hk⟩))
  refine ⟨⟨ht, hl, ?_, fun s => ⟨1, .inl rfl, ?_⟩, fun σ y hσ hy => .none ?_, fun σ y hσ hy => .none ?_⟩, G.mono fun j ⟨z, hz, hv⟩ => ⟨z, hz, mem hz hv⟩⟩
  · filter_upwards [G] with j ⟨z, hz, hv⟩
    exact ⟨z, hz, oldBoundary_of_subset hv.1 (mem hz hv)⟩
  · by_cases hs : s = s0
    · subst hs
      refine .one (C.const 0) (seen_len ht s) (C.const 0) ?_
      filter_upwards [G] with j ⟨z, hz, hv⟩ k d
      rw [AtS.iff hz, sideAt_eq hz, sideLen_eq hz]
      constructor
      · rintro ⟨q, v, e, rfl, rfl, h3, h4⟩
        have h5 := List.mem_zipIdx_iff_getElem?.1 h4
        obtain ⟨-, h6⟩ := side_unique hv.2.1 h3 h5
        have h7 := (List.getElem?_eq_some_iff.1 h3).1
        refine ⟨by omega, by exact_mod_cast h7, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h1
        have h4 : q < (z.frame.sideList s).length := by exact_mod_cast h2
        exact ⟨q, _, q, rfl, by omega, List.getElem?_eq_getElem h4, List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h4)⟩
    · refine .none ?_
      filter_upwards [G] with j ⟨z, hz, hv⟩ k d
      rw [AtS.iff hz, sideAt_eq hz]
      rintro ⟨q, v, e, -, -, h3, h4⟩
      exact hs (side_unique hv.2.1 h3 (List.mem_zipIdx_iff_getElem?.1 h4)).1
  · filter_upwards [G] with j ⟨z, hz, hv⟩ d b
    rw [AtS.iff hz, sideAt_eq hz, has_zip]
    rintro ⟨⟨e, -, h3⟩, -⟩
    exact active_side hv.2.1 h3 rfl
  · filter_upwards [G] with j ⟨z, hz, hv⟩ d b
    rw [AtS.iff hz, sideAt_eq hz, has_zip]
    rintro ⟨⟨e, -, h3⟩, -⟩
    exact target_side hv.2.1 h3 rfl

/-- The labels are on darts of the disk of `n`. -/
def In (p : PrimaryData Ω) (ω : Ω) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop :=
  ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), ∃ d ∈ P873.nameDarts (p.finite j ω) n, sideNumber d = v

theorem in_state (H : ∀ᶠ j in atTop, ∃ c l w, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n l = some w ∧
    ∀ v ∈ Lb (S j), v ∈ w.disk.boundary) : In p ω S n :=
  H.mono fun _ ⟨_, _, _, h1, h2, h3⟩ v hv => mem_name h1 h2 (h3 v hv)

/-- **All lists of a caller above `b`.** -/
theorem above_rim (E : Env p ω h m) (F : Fed h b) (hlt : n.length < b.length) (hab : n = b.take n.length) (hin : In p ω S n)
    (H : ∀ s, Under (P873.child n s) b → RimOK p ω h m S b) : RimOK p ω h m S b := by
  by_cases hu : Under n b
  · rcases under_strict hu with h1 | ⟨s, hs⟩
    · rw [h1] at hlt; exact (lt_irrefl _ hlt).elim
    · exact H s hs
  have h0 : n = [] := by
    by_contra h0
    have := P1514.under_append h0 (b.drop n.length)
    rw [hab, List.length_take, min_eq_left hlt.le, List.take_append_drop] at this
    exact hu (by rw [hab]; exact this)
  subst h0
  have hr := (under_root b).resolve_left hu
  refine far_rim E F ?_
  filter_upwards [hin, sit_ev (typ_of E.set), trace_pos E (named_of_occurs F.occurs)] with j h1 S ⟨c, hc, _⟩ v hv
  obtain ⟨d, h2, h3⟩ := h1 v hv
  exact ⟨d, h3, fun h4 => Set.disjoint_left.mp (roots_disjoint S) h2 ((under_some hr hc).choose_spec.2 h4)⟩

end CriticalFK.P1688
