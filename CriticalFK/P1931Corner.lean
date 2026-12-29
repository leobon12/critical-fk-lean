import CriticalFK.P1931Ring
import CriticalFK.P1492Fit

/-! P1931: the corners of the triangles of a ring. The inner corner of a triangle lies on the next inner base, the outer one on
the last outer base. So a set which contains the bases of a stretch of the ring contains the corners of its triangles. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P1487 P1492 P1488 P1927

variable {n : ℕ+} {M : ST1.Decorated n} {T C E : EmbeddedDisk M} {side : F14.Side} {runs l : List ℕ} {lk : ℕ → Bool → TutteSide M}
  {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}

/-- The number of the inner corner of a flag of the ring; the outer one has the number `2 - ic`. -/
def ic (T : EmbeddedDisk M) : Fin 3 := if T.blue then 2 else 0
def oc (T : EmbeddedDisk M) : Fin 3 := if T.blue then 0 else 2

theorem ic_ne (T : EmbeddedDisk M) : ic T ≠ 1 ∧ oc T ≠ 1 ∧ ic T ≠ oc T ∧ ∀ k : Fin 3, k = 1 ∨ k = ic T ∨ k = oc T := by
  unfold ic oc
  split_ifs <;> decide

namespace RingD
variable (h : RingD T C E side runs l lk bse rt)
include h

theorem bi_of {i b t c} (hc : (wd l)[i]? = some c) (ht : lk i b = .inl t) : bi M t = bif c then ic T else oc T := by
  have := h.occ hc ht
  unfold bi ic oc
  cases c <;> cases hb : T.blue <;> simp_all

/-- The corners of a flag on its base. -/
theorem on_bse {i b t c k} (hc : (wd l)[i]? = some c) (ht : lk i b = .inl t) (hk : k ≠ bif c then ic T else oc T) :
    flagInclusion M.1.val t (triangleCorner k) ∈ tutteSideTrace M (bse i) := by
  have hi := (List.getElem?_eq_some_iff.1 hc).1
  rw [← (h.tri hi ht).2]
  refine on_base (corner_side ?_)
  rw [h.bi_of hc ht]; exact hk

/-- Across a link the two outer corners agree, and the two inner ones. -/
theorem link_corner {i t u k} (ht : lk i true = .inl t) (hi : i + 1 < (wd l).length) (hu : lk (i+1) false = .inl u) (hk : k ≠ 1) :
    flagInclusion M.1.val t (triangleCorner k) = flagInclusion M.1.val u (triangleCorner k) := by
  have h1 := h.flip1 i hi
  rw [ht, hu] at h1
  obtain rfl : across M.1.val 1 t = u := Sum.inl.inj h1
  exact (glue_eq M t 1 (corner_side hk)).symm

/-- The two flags of a triangle have the same corner outside of the base. -/
theorem apex {i b t u c} (hc : (wd l)[i]? = some c) (ht : lk i b = .inl t) (hu : lk i (!b) = .inl u) :
    flagInclusion M.1.val t (triangleCorner (bif c then ic T else oc T)) = flagInclusion M.1.val u (triangleCorner (bif c then ic T else oc T)) := by
  have hi := (List.getElem?_eq_some_iff.1 hc).1
  have h1 := (h.tri hi ht).1
  rw [hu] at h1
  obtain rfl : u = seam M t := Sum.inl.inj h1
  have h2 := h.bi_of hc ht
  rw [← h2]
  obtain ⟨i₀, h3, h4⟩ : ∃ i₀ : Fin 3, i₀ ≠ 1 ∧ i₀ ≠ bi M t := by
    unfold bi; split_ifs
    exacts [⟨0, by decide, by decide⟩, ⟨2, by decide, by decide⟩]
  rw [← seam_eq h3 h4]
  exact (glue_eq M t i₀ (corner_side h4.symm)).symm

/-- The inner corner of a triangle on an outer base with a run lies on the first base of the run. -/
theorem inner_corner₀ {m : ℕ} (hm : m < l.length) (h3 : 0 < l[m]) {b t} (ht : lk (basePos l m) b = .inl t) :
    ∃ y, sd C ((C.filling.1 - pre l m) % C.filling.1) = some y ∧ flagInclusion M.1.val t (triangleCorner (ic T)) ∈ tutteSideTrace M y := by
  have a := (at_base l m hm).1
  have b' := (at_run l m hm 0 h3).1
  rw [Nat.add_zero] at b'
  have hi := (List.getElem?_eq_some_iff.1 b').1
  refine ⟨_, by have := h.inner m hm 0 h3; rwa [Nat.add_zero, Nat.add_zero] at this, ?_⟩
  obtain ⟨u, hu⟩ := h.inl _ hi false
  obtain ⟨v, hv⟩ := h.inl _ (by omega : basePos l m < _) true
  have e1 : flagInclusion M.1.val t (triangleCorner (ic T)) = flagInclusion M.1.val v (triangleCorner (ic T)) := by
    cases b
    · exact h.apex a ht hv
    · rw [ht] at hv; cases hv; rfl
  rw [e1, h.link_corner hv hi hu (ic_ne T).1]
  exact h.on_bse b' hu (ic_ne T).2.2.1

/-- The inner corner of a triangle on an outer base lies on the next inner base. -/
theorem inner_corner (d : ℕ) : ∀ {m : ℕ} (_ : m < l.length) (_ : ∃ h' : m + d < l.length, 0 < l[m+d]) {b t} (_ : lk (basePos l m) b = .inl t),
    ∃ y, sd C ((C.filling.1 - pre l m) % C.filling.1) = some y ∧ flagInclusion M.1.val t (triangleCorner (ic T)) ∈ tutteSideTrace M y := by
  induction d with
  | zero => exact fun hm ⟨_, h3⟩ _ _ ht => h.inner_corner₀ hm h3 ht
  | succ d ih =>
    intro m hm h3 b t ht
    have a := (at_base l m hm).1
    by_cases h0 : 0 < l[m]
    · exact h.inner_corner₀ hm h0 ht
    · obtain ⟨h2, h3⟩ := h3
      have hm1 : m + 1 < l.length := by omega
      have e := basePos_eq (show m + 1 ≤ l.length from hm)
      have e0 := basePos_eq hm.le
      have e2 := pre_succ hm
      have a' := (at_base l (m+1) hm1).1
      have e3 : basePos l (m+1) = basePos l m + 1 := by omega
      have hi := (List.getElem?_eq_some_iff.1 a').1
      obtain ⟨u, hu⟩ := h.inl _ hi false
      obtain ⟨v, hv⟩ := h.inl _ (by omega : basePos l m < _) true
      have e5 : m + 1 + d = m + (d+1) := by omega
      obtain ⟨y, h4, h5⟩ := ih (m := m+1) hm1 ⟨by omega, by simp only [e5]; exact h3⟩ hu
      refine ⟨y, by rwa [show pre l m = pre l (m+1) by omega], ?_⟩
      have e1 : flagInclusion M.1.val t (triangleCorner (ic T)) = flagInclusion M.1.val v (triangleCorner (ic T)) := by
        cases b
        · exact h.apex a ht hv
        · rw [ht] at hv; cases hv; rfl
      rw [e3] at hu hi
      rw [e1, h.link_corner hv hi hu (ic_ne T).1]
      exact h5

/-- The inner corner lies on the last base of the run before. -/
theorem inner_corner_back_one {m : ℕ} (hm : m + 1 < l.length) (h3 : ∃ h' : m < l.length, 0 < l[m]) {b t} (ht : lk (basePos l (m+1)) b = .inl t) :
    ∃ y, sd C ((C.filling.1 - (pre l (m+1) - 1)) % C.filling.1) = some y ∧ flagInclusion M.1.val t (triangleCorner (ic T)) ∈ tutteSideTrace M y := by
  obtain ⟨h2, h3⟩ := h3
  have e := basePos_eq hm.le
  have e0 := basePos_eq h2.le
  have e2 := pre_succ h2
  have a := (at_base l (m+1) hm).1
  have b' := (at_run l m h2 (l[m]-1) (by omega)).1
  rw [show basePos l m + 1 + (l[m] - 1) = basePos l m + l[m] by omega] at b'
  have e3 : basePos l (m+1) = basePos l m + l[m] + 1 := by omega
  have hi := (List.getElem?_eq_some_iff.1 a).1
  obtain ⟨u, hu⟩ := h.inl _ hi false
  obtain ⟨v, hv⟩ := h.inl _ (by omega : basePos l m + l[m] < _) true
  refine ⟨_, by have := h.inner m h2 (l[m]-1) (by omega); rwa [show pre l m + (l[m] - 1) = pre l (m+1) - 1 by omega, show basePos l m + 1 + (l[m] - 1) = basePos l m + l[m] by omega] at this, ?_⟩
  have e1 : flagInclusion M.1.val t (triangleCorner (ic T)) = flagInclusion M.1.val u (triangleCorner (ic T)) := by
    cases b
    · rw [ht] at hu; cases hu; rfl
    · exact h.apex a ht hu
  rw [e3] at hu hi
  rw [e1, ← h.link_corner hv hi hu (ic_ne T).1]
  exact h.on_bse b' hv (ic_ne T).2.2.1

/-- It lies on the inner base before, too. -/
theorem inner_corner_back (d : ℕ) : ∀ {m : ℕ} (_ : m + d + 1 < l.length) (_ : ∃ h' : m < l.length, 0 < l[m]) {b t} (_ : lk (basePos l (m+d+1)) b = .inl t),
    ∃ y, sd C ((C.filling.1 - (pre l (m+d+1) - 1)) % C.filling.1) = some y ∧ flagInclusion M.1.val t (triangleCorner (ic T)) ∈ tutteSideTrace M y := by
  induction d with
  | zero => exact fun hm h3 _ _ ht => h.inner_corner_back_one hm h3 ht
  | succ d ih =>
    intro m hm h3 b t ht
    have hm0 : m + d + 1 < l.length := by omega
    have e := basePos_eq hm.le
    have e0 := basePos_eq hm0.le
    have e2 := pre_succ hm0
    by_cases h0 : 0 < l[m+d+1]
    · have := h.inner_corner_back_one hm ⟨hm0, h0⟩ ht
      exact this
    · have a := (at_base l (m+(d+1)+1) hm).1
      have e3 : basePos l (m+(d+1)+1) = basePos l (m+d+1) + 1 := by rw [show m + (d+1) + 1 = m + d + 1 + 1 by omega] at *; omega
      have hi := (List.getElem?_eq_some_iff.1 a).1
      obtain ⟨u, hu⟩ := h.inl _ hi false
      obtain ⟨v, hv⟩ := h.inl _ (by omega : basePos l (m+d+1) < _) true
      obtain ⟨y, h4, h5⟩ := ih hm0 h3 hv
      refine ⟨y, by rwa [show pre l (m+(d+1)+1) = pre l (m+d+1) by rw [show m + (d+1) + 1 = m + d + 1 + 1 by omega]; omega], ?_⟩
      have e1 : flagInclusion M.1.val t (triangleCorner (ic T)) = flagInclusion M.1.val u (triangleCorner (ic T)) := by
        cases b
        · rw [ht] at hu; cases hu; rfl
        · exact h.apex a ht hu
      rw [e3] at hu hi
      rw [e1, ← h.link_corner hv hi hu (ic_ne T).1]
      exact h5

/-- The outer corner of a triangle in the run at corner `m` lies on the outer base `m`. -/
theorem outer_corner {m : ℕ} (hm : m < l.length) : ∀ t < l[m], ∀ {b u}, lk (basePos l m + 1 + t) b = .inl u →
    flagInclusion M.1.val u (triangleCorner (oc T)) ∈ tutteSideTrace M (bse (basePos l m)) := by
  intro t
  induction t with
  | zero =>
    intro ht b u hu
    have a := (at_base l m hm).1
    have b' := (at_run l m hm 0 ht).1
    rw [Nat.add_zero] at b' hu
    have hi := (List.getElem?_eq_some_iff.1 b').1
    obtain ⟨u', hu'⟩ := h.inl _ hi false
    obtain ⟨v, hv⟩ := h.inl _ (by omega : basePos l m < _) true
    have e1 : flagInclusion M.1.val u (triangleCorner (oc T)) = flagInclusion M.1.val u' (triangleCorner (oc T)) := by
      cases b
      · rw [hu] at hu'; cases hu'; rfl
      · exact h.apex b' hu hu'
    rw [e1, ← h.link_corner hv hi hu' (ic_ne T).2.1]
    exact h.on_bse a hv (ic_ne T).2.2.1.symm
  | succ t ih =>
    intro ht b u hu
    have b' := (at_run l m hm (t+1) ht).1
    have hi := (List.getElem?_eq_some_iff.1 b').1
    obtain ⟨u', hu'⟩ := h.inl _ hi false
    obtain ⟨v, hv⟩ := h.inl _ (by omega : basePos l m + 1 + t < _) true
    have e1 : flagInclusion M.1.val u (triangleCorner (oc T)) = flagInclusion M.1.val u' (triangleCorner (oc T)) := by
      cases b
      · rw [hu] at hu'; cases hu'; rfl
      · exact h.apex b' hu hu'
    rw [← Nat.add_assoc] at hi hu'
    rw [e1, ← h.link_corner hv hi hu' (ic_ne T).2.1]
    exact ih (by omega) hv

omit h in
/-- Three corners. -/
theorem corners {A : Set (FlagSphere M.1.val)} {u : Flag n} (h1 : flagInclusion M.1.val u (triangleCorner 1) ∈ A)
    (h2 : flagInclusion M.1.val u (triangleCorner (ic T)) ∈ A) (h3 : flagInclusion M.1.val u (triangleCorner (oc T)) ∈ A) :
    ∀ k, flagInclusion M.1.val u (triangleCorner k) ∈ A := by
  intro k
  rcases (ic_ne T).2.2.2 k with rfl | rfl | rfl <;> assumption

/-- A triangle on the outer base `m`. -/
theorem corners_outer {A : Set (FlagSphere M.1.val)} {m : ℕ} (hm : m < l.length) (d : ℕ) (hr : ∃ h' : m + d < l.length, 0 < l[m+d])
    (h1 : tutteSideTrace M (bse (basePos l m)) ⊆ A) (h2 : C.slotTrace ((C.filling.1 - pre l m) % C.filling.1) ⊆ A) {b t}
    (ht : lk (basePos l m) b = .inl t) : ∀ k, flagInclusion M.1.val t (triangleCorner k) ∈ A := by
  have a := (at_base l m hm).1
  obtain ⟨y, h3, h4⟩ := h.inner_corner d hm hr ht
  rw [sd_trace h3] at h2
  exact corners (T := T) (h1 (h.on_bse a ht (ic_ne T).1.symm)) (h2 h4) (h1 (h.on_bse a ht (ic_ne T).2.2.1.symm))

/-- The same, with the inner base before. -/
theorem corners_outer_back {A : Set (FlagSphere M.1.val)} {m : ℕ} (d : ℕ) (hm : m + d + 1 < l.length) (hr : ∃ h' : m < l.length, 0 < l[m])
    (h1 : tutteSideTrace M (bse (basePos l (m+d+1))) ⊆ A) (h2 : C.slotTrace ((C.filling.1 - (pre l (m+d+1) - 1)) % C.filling.1) ⊆ A) {b t}
    (ht : lk (basePos l (m+d+1)) b = .inl t) : ∀ k, flagInclusion M.1.val t (triangleCorner k) ∈ A := by
  have a := (at_base l (m+d+1) hm).1
  obtain ⟨y, h3, h4⟩ := h.inner_corner_back d hm hr ht
  rw [sd_trace h3] at h2
  exact corners (T := T) (h1 (h.on_bse a ht (ic_ne T).1.symm)) (h2 h4) (h1 (h.on_bse a ht (ic_ne T).2.2.1.symm))

/-- A triangle on an inner base. -/
theorem corners_inner {A : Set (FlagSphere M.1.val)} {m : ℕ} (hm : m < l.length) {s : ℕ} (hs : s < l[m])
    (h1 : tutteSideTrace M (bse (basePos l m)) ⊆ A) (h2 : C.slotTrace ((C.filling.1 - (pre l m + s)) % C.filling.1) ⊆ A) {b t}
    (ht : lk (basePos l m + 1 + s) b = .inl t) : ∀ k, flagInclusion M.1.val t (triangleCorner k) ∈ A := by
  have a := (at_run l m hm s hs).1
  rw [sd_trace (h.inner m hm s hs)] at h2
  exact corners (T := T) (h2 (h.on_bse a ht (ic_ne T).2.1.symm)) (h2 (h.on_bse a ht (ic_ne T).2.2.1)) (h1 (h.outer_corner hm s hs ht))

end RingD
end CriticalFK.P1931
