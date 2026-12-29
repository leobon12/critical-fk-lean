import CriticalFK.P1257Initial
import CriticalFK.P1257RedContact

/-! P1741, fact 1 for red disks: the cap point is not in the closed disk. All flags at the cap point
belong to the ring (their edges are closed), so no flag and no side of the disk ends there. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1741
open ST1 S03 I01 P490 P1257

section
variable {D : S08.Filling} {J : JoinedDisk D.1 D.2}

/-- A ring flag of a red disk lies at a closed edge, and its partner at the same dart is in the ring. -/
theorem ring_pair (h : Coloured.ExactAt true J) {a : Dart (ST4.size J.index)} {b : Bool}
    (ht : Ring J (a, b)) : a.1 ∉ (mp J).2 ∧ Ring J (a, !b) := by
  have hc : a.1 ∉ (mp J).2 := by
    have h1 := Initial.ring_bit h ht
    unfold P70.firstFlag at h1
    intro hm
    cases b <;> simp [hm] at h1
  refine ⟨hc, ?_⟩
  have hs : seam (mp J) (a, b) = (a, !b) := by simp [seam, hc, across]
  rw [← hs]
  obtain ⟨⟨i, _ | _⟩, hy⟩ := ht
  · exact ⟨_, Initial.ring_seam' h hy⟩
  · exact ⟨_, (Initial.ring_seam h hy).2⟩

theorem ring_across (h : Coloured.ExactAt true J) {t : Flag (ST4.size J.index)} (ht : Ring J t) :
    Ring J (across (mp J).1.val 1 t) := by
  obtain ⟨⟨i, b⟩, hy⟩ := ht
  have h1 := h.2.1 (.inl t)
  rw [hy] at h1
  cases b
  · exact ⟨_, h1⟩
  · exact ⟨_, h1⟩

theorem ring_seams (h : Coloured.ExactAt true J) {t : Flag (ST4.size J.index)} (ht : Ring J t) :
    Ring J (seam (mp J) t) := by
  obtain ⟨⟨i, _ | _⟩, hy⟩ := ht
  · exact ⟨_, Initial.ring_seam' h hy⟩
  · exact ⟨_, (Initial.ring_seam h hy).2⟩

theorem ring_any (h : Coloured.ExactAt true J) {a : Dart (ST4.size J.index)} {b : Bool}
    (ht : Ring J (a, b)) (c : Bool) : Ring J (a, c) := by
  have := (ring_pair h ht).2
  cases b <;> cases c <;> assumption

/-- All flags at the cap point are flags of the ring. -/
theorem ring_vertex (h : Coloured.ExactAt true J) {a : Dart (ST4.size J.index)}
    (ha : (vertexGraph (mp J).1.val).connectedComponentMk J.anchor.1 =
      (vertexGraph (mp J).1.val).connectedComponentMk a) (b : Bool) : Ring J (a, b) := by
  have h0 : Ring J (J.anchor.1, true) := by
    obtain ⟨i, -, hi⟩ := h.2.2.2.2
    exact ⟨(i, true), by rw [← hi, ← h.1]⟩
  have key : ∀ x y, (vertexGraph (mp J).1.val).Adj x y → Ring J (x, true) → Ring J (y, true) := by
    rintro x y ⟨-, hxy | hxy⟩ hx
    · have := ring_across h (ring_any h hx false)
      simpa [across, hxy] using this
    · have := ring_across h hx
      have e : (mp J).1.val.symm x = y := by rw [← hxy]; exact Equiv.symm_apply_apply _ _
      refine ring_any h (b := false) ?_ true
      simpa [across, e] using this
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact ha
  have walk : ∀ x y, (vertexGraph (mp J).1.val).Walk x y → Ring J (x, true) → Ring J (y, true) := by
    intro x y w
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun hx => ih (key _ _ e hx)
  exact ring_any h (walk _ _ w h0) b

/-- A point of a flag which is the cap point is the blue corner, and the flag is in the ring. -/
theorem at_cap (h : Coloured.ExactAt true J) {t : Flag (ST4.size J.index)} {q : Triangle}
    (he : flagInclusion (mp J).1.val t q = capPoint J) : q = triangleCorner 0 ∧ Ring J t := by
  have hq : q = triangleCorner 0 := (P368.chain_of_eq _ he).1
  subst hq
  refine ⟨rfl, ?_⟩
  have h1 := (P266.corner_eq_iff _ (t, 0) ((J.anchor.1, false), 0)).1 he
  exact ring_vertex h (by simpa [P266.label, -SimpleGraph.ConnectedComponent.eq] using h1.symm) t.2

theorem ring_not_disk {t : Flag (ST4.size J.index)} (ht : Ring J t) {a : DiskDart D.2}
    (ha : J.darts.symm (.inl (.inl a)) = .inl t) : False := by
  obtain ⟨y, hy⟩ := ht
  rw [← ha, Equiv.apply_symm_apply] at hy
  cases hy

theorem cap_not_cell (h : Coloured.ExactAt true J) :
    capPoint J ∉ (Coloured.interiorAt true J).cell := by
  rintro ((hc | hc) | hc)
  · obtain ⟨t, hc⟩ := mem_iUnion.1 hc
    obtain ⟨ht, q, hq⟩ := mem_iUnion.1 hc
    have hr := (at_cap h hq).2
    obtain ⟨a, -, u, hu, htri⟩ := ht
    rcases (P70.triangleOf_eq_iff _ _ _).1 htri with rfl | rfl
    · exact ring_not_disk hr hu
    · have hs := ring_seams h hr
      rw [P70.seam_involutive] at hs
      exact ring_not_disk hs hu
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hc
    change capPoint J ∈ tutteSideTrace _ (J.darts.symm (.inl (.inl a))) at ha
    cases hx : J.darts.symm (.inl (.inl a)) with
    | inl t =>
      rw [hx] at ha
      obtain ⟨q, -, hq⟩ := ha
      exact ring_not_disk (at_cap h hq).2 hx
    | inr q =>
      rw [hx] at ha
      have key : ∀ t : Flag (ST4.size J.index), t.1.1 = (triangleFlag (mp J) q).1.1 → ∀ r,
          barycentric r (if (triangleFlag (mp J) q).1.1 ∈ (mp J).2 then 2 else 0) = 0 →
          flagInclusion (mp J).1.val t r = capPoint J → False := by
        intro t ht r hr hq
        obtain ⟨rfl, hR⟩ := at_cap h hq
        rw [ite_eq_right (ht ▸ (ring_pair h (a := t.1) (b := t.2) hR).1)] at hr
        simp [barycentric, triangleCorner] at hr
      rcases ha with ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩
      · exact key _ rfl r hr hq
      · exact key _ (P70.seam_edge _ _) r hr hq
  · obtain ⟨i, -, -⟩ := h.2.2.2.2
    have h0 : D.1 = 0 := hc.1
    have := i.isLt
    omega

end

/-- **Fact 1**: the cap point is outside the physical disk. -/
theorem cap_not_physical {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D} (h : Coloured.ExactAt true J)
    (ell : ℝ) (coins : ℕ → Bool) :
    J.place (capPoint J) ∉ (geometryOf J true ell coins).physical := by
  rintro ⟨z, hz, he⟩
  have := P266.uniformization_injective (representative J.sample.1).1 J.sample.2 he
  exact cap_not_cell (D := ⟨p, D⟩) h (this ▸ hz)

end CriticalFK.P1741
