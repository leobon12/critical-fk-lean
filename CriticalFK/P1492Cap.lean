import CriticalFK.P1492Fit

/-! P1492: the outside of the disk of a joined sphere, one triangle on every slot. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487 P1742

variable {red : Bool} {p : ℕ} {D : Disk p} {J : JoinedDisk p D}

theorem slot_occ {n : ℕ+} {M : ST1.Decorated n} {T : EmbeddedDisk M} (hT : DiskGeometry T) {i : ℕ} {t : Flag n} (h : sd T i = some (bs M t)) : decide (P84.Occ M t) = T.blue :=
  (P84.base_color M t).symm.trans (sd_color hT h)

theorem ring_out (h : Coloured.ExactAt red J) (t : Flag (ST4.size J.index)) :
    .inl t ∉ range (Coloured.interiorAt red J).dart ↔ RingFlag J t := by
  constructor
  · intro ht
    exact (disk_or_ring h t).resolve_left fun ⟨a, ha⟩ => ht ⟨a, ha⟩
  · rintro ⟨y, hy⟩ ⟨a, ha⟩
    have h1 : J.darts (inn J a) = .inl (.inl a) := darts_inn a
    rw [show inn J a = .inl t from ha, hy] at h1; cases h1

theorem capGeo (h : Coloured.ExactAt red J) : CapGeo (Coloured.interiorAt red J) := by
  have g := geo h
  have hp : (Coloured.interiorAt red J).filling.1 = p := rfl
  have key : ∀ {t : Flag (ST4.size J.index)} {i : Fin (p+0)} {b : Bool}, J.darts (.inl t) = .inr (i, b) →
      sd (Coloured.interiorAt red J) i.val = some (bs (mp J) t) ∧ (t.2 = red ↔ b = true) := by
    intro t i b ht
    have hb := P1257.Initial.ring_bit (D := ⟨p, D⟩) h ⟨_, ht⟩
    have main : ∀ {t : Flag (ST4.size J.index)}, J.darts (.inl t) = .inr (i, false) → sd (Coloured.interiorAt red J) i.val = some (bs (mp J) t) := by
      intro t ht
      have h2 := (P1257.Initial.ring_seam (D := ⟨p, D⟩) h (P1257.Initial.ring_seam' (D := ⟨p, D⟩) h ht)).1
      rw [P70.firstFlag_seam] at h2
      obtain ⟨d, h3, h4⟩ := P1257.Initial.ring_base (D := ⟨p, D⟩) h ht
      rw [P70.tutteNext_second _ _ h2] at h4
      have h5 := inn_of h4
      exact (sd_some (T := Coloured.interiorAt red J) h3).trans (congrArg some h5)
    cases b
    · have h2 := (P1257.Initial.ring_seam (D := ⟨p, D⟩) h (P1257.Initial.ring_seam' (D := ⟨p, D⟩) h ht)).1
      rw [P70.firstFlag_seam] at h2
      exact ⟨main ht, iff_of_false (fun e => h2 (hb.1 e)) (by simp)⟩
    · have h2 := P1257.Initial.ring_seam (D := ⟨p, D⟩) h ht
      refine ⟨(main h2.2).trans (congrArg some (congrArg Sum.inr (P70.triangleOf_seam _ t))), iff_of_true (hb.2 h2.1) rfl⟩
  refine ⟨fun t ht q hq => ?_, fun t ht => ?_⟩
  · have hr := (ring_out h t).1 ht
    by_contra h1
    refine cell_ne_cap h hq ?_ hr
    obtain ⟨⟨i, b⟩, hy⟩ := hr
    have h2 := slot_occ g (key hy).1
    have e : bi (mp J) t = cr (!red) := by
      unfold bi
      change decide (P84.Occ (mp J) t) = !red at h2
      cases red <;> simp_all [cr]
    rwa [← e]
  · obtain ⟨⟨i, b⟩, hy⟩ := (ring_out h t).1 ht
    obtain ⟨h1, h2⟩ := key hy
    have h3 := h.2.1 (.inl t)
    rw [hy] at h3
    refine ⟨i.val, i.isLt, h1, ?_⟩
    change sd _ (if t.2 = !(!red) then (i.val+1) % p else (i.val + p - 1) % p) = _
    rw [Bool.not_not]
    cases b
    · rw [ite_eq_right (by simpa using h2)]
      have h3' : J.darts (.inl (across (mp J).1.val 1 t)) = .inr (cyclicPrev i, true) := h3
      have := (key h3').1
      rw [← this]; congr 1
    · rw [ite_eq_left (h2.2 rfl)]
      have h3' : J.darts (.inl (across (mp J).1.val 1 t)) = .inr (cyclicNext i, false) := h3
      have := (key h3').1
      rw [← this]; congr 1

end CriticalFK.P1492
