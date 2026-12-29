import CriticalFK.P489Fiber

/-! P489: a function on the points of a decorated sphere from values at the vertices and prescribed functions on some
flags ("matched" flags). It is only a set function; `P489Paint` replaces it by a continuous one. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P489
open ST1 S03

variable {n : ℕ+}

/-- Values at the corners `v` (`v0`) and `f` (`v2`), and functions on the matched flags. -/
structure Skin (M : Decorated n) where
  v0 : Flag n → ℂ
  v2 : Flag n → ℂ
  a01 : ∀ t, v0 (across M.1.val 1 t) = v0 t
  a02 : ∀ t, v0 (across M.1.val 2 t) = v0 t
  a21 : ∀ t, v2 (across M.1.val 1 t) = v2 t
  a20 : ∀ t, v2 (across M.1.val 0 t) = v2 t
  μ : Flag n → Option (Triangle → ℂ)
  m1 : ∀ t g, μ t = some g → ∃ g', μ (across M.1.val 1 t) = some g' ∧ ∀ p, barycentric p 1 = 0 → g' p = g p
  ms : ∀ t g, μ t = some g → ∃ g', μ (seam M t) = some g' ∧ ∀ p, barycentric p (si M t) = 0 → g' p = g p
  mb : ∀ t g g', μ t = some g → μ (base M t) = some g' → ∀ p, barycentric p (bi M t) = 0 → g' p = g p
  c0 : ∀ t g, μ t = some g → g (triangleCorner 0) = v0 t
  c2 : ∀ t g, μ t = some g → g (triangleCorner 2) = v2 t

namespace Skin
variable {M : Decorated n} (S : Skin M)

/-- Value at a point of an unmatched flag: at a vertex which is near on the same cell. -/
def tv (t : Flag n) (p : Triangle) : ℂ :=
  if barycentric p 1 = 0 then if barycentric p 0 = 0 then S.v2 t else S.v0 t
  else if occ M t then S.v0 t else S.v2 t

def Hit (x : FlagSphere M.1.val) (z : ℂ) : Prop :=
  ∃ t g p, S.μ t = some g ∧ flagInclusion M.1.val t p = x ∧ g p = z

/-- The set function. -/
def c (x : FlagSphere M.1.val) : ℂ :=
  if h : ∃ z, S.Hit x z then h.choose else S.tv x.out.1 x.out.2

theorem v0_fiber {t t' : Flag n} {p p' : Triangle} (h0 : barycentric p 0 ≠ 0)
    (h : flagInclusion M.1.val t p = flagInclusion M.1.val t' p') : S.v0 t' = S.v0 t :=
  (fiber S.v0 (fun i hi u => by
    fin_cases i
    · exact absurd hi h0
    · exact S.a01 u
    · exact S.a02 u) h).2

theorem v2_fiber {t t' : Flag n} {p p' : Triangle} (h2 : barycentric p 2 ≠ 0)
    (h : flagInclusion M.1.val t p = flagInclusion M.1.val t' p') : S.v2 t' = S.v2 t :=
  (fiber S.v2 (fun i hi u => by
    fin_cases i
    · exact S.a20 u
    · exact S.a21 u
    · exact absurd hi h2) h).2

theorem corner_cases {p : Triangle} (h1 : barycentric p 1 = 0) :
    p = triangleCorner 0 ∨ p = triangleCorner 2 ∨ (barycentric p 0 ≠ 0 ∧ barycentric p 2 ≠ 0) := by
  by_cases h0 : barycentric p 0 = 0
  · exact .inr (.inl (corner_of_bary fun j hj => by fin_cases j <;> first | exact h0 | exact h1 | exact absurd rfl hj))
  by_cases h2 : barycentric p 2 = 0
  · exact .inl (corner_of_bary fun j hj => by fin_cases j <;> first | exact h2 | exact h1 | exact absurd rfl hj)
  · exact .inr (.inr ⟨h0, h2⟩)

theorem hit_unique {t t' : Flag n} {g g' : Triangle → ℂ} {p p' : Triangle} (ht : S.μ t = some g) (ht' : S.μ t' = some g')
    (h : flagInclusion M.1.val t p = flagInclusion M.1.val t' p') : g' p' = g p := by
  by_cases h1 : barycentric p 1 = 0
  · rcases corner_cases h1 with rfl | rfl | ⟨h0, h2⟩
    · have hp := (fiber (fun _ => ()) (fun _ _ _ => rfl) h).1
      rw [hp, S.c0 _ _ ht, S.c0 _ _ ht']
      exact S.v0_fiber (by rw [bary_corner]; simp) h
    · have hp := (fiber (fun _ => ()) (fun _ _ _ => rfl) h).1
      rw [hp, S.c2 _ _ ht, S.c2 _ _ ht']
      exact S.v2_fiber (by rw [bary_corner]; simp) h
    · obtain ⟨rfl, rfl | rfl⟩ := fiber_link M h0 h2 h
      · rw [ht] at ht'; cases ht'; rfl
      · obtain ⟨g₁, h3, h4⟩ := S.m1 _ _ ht
        rw [h3] at ht'; cases ht'; exact h4 _ h1
  · obtain ⟨rfl, h3⟩ := fiber_inner M h1 h
    rcases h3 with rfl | ⟨hs, rfl⟩ | ⟨hb, rfl⟩ | ⟨hs, hb, rfl⟩
    · rw [ht] at ht'; cases ht'; rfl
    · obtain ⟨g₁, h3, h4⟩ := S.ms _ _ ht
      rw [h3] at ht'; cases ht'; exact h4 _ hs
    · exact S.mb _ _ _ ht ht' _ hb
    · obtain ⟨g₁, h3, h4⟩ := S.ms _ _ ht'
      rw [seam_seam] at h3
      rw [← h4 _ (by rwa [si_seam, si_base])]
      exact S.mb _ _ _ ht h3 _ hb

theorem c_of_hit {x : FlagSphere M.1.val} {z : ℂ} (h : S.Hit x z) : S.c x = z := by
  have h' : ∃ z, S.Hit x z := ⟨z, h⟩
  unfold c
  rw [dite_eq_left h']
  obtain ⟨t, g, p, h1, h2, h3⟩ := h'.choose_spec
  obtain ⟨t', g', p', h1', h2', rfl⟩ := h
  rw [← h3]; exact S.hit_unique h1' h1 (h2'.trans h2.symm)

theorem c_matched {t : Flag n} {g : Triangle → ℂ} (h : S.μ t = some g) (p : Triangle) :
    S.c (flagInclusion M.1.val t p) = g p := S.c_of_hit ⟨t, g, p, h, rfl, rfl⟩

theorem c_miss {x : FlagSphere M.1.val} (h : ¬ ∃ z, S.Hit x z) :
    ∃ t p, x = flagInclusion M.1.val t p ∧ S.c x = S.tv t p :=
  ⟨x.out.1, x.out.2, (Quotient.out_eq x).symm, by unfold c; rw [dite_eq_right h]⟩

theorem c_corner0 (t : Flag n) : S.c (flagInclusion M.1.val t (triangleCorner 0)) = S.v0 t := by
  have b0 : barycentric (triangleCorner 0) 0 ≠ 0 := by rw [bary_corner]; simp
  have b1 : barycentric (triangleCorner 0) 1 = 0 := by rw [bary_corner]; simp
  by_cases h : ∃ z, S.Hit (flagInclusion M.1.val t (triangleCorner 0)) z
  · obtain ⟨z, h⟩ := h
    rw [S.c_of_hit h]
    obtain ⟨t', g, p, h1, h2, rfl⟩ := h
    obtain rfl := (fiber (fun _ => ()) (fun _ _ _ => rfl) h2.symm).1
    rw [S.c0 _ _ h1]; exact S.v0_fiber b0 h2.symm
  · obtain ⟨t', p, h1, h2⟩ := S.c_miss h
    obtain rfl := (fiber (fun _ => ()) (fun _ _ _ => rfl) h1).1
    rw [h2, tv, ite_eq_left b1, ite_eq_right b0]; exact S.v0_fiber b0 h1

theorem c_corner2 (t : Flag n) : S.c (flagInclusion M.1.val t (triangleCorner 2)) = S.v2 t := by
  have b0 : barycentric (triangleCorner 2) 0 = 0 := by rw [bary_corner]; simp
  have b1 : barycentric (triangleCorner 2) 1 = 0 := by rw [bary_corner]; simp
  have b2 : barycentric (triangleCorner 2) 2 ≠ 0 := by rw [bary_corner]; simp
  by_cases h : ∃ z, S.Hit (flagInclusion M.1.val t (triangleCorner 2)) z
  · obtain ⟨z, h⟩ := h
    rw [S.c_of_hit h]
    obtain ⟨t', g, p, h1, h2, rfl⟩ := h
    obtain rfl := (fiber (fun _ => ()) (fun _ _ _ => rfl) h2.symm).1
    rw [S.c2 _ _ h1]; exact S.v2_fiber b2 h2.symm
  · obtain ⟨t', p, h1, h2⟩ := S.c_miss h
    obtain rfl := (fiber (fun _ => ()) (fun _ _ _ => rfl) h1).1
    rw [h2, tv, ite_eq_left b1, ite_eq_left b0]; exact S.v2_fiber b2 h1

/-- The value of the base corner of a flag (its first vertex on the base side). -/
def vb (t : Flag n) : ℂ := if occ M t then S.v0 t else S.v2 t

/-- Values on an unmatched flag: at a vertex of its triangle, or on the base side of a matched triangle beyond the base. -/
theorem c_unmatched {t : Flag n} (ht : S.μ t = none) (p : Triangle) :
    let z := S.c (flagInclusion M.1.val t p)
    (z = S.vb t ∨ z = S.vb (seam M t)) ∨
    (barycentric p 1 = 0 ∧ barycentric p 0 ≠ 0 ∧ z = S.v0 t) ∨ (p = triangleCorner 2 ∧ z = S.v2 t) ∨
    (barycentric p (bi M t) = 0 ∧ ∃ g, (S.μ (base M t) = some g ∨ S.μ (base M (seam M t)) = some g) ∧ z = g p) := by
  intro z
  by_cases h1 : barycentric p 1 = 0
  · rcases corner_cases h1 with rfl | rfl | ⟨h0, h2⟩
    · exact .inr (.inl ⟨h1, by rw [bary_corner]; simp, S.c_corner0 t⟩)
    · exact .inr (.inr (.inl ⟨rfl, S.c_corner2 t⟩))
    · refine .inr (.inl ⟨h1, h0, ?_⟩)
      by_cases h : ∃ z, S.Hit (flagInclusion M.1.val t p) z
      · obtain ⟨z, t', g, p', h3, h4, -⟩ := h
        obtain ⟨rfl, rfl | rfl⟩ := fiber_link M h0 h2 h4.symm
        · rw [ht] at h3; cases h3
        · obtain ⟨g₁, h5, -⟩ := S.m1 _ _ h3
          rw [one_one, ht] at h5; cases h5
      · obtain ⟨t', p', h3, h4⟩ := S.c_miss h
        obtain rfl := (fiber (fun _ => ()) (fun _ _ _ => rfl) h3).1
        change S.c _ = _
        rw [h4, tv, ite_eq_left h1, ite_eq_right h0]; exact S.v0_fiber h0 h3
  · by_cases h : ∃ z, S.Hit (flagInclusion M.1.val t p) z
    · refine .inr (.inr (.inr ?_))
      obtain ⟨z', h⟩ := h
      have hz : z = z' := S.c_of_hit h
      obtain ⟨t', g, p', h3, h4, h5⟩ := h
      obtain ⟨rfl, h6⟩ := fiber_inner M h1 h4.symm
      rcases h6 with rfl | ⟨hs, rfl⟩ | ⟨hb, rfl⟩ | ⟨hs, hb, rfl⟩
      · rw [ht] at h3; cases h3
      · obtain ⟨g₁, h7, -⟩ := S.ms _ _ h3
        rw [seam_seam, ht] at h7; cases h7
      · exact ⟨hb, g, .inl h3, hz.trans h5.symm⟩
      · exact ⟨hb, g, .inr (by rw [← seam_base]; exact h3), hz.trans h5.symm⟩
    · obtain ⟨t', p', h3, h4⟩ := S.c_miss h
      refine .inl ?_
      obtain ⟨rfl, h6⟩ := fiber_inner M h1 h3
      have hz : z = S.vb t' := by
        change S.c _ = _
        rw [h4, tv, ite_eq_right h1]; rfl
      have hbase : ∀ u, S.vb (base M u) = S.vb u := by
        intro u
        unfold vb; simp only [occ_base]; unfold base bi
        split_ifs
        · exact S.a02 u
        · exact S.a20 u
      rcases h6 with rfl | ⟨hs, rfl⟩ | ⟨hb, rfl⟩ | ⟨hs, hb, rfl⟩
      · exact .inl hz
      · exact .inr hz
      · exact .inl (hz.trans (hbase t))
      · exact .inr (hz.trans (by rw [seam_base, hbase]))

theorem vb_values (t : Flag n) : S.vb t = S.v0 t ∨ S.vb t = S.v2 t := by
  unfold vb; split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem c_ball {R : Set ℂ} (h0 : ∀ t, S.v0 t ∈ R) (h2 : ∀ t, S.v2 t ∈ R) (hμ : ∀ t g, S.μ t = some g → ∀ p, g p ∈ R)
    (x : FlagSphere M.1.val) : S.c x ∈ R := by
  by_cases h : ∃ z, S.Hit x z
  · obtain ⟨z, h⟩ := h
    rw [S.c_of_hit h]
    obtain ⟨t, g, p, h1, -, rfl⟩ := h
    exact hμ t g h1 p
  · obtain ⟨t, p, -, h2'⟩ := S.c_miss h
    rw [h2', tv]; split_ifs <;> first | exact h0 t | exact h2 t

end Skin
end CriticalFK.P489
