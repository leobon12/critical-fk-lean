import CriticalFK.P489Kit
import CriticalFK.P489Paint

/-! P489: the comparison map of one disk, with explicit errors on all flags. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P489
open ST1 S03 S48 I01 P70

variable {D : S08.Filling} {J : JoinedDisk D.1 D.2}

/-- The other half of the triangle of a flag, in darts. -/
theorem seam_dart (hJ : J.Exact) {t : ST1.Flag (ST4.size J.index)} {d : DiskDart D.2} (h : J.darts (.inl t) = .inl (.inl d)) :
    ∃ d', J.darts (.inl (seam (representative J.sample.1) t)) = .inl (.inl d') ∧ diskCrossed D.2 d' ∧
      (d' = diskNext D.2 d ∨ d' = diskNext D.2 (diskNext D.2 d)) := by
  set M := representative J.sample.1
  have hd : ¬ Rim D.2 d := fun h' => rim_uncrossed h' (dart_crossed hJ h)
  have n1 : J.darts (tutteNext M (.inl t)) = .inl (.inl (diskNext D.2 d)) := by
    rw [hJ.2.2.1, h, next_inner hd]
  by_cases hf : firstFlag M t
  · rw [tutteNext_first M t hf] at n1
    exact ⟨_, n1, dart_crossed hJ n1, .inl rfl⟩
  · have n2 : J.darts (tutteNext M (tutteNext M (.inl t))) = .inl (.inl (diskNext D.2 (diskNext D.2 d))) := by
      rw [hJ.2.2.1, n1, next_inner fun h => hd (rim_next.1 h)]
    have e : tutteNext M (tutteNext M (.inl t)) = .inl (seam M t) := by
      rw [tutteNext_second M t hf]
      change Sum.inl (triangleFlag M (triangleOf M t)) = _
      rw [triangleFlag_of_second M t hf]
    rw [e] at n2
    exact ⟨_, n2, dart_crossed hJ n2, .inr rfl⟩

/-- Distances in a triangle between the ends of its crossed sides. -/
theorem tri_dist {f : DiskDart D.2 → ℂ} (hf : VF D.2 f) {d d' : DiskDart D.2} (hd : diskCrossed D.2 d)
    (h : d' = diskNext D.2 d ∨ d' = diskNext D.2 (diskNext D.2 d)) :
    dist (f d') (f d) ≤ dist (f d) (f (diskFlip D.2 d)) + dist (f d') (f (diskFlip D.2 d')) ∧
    dist (f (diskFlip D.2 d')) (f d) ≤ dist (f d) (f (diskFlip D.2 d)) + dist (f d') (f (diskFlip D.2 d')) := by
  have h1 : 0 ≤ dist (f d') (f (diskFlip D.2 d')) := dist_nonneg
  have h2 : 0 ≤ dist (f d) (f (diskFlip D.2 d)) := dist_nonneg
  rcases h with h | h
  · have e : f d' = f (diskFlip D.2 d) := by rw [h, hf]
    have e1 : dist (f d') (f d) = dist (f d) (f (diskFlip D.2 d)) := by rw [e, dist_comm]
    refine ⟨by linarith, ?_⟩
    have := dist_triangle_left (f (diskFlip D.2 d')) (f d) (f d')
    linarith
  · have e : f (diskFlip D.2 d') = f d := by
      rw [← hf, h, (inner_tri fun h' => rim_uncrossed h' hd).1]
    rw [e] at h1 ⊢
    refine ⟨by linarith, by rw [dist_self]; linarith⟩

namespace Kit
variable (T : Kit J)

/-- The two points of the closed side in one ring flag of a matched piece have near values. -/
def RingSmall (e : ℝ) : Prop := ∀ k i b t, RFlag (T.K k) i b t → ∀ p q, spot (T.K k) t p ∈ capSide (T.K k) →
  spot (T.K k) t q ∈ capSide (T.K k) → dist (T.Φ k (spot (T.K k) t p)) (T.Φ k (spot (T.K k) t q)) ≤ e

variable {T}

theorem ends {t' : ST1.Flag (ST4.size J.index)} {d} (h : J.darts (.inl t') = .inl (.inl d)) :
    (w0 T.M T.V t' = T.f d ∨ w0 T.M T.V t' = T.f (diskFlip D.2 d)) ∧
      (w2 T.M T.V t' = T.f d ∨ w2 T.M T.V t' = T.f (diskFlip D.2 d)) := by
  have e1 : T.V (.inl t') = T.f d := by unfold V; rw [h]; rfl
  have e2 : T.V (.inl (across T.M.1.val 1 t')) = T.f (diskFlip D.2 d) := by
    have := T.hJ.2.1 (.inl t')
    rw [h] at this
    unfold V; rw [show J.darts (.inl (across T.M.1.val 1 t')) = _ from this]; rfl
  unfold w0 w2
  rw [e1, e2]
  cases t'.2 <;> simp

theorem base_near {e : ℝ} (he : T.RingSmall e) {t' : ST1.Flag (ST4.size J.index)} (ht : T.μ t' = none)
    {g : Triangle → ℂ} (hg : T.μ (base T.M t') = some g) {p : Triangle} (hp : barycentric p (bi T.M t') = 0) :
    dist (g p) (T.skin.vb t') ≤ e := by
  obtain ⟨k, t, h, rfl⟩ := of_μ hg
  obtain ⟨i, b, hr⟩ := h.base_ring T.hJ (T.hK k) (T.emb k) fun t₂ h' => μ_none ht k t₂ (by rwa [base_base] at h')
  have hf := (h.tri T.hJ (T.hK k) (T.emb k)).2.1
  have key : ∀ q, barycentric q (bi T.M t') = 0 → T.fn k t (base T.M t') q =
      T.Φ k (spot (T.K k) (base (T.N k) t) (samePoint t (base T.M t') q)) ∧
      spot (T.K k) (base (T.N k) t) (samePoint t (base T.M t') q) ∈ capSide (T.K k) := by
    intro q hq
    have e1 : spot (T.K k) (base (T.N k) t) (samePoint t (base T.M t') q) =
        spot (T.K k) t (samePoint t (base T.M t') q) :=
      spot_across _ t (by rw [(same_bary hf q).2, bi_base]; exact hq)
    rw [e1]
    obtain ⟨a, h1, -⟩ := h
    exact ⟨rfl, cell_side h1 _⟩
  have hv : ∃ q, barycentric q (bi T.M t') = 0 ∧ T.skin.vb t' = T.fn k t (base T.M t') q := by
    unfold Skin.vb
    by_cases ho : occ T.M t'
    · refine ⟨triangleCorner 0, by unfold bi; rw [ite_eq_left ho, bary_corner]; simp, ?_⟩
      rw [ite_eq_left ho, (fn_corner h).1]
      unfold base bi; rw [ite_eq_left ho]; exact (T.skin.a02 t').symm
    · refine ⟨triangleCorner 2, by unfold bi; rw [ite_eq_right ho, bary_corner]; simp, ?_⟩
      rw [ite_eq_right ho, (fn_corner h).2]
      unfold base bi; rw [ite_eq_right ho]; exact (T.skin.a20 t').symm
  obtain ⟨q, hq, e2⟩ := hv
  rw [e2, (key p hp).1, (key q hq).1]
  exact he k i b _ hr _ _ (key p hp).2 (key q hq).2

/-- Values on an unmatched flag, up to `e` the values at the vertices of its triangle. -/
theorem c_free {e : ℝ} (h0 : 0 ≤ e) (he : T.RingSmall e) {t' : ST1.Flag (ST4.size J.index)} (ht : T.μ t' = none) (p : Triangle) :
    dist (T.c (spot J t' p)) (T.skin.vb t') ≤ e ∨ dist (T.c (spot J t' p)) (T.skin.vb (seam T.M t')) ≤ e ∨
      T.c (spot J t' p) = w0 T.M T.V t' ∨ (p = triangleCorner 2 ∧ T.c (spot J t' p) = w2 T.M T.V t') := by
  have hs : T.μ (seam T.M t') = none := by
    rcases hg : T.μ (seam T.M t') with _ | g
    · rfl
    · obtain ⟨g', h1, -⟩ := T.skin.ms _ _ hg
      rw [seam_seam] at h1
      change T.μ t' = _ at h1
      rw [ht] at h1; cases h1
  rcases T.skin.c_unmatched ht p with (h | h) | ⟨-, -, h⟩ | ⟨h, h'⟩ | ⟨h, g, hg | hg, h'⟩
  · exact .inl (by change dist (T.skin.c _) _ ≤ e; rw [show T.skin.c (spot J t' p) = _ from h, dist_self]; exact h0)
  · exact .inr (.inl (by change dist (T.skin.c _) _ ≤ e; rw [show T.skin.c (spot J t' p) = _ from h, dist_self]; exact h0))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h, h'⟩))
  · left
    change dist (T.skin.c _) _ ≤ e
    rw [show T.skin.c (spot J t' p) = _ from h']; exact base_near he ht hg h
  · right; left
    change dist (T.skin.c _) _ ≤ e
    rw [show T.skin.c (spot J t' p) = _ from h']; exact base_near he hs hg (by rw [bi_seam]; exact h)

theorem free_of {t' : ST1.Flag (ST4.size J.index)} {d} (h : J.darts (.inl t') = .inl (.inl d)) (hd : ∀ k a, T.u k a ≠ d) :
    T.μ t' = none := by
  rcases hg : T.μ t' with _ | g
  · rfl
  · obtain ⟨k, t, ⟨a, -, h2⟩, -⟩ := of_μ hg
    rw [h] at h2
    exact absurd (Sum.inl.inj (Sum.inl.inj h2)).symm (hd k a)

theorem of_free {t' : ST1.Flag (ST4.size J.index)} {d} (h : J.darts (.inl t') = .inl (.inl d)) (hd : T.μ t' = none) (k a) :
    T.u k a ≠ d := by
  rintro rfl
  have h1 : diskCrossed (T.Q k).2 a := ((T.emb k).cross a).1 (dart_crossed T.hJ h)
  obtain ⟨t, ht⟩ := ((T.hK k).2.2.2.1 ((T.K k).darts.symm (.inl (.inl a)))).2 (by rw [Equiv.apply_symm_apply]; exact h1)
  exact μ_none hd k t ⟨a, by rw [← ht, Equiv.apply_symm_apply], h⟩

/-- Values on an unmatched flag inside of the disk. -/
theorem c_inner {e : ℝ} (h0 : 0 ≤ e) (he : T.RingSmall e) {t' : ST1.Flag (ST4.size J.index)} {d}
    (h : J.darts (.inl t') = .inl (.inl d)) (hd : ∀ k a, T.u k a ≠ d) :
    ∃ d', (d' = diskNext D.2 d ∨ d' = diskNext D.2 (diskNext D.2 d)) ∧ diskCrossed D.2 d' ∧ (∀ k a, T.u k a ≠ d') ∧
      ∀ p, dist (T.c (spot J t' p)) (T.f d) ≤
        e + (dist (T.f d) (T.f (diskFlip D.2 d)) + dist (T.f d') (T.f (diskFlip D.2 d'))) := by
  have ht := free_of h hd
  obtain ⟨d', h1, h2, h3⟩ := seam_dart T.hJ h
  have hs : T.μ (seam T.M t') = none := by
    rcases hg : T.μ (seam T.M t') with _ | g
    · rfl
    · obtain ⟨g', h1, -⟩ := T.skin.ms _ _ hg
      rw [seam_seam] at h1
      change T.μ t' = _ at h1
      rw [ht] at h1; cases h1
  refine ⟨d', h3, h2, of_free h1 hs, fun p => ?_⟩
  obtain ⟨a1, a2⟩ := ends (T := T) h
  obtain ⟨b1, b2⟩ := ends (T := T) h1
  obtain ⟨c1, c2⟩ := tri_dist T.vf (dart_crossed T.hJ h) h3
  set R := dist (T.f d) (T.f (diskFlip D.2 d)) + dist (T.f d') (T.f (diskFlip D.2 d'))
  have hR : 0 ≤ R := add_nonneg dist_nonneg dist_nonneg
  have r1 : dist (T.f (diskFlip D.2 d)) (T.f d) ≤ R := by
    rw [dist_comm]; exact le_add_of_nonneg_right dist_nonneg
  have v0 : dist (w0 T.M T.V t') (T.f d) ≤ R := by
    rcases a1 with a | a <;> rw [a]
    · rw [dist_self]; exact hR
    · exact r1
  have v2 : dist (w2 T.M T.V t') (T.f d) ≤ R := by
    rcases a2 with a | a <;> rw [a]
    · rw [dist_self]; exact hR
    · exact r1
  have vb1 : dist (T.skin.vb t') (T.f d) ≤ R := by
    rcases T.skin.vb_values t' with a | a <;> rw [a]
    · exact v0
    · exact v2
  have vb2 : dist (T.skin.vb (seam T.M t')) (T.f d) ≤ R := by
    rcases T.skin.vb_values (seam T.M t') with a | a <;> rw [a]
    · rcases b1 with a | a
      · rw [show T.skin.v0 _ = _ from a]; exact c1
      · rw [show T.skin.v0 _ = _ from a]; exact c2
    · rcases b2 with a | a
      · rw [show T.skin.v2 _ = _ from a]; exact c1
      · rw [show T.skin.v2 _ = _ from a]; exact c2
  rcases c_free h0 he ht p with q | q | q | ⟨-, q⟩
  · exact (dist_triangle _ _ _).trans (add_le_add q vb1)
  · exact (dist_triangle _ _ _).trans (add_le_add q vb2)
  · rw [q]; linarith
  · rw [q]; linarith

/-- Values on the closed half of a flag of the ring. -/
theorem c_rim {e : ℝ} (h0 : 0 ≤ e) (he : T.RingSmall e) {i b} {t' : ST1.Flag (ST4.size J.index)} (h : RFlag J i b t')
    {p : Triangle} (hp : barycentric p 2 ≤ 1 / 3) :
    dist (T.c (spot J t' p)) (T.f (slot D.2 T.pos i.val)) ≤
      e + dist (T.f (slot D.2 T.pos i.val)) (T.f (slot D.2 T.pos (i.val + 1))) := by
  have ht : T.μ t' = none := by
    rcases hg : T.μ t' with _ | g
    · rfl
    · obtain ⟨k, t, ⟨a, -, h2⟩, -⟩ := of_μ hg
      rw [show J.darts (.inl t') = _ from h] at h2; cases h2
  set R := dist (T.f (slot D.2 T.pos i.val)) (T.f (slot D.2 T.pos (i.val + 1)))
  have hR : 0 ≤ R := dist_nonneg
  have key : ∀ {b t'}, RFlag J i b t' → dist (w0 T.M T.V t') (T.f (slot D.2 T.pos i.val)) ≤ R ∧
      T.skin.vb t' = w0 T.M T.V t' := by
    intro b t' h
    refine ⟨?_, by unfold Skin.vb; rw [ite_eq_left (rflag_bit T.hJ h).2]; rfl⟩
    rw [show w0 T.M T.V t' = _ from rflag_v0 T.hJ T.pos T.f h]
    cases b
    · simp only [Bool.false_eq_true, ite_false, dist_self]; exact hR
    · simp only [ite_true]; rw [dist_comm]
  have k1 := key h
  have k2 := key (rflag_seam T.hJ h)
  rcases c_free h0 he ht p with q | q | q | ⟨q, -⟩
  · rw [k1.2] at q; exact (dist_triangle _ _ _).trans (add_le_add q k1.1)
  · rw [show T.skin.vb (seam T.M t') = _ from k2.2] at q
    exact (dist_triangle _ _ _).trans (add_le_add q k2.1)
  · rw [q]; linarith [k1.1]
  · rw [q, bary_corner] at hp; norm_num at hp

end Kit
end CriticalFK.P489
