import CriticalFK.P489Match
import CriticalFK.P481Cap

/-! P489: matched pieces with functions on their capped spheres and values at the vertices of the disk give a skin. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P489
open ST1 S03 S48 I01 P70

theorem samePoint_congr {m n m' n' : ℕ+} {t : ST1.Flag m} {t' : ST1.Flag n} {s : ST1.Flag m'} {s' : ST1.Flag n'}
    (h : t.2 = t'.2 ↔ s.2 = s'.2) (p : Triangle) : samePoint t t' p = samePoint s s' p := by
  unfold samePoint; simp only [h]

/-- The exchanged sides have the same zero coordinates. -/
theorem swap_bary (p : Triangle) :
    (barycentric (swapCorners p) 0 = 0 ↔ barycentric p 2 = 0) ∧
    (barycentric (swapCorners p) 1 = 0 ↔ barycentric p 1 = 0) ∧
    (barycentric (swapCorners p) 2 = 0 ↔ barycentric p 0 = 0) := by
  have h := swapCorners_edges p
  exact ⟨h.2.2, h.1, h.2.1⟩

theorem swap_swap (p : Triangle) : swapCorners (swapCorners p) = p :=
  swapCorners_involutive p

theorem same_same {m n : ℕ+} (t : ST1.Flag m) (t' : ST1.Flag n) (p : Triangle) :
    samePoint t t' (samePoint t t' p) = p := by
  unfold samePoint; split_ifs
  · rfl
  · exact swap_swap p

theorem same_continuous {m n : ℕ+} (t : ST1.Flag m) (t' : ST1.Flag n) : Continuous (samePoint t t') := by
  unfold samePoint; split_ifs
  · exact continuous_id
  · exact swapCorners_continuous

theorem same_bary_one {m n : ℕ+} (t : ST1.Flag m) (t' : ST1.Flag n) (p : Triangle) :
    barycentric (samePoint t t' p) 1 = 0 ↔ barycentric p 1 = 0 := by
  unfold samePoint; split_ifs
  · rfl
  · exact (swap_bary p).2.1

theorem same_bary {m n : ℕ+} {N : Decorated m} {M : Decorated n} {t : ST1.Flag m} {t' : ST1.Flag n}
    (h : firstFlag N t ↔ firstFlag M t') (p : Triangle) :
    (barycentric (samePoint t t' p) (si N t) = 0 ↔ barycentric p (si M t') = 0) ∧
      (barycentric (samePoint t t' p) (bi N t) = 0 ↔ barycentric p (bi M t') = 0) := by
  rw [first_iff, first_iff] at h
  unfold samePoint si bi
  by_cases ho : occ N t <;> by_cases ho' : occ M t' <;> cases hb : t.2 <;> cases hb' : t'.2 <;>
    simp [ho, ho', hb, hb'] at h ⊢ <;>
    exact ⟨by first | exact (swap_bary p).1 | exact (swap_bary p).2.2, by first | exact (swap_bary p).1 | exact (swap_bary p).2.2⟩

theorem same_corner {m n : ℕ+} (t : ST1.Flag m) (t' : ST1.Flag n) :
    samePoint t t' (triangleCorner 0) = triangleCorner (if t.2 = t'.2 then 0 else 2) ∧
      samePoint t t' (triangleCorner 2) = triangleCorner (if t.2 = t'.2 then 2 else 0) := by
  unfold samePoint; split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨swapCorners_corner_zero, swapCorners_corner_two⟩

/-- Matched pieces with functions on their capped spheres, and values at the vertices of the disk. -/
structure Kit {D : S08.Filling} (J : JoinedDisk D.1 D.2) where
  κ : Type
  Q : κ → S08.Filling
  u : ∀ k, DiskDart (Q k).2 → DiskDart D.2
  K : ∀ k, JoinedDisk (Q k).1 (Q k).2
  Φ : ∀ k, Cap (K k) → ℂ
  f : DiskDart D.2 → ℂ
  pos : 0 < D.1
  hJ : J.Exact
  hK : ∀ k, (K k).Exact
  emb : ∀ k, Emb (Q k) D (u k)
  disj : ∀ k k' a a', u k a = u k' a' → k = k'
  cont : ∀ k, ContinuousOn (Φ k) (capSide (K k))
  ball : ∀ k, MapsTo (Φ k) (capSide (K k)) (Metric.closedBall 0 1)
  vf : VF D.2 f
  fball : ∀ a, f a ∈ Metric.closedBall (0 : ℂ) 1
  val : ∀ k a, f (u k a) = Φ k (origin (K k) a)

namespace Kit
variable {D : S08.Filling} {J : JoinedDisk D.1 D.2} (T : Kit J)

abbrev M (_ : Kit J) : Decorated (ST4.size J.index) := representative J.sample.1
abbrev N (k : T.κ) : Decorated (ST4.size (T.K k).index) := representative (T.K k).sample.1

def V (s : TutteSide T.M) : ℂ := capV T.pos T.f (J.darts s)

theorem tvf : TVF T.M T.V := cap_tvf T.hJ T.pos T.vf

/-- The function of a matched flag. -/
def fn (k : T.κ) (t : ST1.Flag (ST4.size (T.K k).index)) (t' : ST1.Flag (ST4.size J.index)) (p : Triangle) : ℂ :=
  T.Φ k (spot (T.K k) t (samePoint t t' p))

def μ (t' : ST1.Flag (ST4.size J.index)) : Option (Triangle → ℂ) :=
  if h : ∃ k t, Same J (T.K k) (T.u k) t t' then some (T.fn h.choose h.choose_spec.choose t') else none

variable {T}

theorem same_key {k k' : T.κ} {t t₂ t'} (h : Same J (T.K k) (T.u k) t t') (h2 : Same J (T.K k') (T.u k') t₂ t') : k = k' := by
  obtain ⟨a, -, h3⟩ := h
  obtain ⟨b, -, h5⟩ := h2
  rw [h3] at h5
  exact T.disj _ _ _ _ (Sum.inl.inj (Sum.inl.inj h5))

theorem μ_eq {k : T.κ} {t t'} (h : Same J (T.K k) (T.u k) t t') : T.μ t' = some (T.fn k t t') := by
  have h' : ∃ k t, Same J (T.K k) (T.u k) t t' := ⟨k, t, h⟩
  unfold μ
  rw [dite_eq_left h']
  have key : ∀ k₂ t₂, Same J (T.K k₂) (T.u k₂) t₂ t' → T.fn k₂ t₂ t' = T.fn k t t' := by
    intro k₂ t₂ h2
    obtain rfl := same_key h h2
    rw [h.unique (T.emb k) h2]
  exact congrArg some (key _ _ h'.choose_spec.choose_spec)

theorem of_μ {t'} {g : Triangle → ℂ} (h : T.μ t' = some g) : ∃ k t, Same J (T.K k) (T.u k) t t' ∧ g = T.fn k t t' := by
  unfold μ at h
  split_ifs at h with h'
  exact ⟨_, _, h'.choose_spec.choose_spec, (Option.some.inj h).symm⟩

theorem μ_none {t'} (h : T.μ t' = none) (k t) : ¬ Same J (T.K k) (T.u k) t t' := fun h' => by
  rw [μ_eq h'] at h; cases h

theorem cell_side {k : T.κ} {t : ST1.Flag (ST4.size (T.K k).index)} {a} (h : (T.K k).darts (.inl t) = .inl (.inl a))
    (p : Triangle) : spot (T.K k) t p ∈ capSide (T.K k) := by
  refine (P481.cells (T.K k) (T.hK k) (T.hK k).1).1 a ?_
  unfold dartCell
  rw [show (T.K k).darts.symm (.inl (.inl a)) = .inl t by rw [← h, Equiv.symm_apply_apply]]
  exact ⟨p, rfl⟩

theorem origin_eq {D : S08.Filling} {J : JoinedDisk D.1 D.2} {t : ST1.Flag (ST4.size J.index)} {a} (h : J.darts (.inl t) = .inl (.inl a)) :
    origin J a = spot J t (triangleCorner (if t.2 then 2 else 0)) := by
  unfold origin
  rw [show J.darts.symm (.inl (.inl a)) = .inl t by rw [← h, Equiv.symm_apply_apply]]; rfl

/-- The corner values of a matched flag. -/
theorem fn_corner {k : T.κ} {t t'} (h : Same J (T.K k) (T.u k) t t') :
    T.fn k t t' (triangleCorner 0) = w0 T.M T.V t' ∧ T.fn k t t' (triangleCorner 2) = w2 T.M T.V t' := by
  have e1 : T.V (.inl t') = T.Φ k (spot (T.K k) t (triangleCorner (if t.2 then 2 else 0))) := by
    obtain ⟨a, h1, h2⟩ := h
    unfold V
    rw [h2, ← origin_eq h1]; exact T.val k a
  have e2 : T.V (.inl (across T.M.1.val 1 t')) = T.Φ k (spot (T.K k) t (triangleCorner (if t.2 then 0 else 2))) := by
    have h' := h.link T.hJ (T.hK k) (T.emb k)
    obtain ⟨a, h1, h2⟩ := h'
    unfold V
    rw [h2]
    change T.f (T.u k a) = _
    rw [T.val, origin_eq h1, link_bit]
    unfold spot
    rw [spot_across _ t (by rw [bary_corner]; cases t.2 <;> simp)]
    cases t.2 <;> rfl
  unfold fn w0 w2
  rw [(same_corner t t').1, (same_corner t t').2]
  cases hb : t.2 <;> cases hb' : t'.2 <;> simp [e1, e2, hb]

variable (T) in
def skin : Skin T.M where
  v0 := w0 T.M T.V
  v2 := w2 T.M T.V
  a01 := w0_link
  a02 := w0_two T.tvf
  a21 := w2_link
  a20 := w2_zero T.tvf
  μ := T.μ
  m1 := by
    intro t' g hg
    obtain ⟨k, t, h, rfl⟩ := of_μ hg
    refine ⟨_, μ_eq (h.link T.hJ (T.hK k) (T.emb k)), fun p hp => ?_⟩
    unfold fn spot
    rw [samePoint_congr (s := t) (s' := t') (by rw [link_bit, link_bit]; simp),
      spot_across _ t (by rw [same_bary_one]; exact hp)]
  ms := by
    intro t' g hg
    obtain ⟨k, t, h, rfl⟩ := of_μ hg
    obtain ⟨h1, h2, -⟩ := h.tri T.hJ (T.hK k) (T.emb k)
    refine ⟨_, μ_eq h1, fun p hp => ?_⟩
    unfold fn spot
    rw [samePoint_congr (s := t) (s' := t') (by rw [P489.seam_bit, P489.seam_bit]; simp), seam_eq,
      spot_across _ t (by rw [(same_bary h2 p).1]; exact hp)]
  mb := by
    intro t' g g' hg hg' p hp
    obtain ⟨k, t, h, rfl⟩ := of_μ hg
    obtain ⟨k', t₂, h', rfl⟩ := of_μ hg'
    obtain ⟨b, b', e, -⟩ := h.base T.hJ (T.hK k) (T.hK k') (T.emb k) (T.emb k') h'
    obtain rfl := T.disj _ _ _ _ e
    have h2 := (h.tri T.hJ (T.hK _) (T.emb _)).2.1
    rw [h.base_eq T.hJ (T.hK _) (T.emb _) h']
    unfold fn spot
    rw [samePoint_congr (s := t) (s' := t') (by rw [base_bit, base_bit]; simp), base,
      spot_across _ t (by rw [(same_bary h2 p).2]; exact hp)]
  c0 := by
    intro t' g hg
    obtain ⟨k, t, h, rfl⟩ := of_μ hg
    exact (fn_corner h).1
  c2 := by
    intro t' g hg
    obtain ⟨k, t, h, rfl⟩ := of_μ hg
    exact (fn_corner h).2

variable (T) in
def c : Cap J → ℂ := T.skin.c

theorem c_origin (a : DiskDart D.2) : T.c (origin J a) = T.f a := by
  unfold c origin
  rw [skin_origin T.tvf T.skin rfl rfl]
  unfold V
  rw [Equiv.apply_symm_apply]; rfl

theorem c_same {k : T.κ} {t t'} (h : Same J (T.K k) (T.u k) t t') (p : Triangle) :
    T.c (spot J t' p) = T.fn k t t' p := T.skin.c_matched (μ_eq h) p

theorem fn_continuous {k : T.κ} {t t'} (h : Same J (T.K k) (T.u k) t t') : Continuous (T.fn k t t') := by
  obtain ⟨a, h1, -⟩ := h
  exact (T.cont k).comp_continuous ((spot_continuous _ t).comp (same_continuous t t')) fun p => cell_side h1 _

theorem fn_ball {k : T.κ} {t t'} (h : Same J (T.K k) (T.u k) t t') (p : Triangle) :
    T.fn k t t' p ∈ Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨a, h1, -⟩ := h
  exact T.ball k (cell_side h1 _)

theorem V_ball (s : TutteSide T.M) : T.V s ∈ Metric.closedBall (0 : ℂ) 1 := by
  unfold V
  rcases J.darts s with (a | a) | ⟨i, _ | _⟩
  · exact T.fball a
  · exact Fin.elim0 a
  · simp [capV]
  · exact T.fball _

theorem c_ball (x : Cap J) : T.c x ∈ Metric.closedBall (0 : ℂ) 1 := by
  refine T.skin.c_ball (fun t => ?_) (fun t => ?_) (fun t g hg p => ?_) x
  · change w0 T.M T.V t ∈ _
    unfold w0; split_ifs <;> exact V_ball _
  · change w2 T.M T.V t ∈ _
    unfold w2; split_ifs <;> exact V_ball _
  · obtain ⟨k, t', h, rfl⟩ := of_μ hg
    exact fn_ball h p

end Kit
end CriticalFK.P489
