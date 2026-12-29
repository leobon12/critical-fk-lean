import CriticalFK.P2148Fits
import CriticalFK.P2153Defs

/-! P2176, part 2 (deterministic, one tour): on which side of a ring a part works. `Shape v Q c`: the part Q works on the caller c and shows the cells which c loses at some times. If a point of the rim of a ring lies in
Q, then the ring is above c exactly if Q works on its inner side (`roof_eq`, `slice_side`, `central_side`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2176
open K13 (Visit)
open P1832 P1855 P2082 P1548 P2148 P2153
open P598 (BornAt nodeAt)

/-- An address which bounds a ring: a root or a positive child. -/
def Mark (v : I01.SurfaceInput) (h : S12.Address) : Prop := h = [0] ∨ P1823.SignAt v.1 h

section Roof
variable {v : I01.SurfaceInput} {a c h : S12.Address}

theorem roof_prefix : roof v a <+: a := List.take_prefix _ _

theorem roof_spec : roof v a = [] ∨ Mark v (roof v a) := by
  have := Nat.findGreatest_spec (P := fun n => n = 0 ∨ a.take n = [0] ∨ P1823.SignAt v.1 (a.take n)) (Nat.zero_le a.length) (.inl rfl)
  rcases this with k | k
  · left; unfold roof; rw [k]; rfl
  · exact .inr k

theorem roof_max (hm : Mark v h) (h1 : h <+: a) : h <+: roof v a := by
  have e : a.take h.length = h := (List.prefix_iff_eq_take.1 h1).symm
  have := Nat.le_findGreatest (P := fun n => n = 0 ∨ a.take n = [0] ∨ P1823.SignAt v.1 (a.take n)) h1.length_le (.inr (by rw [e]; exact hm))
  unfold roof
  rw [List.prefix_iff_eq_take, List.take_take, min_eq_left this, e]

/-- **Two callers have one roof** if and only if the same rings are above them. -/
theorem roof_iff : roof v a = roof v c ↔ ∀ h, h ≠ [] → Mark v h → (h <+: a ↔ h <+: c) := by
  constructor
  · intro e h _ hm
    exact ⟨fun k => (e ▸ roof_max hm k).trans roof_prefix, fun k => (e.symm ▸ roof_max hm k).trans roof_prefix⟩
  · intro H
    have key : ∀ {a c : S12.Address}, (∀ h, h ≠ [] → Mark v h → (h <+: a → h <+: c)) → roof v a <+: roof v c := fun {a c} H => by
      by_cases k : roof v a = []
      · rw [k]; exact List.nil_prefix
      · have hm := (roof_spec (v := v) (a := a)).resolve_left k
        exact roof_max hm (H _ k hm roof_prefix)
    have p := key fun h h0 hm => (H h h0 hm).1
    have q := key fun h h0 hm => (H h h0 hm).2
    exact p.eq_of_length (le_antisymm p.length_le q.length_le)
end Roof

/-- Q works on c, and shows the cells which c loses at the times in T. -/
structure Shape (v : I01.SurfaceInput) (Q : Part) (c : S12.Address) : Prop where
  home : Q.home = some c
  ex : ∃ T : Set ℝ≥0, (∀ σ ∈ T, WorksAt v Q c σ) ∧ bulk v Q = closure (⋃ i ∈ {i | ∃ k, ∃ σ ∈ T, BornAt v c i k σ}, K13.core v (P598.kid c i))

variable {r : Full} {V : S12.Address → Visit} {a c g h : S12.Address} {i : ℕ} {P Q : Part} {x : Sph}

theorem mark_iff (g : Good (tt r) V) : Mark r.1.1 h ↔ (V h).positive = true := by
  obtain ⟨p, h1, h2⟩ := kid_positive g h
  have e : P1823.SignAt r.1.1.1 h ↔ (V h).positive = true := by
    unfold P1823.SignAt
    unfold P598.nodeAt at h1
    cases e : r.1.1.1 h with
    | inl u => rw [e] at h1; cases h1
    | inr q => rw [e] at h1; cases h1; rw [← h2]; rfl
  unfold Mark
  rw [e, or_iff_right_iff_imp]
  rintro rfl
  exact g.tour.tour.red.positive

theorem core_closed (G : Good (tt r) V) : IsClosed (K13.core r.1.1 h) := by
  rw [show K13.core r.1.1 h = closure (cell (tt r) (V h)) from G.core h]; exact isClosed_closure

theorem kid_core (G : Good (tt r) V) (hc : h ≠ []) (hh : h <+: c) (i : ℕ) : K13.core (tt r).1 (P598.kid c i) ⊆ K13.core (tt r).1 h := by
  have hc0 : c ≠ [] := fun k => hc (List.prefix_nil.1 (k ▸ hh))
  have hk : h <+: P598.kid c i := hh.trans (by rw [show P598.kid c i = c ++ [i] from kid_of hc0 i]; exact List.prefix_append _ _)
  exact core_below G hc hk

theorem Shape.within (hQ : Shape r.1.1 Q c) {X : Set Sph} (hX : IsClosed X) (hs : ∀ i, K13.core r.1.1 (P598.kid c i) ⊆ X) : bulk r.1.1 Q ⊆ X := by
  obtain ⟨T, h1, e⟩ := hQ.ex
  rw [e]
  exact closure_minimal (iUnion₂_subset fun i _ => hs i) hX

theorem Shape.sub (G : Good (tt r) V) (hQ : Shape r.1.1 Q c) (hc : h ≠ []) (hh : h <+: c) : bulk r.1.1 Q ⊆ K13.core r.1.1 h :=
  hQ.within (core_closed G) (kid_core G hc hh)

/-- **A part never enters a cell which is not above its caller**, unless it cuts off a child in which the cell lies. -/
theorem Shape.miss (G : Good (tt r) V) (hQ : Shape r.1.1 Q c) (h0 : h ≠ []) (hh : ¬ h <+: c) (hw : ∀ j k σ, P598.kid c j <+: h → BornAt r.1.1 c j k σ → ¬ WorksAt r.1.1 Q c σ) :
    Disjoint (bulk r.1.1 Q) (cell (tt r) (V h)) := by
  obtain ⟨T, h1, e⟩ := hQ.ex
  have o := G.nest.opens h
  rw [e]
  refine Disjoint.closure_left ?_ o
  refine disjoint_iUnion₂_left.2 ?_
  rintro i ⟨k, σ, hσ, hb⟩
  rw [show K13.core r.1.1 (P598.kid c i) = _ from G.core _]
  refine Disjoint.closure_left ?_ o
  by_contra hn
  obtain ⟨y, y1, y2⟩ := not_disjoint_iff_nonempty_inter.1 hn
  by_cases hk : h <+: P598.kid c i
  · rcases prefix_kid h0 hk with e | e
    · exact hw i k σ (e ▸ List.prefix_refl _) hb (h1 σ hσ)
    · exact hh e
  · by_cases ho : Over (P598.kid c i) h
    · obtain ⟨j, hj⟩ := ho
      exact hw i k σ (prefix_up (kid_ne c i).1 hj) hb (h1 σ hσ)
    · exact hk ((inside G h0 ⟨y, y1, by rw [show K13.core r.1.1 h = _ from G.core h]; exact subset_closure y2⟩ ho).resolve_right fun k => (kid_ne c i).1 k.2)

/-- The premise of `miss` for a part P behind h. -/
theorem no_work (hA : Apart r.1.1 P Q) (hP : P.home = some a) (hh : h <+: a) {j : ℕ} {k : Fin 2} {σ : ℝ≥0} (hj : P598.kid c j <+: h) (hb : BornAt r.1.1 c j k σ) : ¬ WorksAt r.1.1 Q c σ := fun hw => by
  obtain ⟨d, rfl⟩ := hj.trans hh
  refine hA.2.1 _ _ hw (.inr (.inr ⟨j, k, _, d, hb, hP, ?_⟩))
  unfold P598.below'; rw [ite_eq_right (show ¬ P598.kid c j = [] from (kid_ne c j).1)]

theorem apart_symm {v : I01.SurfaceInput} (h : Apart v P Q) : Apart v Q P :=
  ⟨h.2.1, h.1, fun a i e k => h.2.2.1 a i k e, fun b e f e' f' k k' => (h.2.2.2 b e' f' e f k' k).symm⟩

theorem mem_loop (G : Good (tt r) V) (hp : (V h).positive = true) (h1 : x ∈ K13.core r.1.1 h) (h2 : x ∉ cell (tt r) (V h)) : x ∈ loop (tt r) (V h) := by
  rw [← loop_frontier G hp]
  rw [← core_inside G hp] at h2
  exact ⟨subset_closure h1, h2⟩

theorem off_cell (G : Good (tt r) V) (hp : (V h).positive = true) (h1 : x ∈ loop (tt r) (V h)) : x ∉ cell (tt r) (V h) := by
  rw [← loop_frontier G hp] at h1
  rw [← core_inside G hp]; exact h1.2

theorem cell_sub (G : Good (tt r) V) (hg : (V g).positive = true) (g0 : g ≠ []) (hh : g <+: h) : cell (tt r) (V h) ⊆ cell (tt r) (V g) := by
  rw [← core_inside G hg]
  refine interior_maximal (Subset.trans ?_ (core_below G g0 hh)) (G.nest.opens h)
  rw [show K13.core (tt r).1 h = _ from G.core h]; exact subset_closure

/-- **A common point of two passages with different roofs** lies on the rim of a ring which is above one of them only. -/
theorem split (G : Good (tt r) V) (hP : Shape r.1.1 P a) (hQ : Shape r.1.1 Q c) (hA : Apart r.1.1 P Q) (h1 : x ∈ bulk r.1.1 P) (h2 : x ∈ bulk r.1.1 Q) (h0 : h ≠ []) (hm : Mark r.1.1 h) (hh : ¬ (h <+: a ↔ h <+: c)) :
    (V h).positive = true ∧ x ∈ loop (tt r) (V h) := by
  have hp := (mark_iff G).1 hm
  refine ⟨hp, ?_⟩
  by_cases k : h <+: a
  · have k' : ¬ h <+: c := fun k' => hh (iff_of_true k k')
    exact mem_loop G hp (hP.sub G h0 k h1) (disjoint_left.1 (hQ.miss G h0 k' fun _ _ _ hj hb => no_work hA hP.home k hj hb) h2)
  · have k' : h <+: c := by by_contra k'; exact hh (iff_of_false k k')
    exact mem_loop G hp (hQ.sub G h0 k' h2) (disjoint_left.1 (hP.miss G h0 k fun _ _ _ hj hb => no_work (apart_symm hA) hQ.home k' hj hb) h1)

/-- **Slices.** The part Q touches the ring of the child i of a. It works outside if and only if a and the caller of Q have one roof, and inside if and only if this ring is the roof. -/
theorem slice_side (G : Good (tt r) V) (hp : (V (P598.kid a i)).positive = true) (hP : P.home = some a) (hQ : Shape r.1.1 Q c) (hA : Apart r.1.1 P Q) (h1 : x ∈ loop (tt r) (V (P598.kid a i))) (h2 : x ∈ bulk r.1.1 Q) :
    (roof r.1.1 a = roof r.1.1 c ↔ ¬ P598.kid a i <+: c) ∧ (P598.kid a i = roof r.1.1 c ↔ P598.kid a i <+: c) := by
  set g := P598.kid a i with hg
  have g0 : g ≠ [] := (kid_ne a i).1
  have gm : Mark r.1.1 g := (mark_iff G).2 hp
  have up : ∀ {h : S12.Address}, h ≠ [] → h <+: a → h <+: g := fun {h} h0 k => k.trans (by
    rw [hg, show P598.kid a i = a ++ [i] from kid_of (fun e => h0 (List.prefix_nil.1 (e ▸ k))) i]; exact List.prefix_append _ _)
  have one : ∀ {h : S12.Address}, h ≠ [] → Mark r.1.1 h → x ∈ K13.core r.1.1 h → x ∉ cell (tt r) (V h) → g = h := fun {h} h0 hm k1 k2 =>
    touch_one G hp ((mark_iff G).1 hm) h1 (mem_loop G ((mark_iff G).1 hm) k1 k2) (iff_of_false g0 h0)
  refine ⟨⟨fun e k => ?_, fun k => roof_iff.2 fun h h0 hm => ⟨fun q => ?_, fun q => ?_⟩⟩, fun e => e ▸ roof_prefix, fun k => ?_⟩
  · exact kid_long (a := a) (i := i) (b := roof r.1.1 a) (e ▸ roof_max gm k) roof_prefix
  · by_contra q'
    have := one h0 hm (core_below G h0 (up h0 q) (loop_core G hp h1)) (disjoint_left.1 (hQ.miss G h0 q' fun _ _ _ hj hb => no_work hA hP q hj hb) h2)
    subst this
    exact kid_long (List.prefix_refl _) q
  · by_contra q'
    refine k (one h0 hm (hQ.sub G h0 q h2) (fun k2 => ?_) ▸ q)
    have k3 := loop_core G hp h1
    rw [show K13.core (tt r).1 g = _ from G.core g] at k3
    obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 k3 _ (G.nest.opens h) k2
    rcases inside G h0 ⟨z, z2, by rw [show K13.core (tt r).1 h = _ from G.core h]; exact subset_closure z1⟩ (fun ⟨j, hj⟩ => k ((prefix_up g0 hj).trans q)) with e | e
    · rcases prefix_kid h0 e with e | e
      · exact k (by rw [hg, ← e]; exact q)
      · exact q' e
    · exact g0 e.2
  · have l := roof_max gm k
    by_contra hn
    have r0 : roof r.1.1 c ≠ [] := fun e => g0 (List.prefix_nil.1 (e ▸ l))
    have hm := (roof_spec (v := r.1.1) (a := c)).resolve_left r0
    exact hn (one r0 hm (hQ.sub G r0 roof_prefix h2) fun k2 => off_cell G hp h1 (cell_sub G hp g0 l k2))

/-- **The central ring.** -/
theorem central_side (G : Good (tt r) V) (hQ : Shape r.1.1 Q c) (h1 : x ∈ loop (tt r) (V [])) (h2 : x ∈ bulk r.1.1 Q) :
    ([] = roof r.1.1 c ↔ ¬ [0] <+: c) ∧ ([0] = roof r.1.1 c ↔ [0] <+: c) := by
  have m0 : Mark r.1.1 [0] := .inl rfl
  have p0 := (mark_iff G).1 m0
  have pn := G.tour.tour.blue.positive
  have hc : x ∈ centreOf (tt r) := root_loop G (.inl rfl) ▸ h1
  have h3 : x ∈ loop (tt r) (V [0]) := by rw [root_loop G (.inr rfl)]; exact hc
  -- the roof is a root
  have key : roof r.1.1 c = [] ∨ roof r.1.1 c = [0] := by
    by_contra hn
    rw [not_or] at hn
    have hm := (roof_spec (v := r.1.1) (a := c)).resolve_left hn.1
    have hp := (mark_iff G).1 hm
    refine disjoint_left.1 (far_loop G hp hn.1 hn.2) hc (mem_loop G hp (hQ.sub G hn.1 roof_prefix h2) fun k => ?_)
    generalize roof r.1.1 c = d at hn k
    match d, hn with
    | 0 :: t, _ => exact off_cell G p0 h3 (cell_sub G p0 (by simp) ⟨t, rfl⟩ k)
    | (n + 1) :: t, _ =>
      refine off_cell G pn h1 ?_
      have e : cell (tt r) (V ((n + 1) :: t)) ⊆ closure (cell (tt r) (V [])) :=
        (cell_below G.nest (a := [n + 1]) (by simp) t).trans (closure_minimal (G.nest.sub [] n) isClosed_closure)
      rw [← core_inside G pn]
      exact interior_maximal (by rw [show K13.core (tt r).1 [] = _ from G.core []]; exact e) (G.nest.opens _) k
  have ne : ([] : S12.Address) ≠ [0] := by simp
  constructor
  · refine ⟨fun e k => ne (List.prefix_nil.1 (e ▸ roof_max (h := [0]) m0 k)).symm, fun k => ?_⟩
    rcases key with e | e
    · exact e.symm
    · exact absurd (e ▸ roof_prefix) k
  · refine ⟨fun e => e ▸ roof_prefix, fun k => ?_⟩
    rcases key with e | e
    · exact absurd (List.prefix_nil.1 (e ▸ roof_max (h := [0]) m0 k)) (Ne.symm ne)
    · exact e.symm

end CriticalFK.P2176
