import CriticalFK.P1492Edge
import CriticalFK.P1492Quiet

/-! P1492: the classes of the edges give a `Match` of the two maps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- The side of a flag on the base of its triangle. -/
def bi (M : ST1.Decorated n) (t : Flag n) : Fin 3 := if P84.Occ M t then 2 else 0

/-- The flags outside of a disk with one triangle on every slot. -/
structure CapGeo (D : EmbeddedDisk M) : Prop where
  cell : ∀ t, .inl t ∉ range D.dart → ∀ p, flagInclusion M.1.val t p ∈ D.cell → barycentric p (bi M t) = 0
  link : ∀ t, .inl t ∉ range D.dart → ∃ i < D.filling.1, sd D i = some (bs M t) ∧
    sd D (if t.2 = !D.blue then (i+1) % D.filling.1 else (i + D.filling.1 - 1) % D.filling.1) = some (bs M (across M.1.val 1 t))

section Basic
theorem bi_ne (t : Flag n) : bi M t ≠ 1 := by unfold bi; split <;> decide

theorem seam_eq {t : Flag n} {i : Fin 3} (h1 : i ≠ 1) (h2 : i ≠ bi M t) : across M.1.val i t = seam M t := by
  unfold seam bi P84.Occ at *
  split at h2 <;> rename_i h <;> fin_cases i <;> simp_all

theorem other_eq (t : Flag n) : bs M (across M.1.val (bi M t) t) = tutteFlip M (bs M t) := by
  refine (congrArg (bs M) ?_).trans (P70.tutteFlip_triangleOf M t).symm
  unfold bi P70.otherSeam P84.Occ; rfl

theorem bit_other {t : Flag n} {i : Fin 3} (h : i ≠ 1) : (across M.1.val i t).2 = !t.2 := by
  fin_cases i <;> simp_all [across]

theorem same_tri {t u : Flag n} (h : bs M t = bs M u) : u = t ∨ u = seam M t := by
  rcases P874.triangle_flags (Sum.inr.inj h) with h | h
  · exact .inl h
  · exact .inr h

theorem tri_bit {t u : Flag n} (h : bs M t = bs M u) (hb : t.2 = u.2) : t = u := by
  rcases same_tri h with h | rfl
  · exact h.symm
  · rw [P70.seam_bit] at hb; cases h : t.2 <;> simp [h] at hb

theorem occ_seam (t : Flag n) : P84.Occ M (seam M t) ↔ P84.Occ M t := by
  have h1 := P84.base_color M t
  have h2 := P84.base_color M (seam M t)
  rw [P70.triangleOf_seam, h1, decide_eq_decide] at h2
  exact h2.symm

theorem bi_seam (t : Flag n) : bi M (seam M t) = bi M t := by unfold bi; simp only [occ_seam]

theorem sim_seam {t : Flag n} {t' : Flag n'} (h : Sim M M' t t') : Sim M M' (seam M t) (seam M' t') :=
  ⟨by rw [P70.seam_bit, P70.seam_bit, h.1], by rw [occ_seam, occ_seam, h.2]⟩

theorem bi_sim {t : Flag n} {t' : Flag n'} (h : Sim M M' t t') : bi M t = bi M' t' := by
  unfold bi; simp only [h.2]

theorem on_base {t : Flag n} {p : Triangle} (h : barycentric p (bi M t) = 0) : flagInclusion M.1.val t p ∈ tutteSideTrace M (bs M t) := by
  rw [base_sides]; exact .inl ⟨p, h, rfl⟩
end Basic

/-- What the classes satisfy: enough for `Match`. -/
structure Fit (D : EmbeddedDisk M) (D' : EmbeddedDisk M') (near far : Set (FlagSphere M.1.val))
    (rel : Flag n → Flag n' → Prop) (gap out : Flag n' → Prop) : Prop where
  right : ∀ {u u' w'}, rel u u' → rel u w' → u' = w'
  left : ∀ {u w u'}, rel u u' → rel w u' → u = w
  sim : ∀ {u u'}, rel u u' → Sim M M' u u'
  seam : ∀ {u u'}, rel u u' → rel (S03.seam M u) (S03.seam M' u')
  gapS : ∀ {u'}, gap u' → gap (S03.seam M' u')
  outS : ∀ {u'}, out u' → out (S03.seam M' u')
  gapL : ∀ {u'}, gap u' → gap (across M'.1.val 1 u')
  outL : ∀ {u'}, out u' → ¬ gap (across M'.1.val 1 u')
  cases : ∀ u', gap u' ∨ out u' ∨ ∃ u, rel u u'
  relGap : ∀ {u u'}, rel u u' → ¬ gap u'
  relOut : ∀ {u u'}, rel u u' → ¬ out u'
  gapOut : ∀ {u'}, gap u' → ¬ out u'
  first : ∀ u, range (flagInclusion M.1.val u) ∩ D.cell ⊆ near ∨
    range (flagInclusion M.1.val u) ∩ D.cell ⊆ far ∨ ∃ u', rel u u'
  cell : ∀ {u u'}, rel u u' → ∀ p, flagInclusion M.1.val u p ∈ D.cell ↔ flagInclusion M'.1.val u' p ∈ D'.cell
  flags : ∀ {u u'}, rel u u' → u ∈ D.flags → u' ∈ D'.flags
  link : ∀ {u u' p}, rel u u' → barycentric p 1 = 0 → flagInclusion M'.1.val u' p ∈ D'.cell →
    rel (across M.1.val 1 u) (across M'.1.val 1 u') ∨
    (flagInclusion M.1.val u p ∈ far ∧ ¬ gap (across M'.1.val 1 u') ∧ ∀ w, ¬ rel w (across M'.1.val 1 u'))
  edge : ∀ u', Two.EdgeOK near far rel gap out (bs M' u')

namespace Fit
variable {D : EmbeddedDisk M} {D' : EmbeddedDisk M'} {near far : Set (FlagSphere M.1.val)}
  {rel : Flag n → Flag n' → Prop} {gap out : Flag n' → Prop} (F : Fit D D' near far rel gap out)
include F

theorem pick {s} {u' : Flag n'} (h : TR rel s (bs M' u')) : ∃ u, rel u u' ∧ bs M u = s := by
  obtain ⟨t, t', h1, rfl, h2⟩ := h
  rcases same_tri h2 with rfl | rfl
  · exact ⟨t, h1, rfl⟩
  · exact ⟨_, F.seam h1, congrArg Sum.inr (P70.triangleOf_seam M t)⟩

omit F in
theorem pickS {G : Flag n' → Prop} (hG : ∀ {u'}, G u' → G (S03.seam M' u')) {u' : Flag n'} (h : ∃ t', bs M' t' = bs M' u' ∧ G t') : G u' := by
  obtain ⟨t', h2, h1⟩ := h
  rcases same_tri h2 with rfl | rfl
  · exact h1
  · exact hG h1

/-- One class at a triangle excludes the other ones. -/
theorem cls {A : Set (FlagSphere M.1.val)} {G : Flag n' → Prop} (hG : ∀ {u'}, G u' → G (S03.seam M' u')) (hr : ∀ {u u'}, rel u u' → ¬ G u')
    {u' : Flag n'} (h : Cls A rel G (bs M' u')) : (G u' ∧ ∀ u, ¬ rel u u') ∨ ∃ u, rel u u' ∧ tutteSideTrace M (bs M u) ⊆ A := by
  rcases h with h | ⟨s, h, h1⟩
  · have := pickS (G := G) hG h
    exact .inl ⟨this, fun u hu => hr hu this⟩
  · obtain ⟨u, h2, rfl⟩ := F.pick h
    exact .inr ⟨u, h2, h1⟩

theorem step {u u' p i} (h : rel u u') (hp : barycentric p i = 0) (hc : flagInclusion M'.1.val u' p ∈ D'.cell) :
    rel (across M.1.val i u) (across M'.1.val i u') ∨
    (flagInclusion M.1.val u p ∈ near ∧ ¬ out (across M'.1.val i u') ∧
      ∀ w, rel w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ near) ∨
    (flagInclusion M.1.val u p ∈ far ∧ ¬ gap (across M'.1.val i u') ∧
      ∀ w, rel w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ far) := by
  have hb := bi_sim (F.sim h)
  by_cases h1 : i = 1
  · subst h1
    rcases F.link h hp hc with h2 | h2
    · exact .inl h2
    · exact .inr (.inr ⟨h2.1, h2.2.1, fun w hw => (h2.2.2 w hw).elim⟩)
  by_cases h2 : i = bi M u
  swap
  · rw [seam_eq h1 h2, seam_eq h1 (hb ▸ h2)]; exact .inl (F.seam h)
  subst h2
  have hbi : ∀ w, rel w (across M'.1.val (bi M u) u') → bi M w = bi M u := fun w hw => by
    rw [bi_sim (F.sim hw), hb]
    have : P84.Occ M' (across M'.1.val (bi M' u') u') ↔ P84.Occ M' u' := by
      rcases P84.side_cases M' u' (bi M' u') with h | h | h
      · exact (bi_ne _ h).elim
      · exact h.2
      · exact h.2.1
    unfold bi at this ⊢; simp only [this]
  have hfl : bs M' (across M'.1.val (bi M u) u') = tutteFlip M' (bs M' u') := by rw [hb]; exact other_eq u'
  have key : ∀ {A : Set (FlagSphere M.1.val)} {G : Flag n' → Prop}, (∀ {u'}, G u' → G (S03.seam M' u')) → (∀ {u u'}, rel u u' → ¬ G u') →
      Cls A rel G (bs M' u') → Cls A rel G (tutteFlip M' (bs M' u')) → flagInclusion M.1.val u p ∈ A ∧
        (G (across M'.1.val (bi M u) u') ∨ ∃ w, rel w (across M'.1.val (bi M u) u')) ∧
        ∀ w, rel w (across M'.1.val (bi M u) u') → flagInclusion M.1.val w p ∈ A := by
    intro A G hG hr c1 c2
    rw [← hfl] at c2
    refine ⟨?_, ?_, fun w hw => ?_⟩
    · rcases F.cls (G := G) hG hr c1 with ⟨-, c1⟩ | ⟨v, hv, c1⟩
      · exact (c1 u h).elim
      · cases F.left h hv; exact c1 (on_base hp)
    · rcases F.cls (G := G) hG hr c2 with ⟨c2, -⟩ | ⟨v, hv, -⟩
      exacts [.inl c2, .inr ⟨v, hv⟩]
    · rcases F.cls (G := G) hG hr c2 with ⟨-, c2⟩ | ⟨v, hv, c2⟩
      · exact (c2 w hw).elim
      · cases F.left hw hv; exact c2 (on_base (by rw [hbi w hw]; exact hp))
  rcases F.edge u' with ⟨s, h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    obtain ⟨v, hv, rfl⟩ := F.pick h3
    cases F.left h hv
    rw [← hfl] at h4
    obtain ⟨x, hx, h5⟩ := F.pick h4
    have : x = across M.1.val (bi M u) u := by
      refine tri_bit (h5.trans (other_eq u).symm) ?_
      rw [(F.sim hx).1, bit_other h1, bit_other h1, (F.sim h).1]
    exact this ▸ hx
  · obtain ⟨k1, k2, k3⟩ := key (A := near) (G := gap) F.gapS F.relGap h3 h4
    exact .inr (.inl ⟨k1, fun ho => k2.elim (fun k => F.gapOut k ho) fun ⟨w, k⟩ => F.relOut k ho, k3⟩)
  · obtain ⟨k1, k2, k3⟩ := key (A := far) (G := out) F.outS F.relOut h3 h4
    exact .inr (.inr ⟨k1, fun ho => k2.elim (fun k => F.gapOut ho k) fun ⟨w, k⟩ => F.relGap k ho, k3⟩)

theorem gap_out {u' : Flag n'} {i : Fin 3} (h : gap u') : ¬ out (across M'.1.val i u') := by
  intro h2
  by_cases h1 : i = 1
  · subst h1; exact F.gapOut (F.gapL h) h2
  by_cases h3 : i = bi M' u'
  swap
  · rw [seam_eq h1 h3] at h2; exact F.gapOut (F.gapS h) h2
  subst h3
  have hfl := other_eq (M := M') u'
  rcases F.edge u' with ⟨s, h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨v, hv, -⟩ := F.pick h3; exact F.relGap hv h
  · rw [← hfl] at h4
    rcases F.cls (G := gap) F.gapS F.relGap h4 with ⟨h5, -⟩ | ⟨v, hv, -⟩
    exacts [F.gapOut h5 h2, F.relOut hv h2]
  · rcases F.cls (G := out) F.outS F.relOut h3 with ⟨h5, -⟩ | ⟨v, hv, -⟩
    exacts [F.gapOut h h5, F.relGap hv h]

theorem toMatch : Match D D' near far rel gap out where
  right := F.right
  left := F.left
  bit h := (F.sim h).1
  cases := F.cases
  relGap := F.relGap
  relOut := F.relOut
  gapOut := F.gapOut
  first := F.first
  cell := F.cell
  flags := F.flags
  step := F.step
  stepGap := by
    intro u' p i h hp hc
    refine ⟨F.gap_out h, fun w hw => ?_⟩
    have hc' : flagInclusion M'.1.val (across M'.1.val i u') p ∈ D'.cell := mem_of_eq_of_mem (glue_eq M' u' i hp) hc
    rcases F.step hw hp hc' with h1 | h1 | h1
    · rw [P70.across_involutive] at h1; exact (F.relGap h1 h).elim
    · exact h1.1
    · rw [P70.across_involutive] at h1; exact (h1.2.1 h).elim
  stepOut := by
    intro u' p i h hp hc
    refine ⟨fun hg => F.gap_out (i := i) hg (by rwa [P70.across_involutive]), fun w hw => ?_⟩
    have hc' : flagInclusion M'.1.val (across M'.1.val i u') p ∈ D'.cell := mem_of_eq_of_mem (glue_eq M' u' i hp) hc
    rcases F.step hw hp hc' with h1 | h1 | h1
    · rw [P70.across_involutive] at h1; exact (F.relOut h1 h).elim
    · rw [P70.across_involutive] at h1; exact (h1.2.1 h).elim
    · exact h1.1

end Fit

end CriticalFK.P1492
