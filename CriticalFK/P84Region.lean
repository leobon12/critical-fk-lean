import CriticalFK.P84Labels
import CriticalFK.P84Triangle
import CriticalFK.P70FlagHausdorff

/-! The two open sides of one loop on the flag sphere. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P84
open ST1 S03

variable {n : ℕ+} {M : Decorated n} {L : Interface M.1.val M.2} {A B bl : Flag n → Prop}

def BlueP (M : Decorated n) (u : Flag n) (p : Triangle) : Prop :=
  if Occ M u then p.val.2 < 1/3 else p.val.1 + p.val.2 < 1/3
def RedP (M : Decorated n) (u : Flag n) (p : Triangle) : Prop :=
  if Occ M u then 1/3 < p.val.2 else 1/3 < p.val.1 + p.val.2

def InBlue (M : Decorated n) (L : Interface M.1.val M.2) (A : Flag n → Prop)
    (x : Flag n × Triangle) : Prop := A x.1 ∨ (comp M x.1 = L ∧ BlueP M x.1 x.2)
def InRed (M : Decorated n) (L : Interface M.1.val M.2) (B : Flag n → Prop)
    (x : Flag n × Triangle) : Prop := B x.1 ∨ (comp M x.1 = L ∧ RedP M x.1 x.2)

theorem comp_one (M : Decorated n) (u : Flag n) : comp M (across M.1.val 1 u) = comp M u :=
  SimpleGraph.ConnectedComponent.sound
    (SimpleGraph.Adj.reachable ⟨P70.across_ne _ _ _, Or.inr (Or.inl rfl)⟩)

theorem occ_across_zero (M : Decorated n) (u : Flag n) : Occ M (across M.1.val 0 u) ↔ Occ M u := by
  simp [Occ, P70.across_zero, P70.edgeFlip_apply]
theorem occ_across_two (M : Decorated n) (u : Flag n) : Occ M (across M.1.val 2 u) ↔ Occ M u :=
  Iff.rfl

theorem bary_zero (p : Triangle) : barycentric p 0 = 1 - p.val.1 - p.val.2 := rfl
theorem bary_one (p : Triangle) : barycentric p 1 = p.val.1 := rfl
theorem bary_two (p : Triangle) : barycentric p 2 = p.val.2 := rfl

/-- Crossing a side of a flag, sorted by its role. -/
theorem side_cases (M : Decorated n) (u : Flag n) (i : Fin 3) :
    i = 1 ∨ across M.1.val i u = seam M u ∧ (Occ M (across M.1.val i u) ↔ Occ M u) ∨
      across M.1.val i u = P70.otherSeam M u ∧ (Occ M (across M.1.val i u) ↔ Occ M u) ∧
        ((Occ M u ∧ i = 2) ∨ (¬ Occ M u ∧ i = 0)) := by
  by_cases h : u.1.1 ∈ M.2
  · fin_cases i
    · exact Or.inr (Or.inl ⟨by simp [seam, h], occ_across_zero M u⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨by simp [P70.otherSeam, h], occ_across_two M u, Or.inl ⟨h, rfl⟩⟩)
  · fin_cases i
    · exact Or.inr (Or.inr ⟨by simp [P70.otherSeam, h], occ_across_zero M u, Or.inr ⟨h, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨by simp [seam, h], occ_across_two M u⟩)

theorem blue_step (H : Sides M L A B bl) {u : Flag n} {p : Triangle} {i : Fin 3}
    (hp : barycentric p i = 0) (h : InBlue M L A (u, p)) : InBlue M L A (across M.1.val i u, p) := by
  rcases side_cases M u i with rfl | ⟨he, ho⟩ | ⟨he, ho, hi⟩
  · rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (H.a1 u h)
    · refine Or.inr ⟨(comp_one M u).trans h1, ?_⟩
      rw [bary_one] at hp
      have hv : ∀ v : Flag n, BlueP M v p ↔ p.val.2 < 1/3 := by
        intro v; unfold BlueP; split_ifs <;> simp [hp]
      exact (hv _).mpr ((hv _).mp h2)
  · rcases h with h | ⟨h1, h2⟩
    · left; change A (across M.1.val i u); rw [he]; exact H.aS u h
    · refine Or.inr ⟨?_, ?_⟩
      · change comp M (across M.1.val i u) = L
        rw [he]; exact (P70.seam_component M u).trans h1
      · unfold BlueP at h2 ⊢; simp only [ho]; exact h2
  · have hbl : bl u := by
      rcases h with h | ⟨h1, h2⟩
      · exact H.abl u h
      · refine (H.lbl u h1).mpr ?_
        by_contra hn
        rcases hi with ⟨h3, -⟩ | ⟨-, rfl⟩
        · exact hn h3
        · rw [bary_zero] at hp
          unfold BlueP at h2
          rw [ite_eq_right hn] at h2
          simp only at h2
          linarith
    have hbl' : bl (across M.1.val i u) := by rw [he]; exact (H.other u).mpr hbl
    rcases H.cover (across M.1.val i u) with h3 | h3 | h3
    · exact Or.inl h3
    · exact (H.bbl _ h3 hbl').elim
    · have h4 := (H.lbl _ h3).mp hbl'
      refine Or.inr ⟨h3, ?_⟩
      unfold BlueP
      rw [ite_eq_left h4]
      rcases hi with ⟨-, rfl⟩ | ⟨h5, -⟩
      · rw [bary_two] at hp; change p.val.2 < 1/3; rw [hp]; norm_num
      · exact (h5 (ho.mp h4)).elim

theorem red_step (H : Sides M L A B bl) {u : Flag n} {p : Triangle} {i : Fin 3}
    (hp : barycentric p i = 0) (h : InRed M L B (u, p)) : InRed M L B (across M.1.val i u, p) := by
  rcases side_cases M u i with rfl | ⟨he, ho⟩ | ⟨he, ho, hi⟩
  · rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (H.b1 u h)
    · refine Or.inr ⟨(comp_one M u).trans h1, ?_⟩
      rw [bary_one] at hp
      have hv : ∀ v : Flag n, RedP M v p ↔ 1/3 < p.val.2 := by
        intro v; unfold RedP; split_ifs <;> simp [hp]
      exact (hv _).mpr ((hv _).mp h2)
  · rcases h with h | ⟨h1, h2⟩
    · left; change B (across M.1.val i u); rw [he]; exact H.bS u h
    · refine Or.inr ⟨?_, ?_⟩
      · change comp M (across M.1.val i u) = L
        rw [he]; exact (P70.seam_component M u).trans h1
      · unfold RedP at h2 ⊢; simp only [ho]; exact h2
  · have hbl : ¬ bl u := by
      rcases h with h | ⟨h1, h2⟩
      · exact H.bbl u h
      · intro hb
        have hn := (H.lbl u h1).mp hb
        rcases hi with ⟨-, rfl⟩ | ⟨h3, -⟩
        · rw [bary_two] at hp
          unfold RedP at h2
          rw [ite_eq_left hn] at h2
          simp only at h2
          linarith
        · exact h3 hn
    have hbl' : ¬ bl (across M.1.val i u) := by rw [he]; exact fun h => hbl ((H.other u).mp h)
    rcases H.cover (across M.1.val i u) with h3 | h3 | h3
    · exact (hbl' (H.abl _ h3)).elim
    · exact Or.inl h3
    · have h4 : ¬ Occ M (across M.1.val i u) := fun h => hbl' ((H.lbl _ h3).mpr h)
      refine Or.inr ⟨h3, ?_⟩
      unfold RedP
      rw [ite_eq_right h4]
      rcases hi with ⟨h5, -⟩ | ⟨-, rfl⟩
      · exact (h4 (ho.mpr h5)).elim
      · rw [bary_zero] at hp; change 1/3 < p.val.1 + p.val.2; linarith

theorem glue_lift (M : Decorated n) {Q : Flag n × Triangle → Prop}
    (h : ∀ u p i, barycentric p i = 0 → Q (u, p) → Q (across M.1.val i u, p)) {x y : Flag n × Triangle}
    (hxy : Relation.EqvGen (FlagGluing M.1.val) x y) : Q x = Q y := by
  induction hxy with
  | rel x y hr =>
    obtain ⟨i, hi, rfl⟩ := hr
    refine propext ⟨h x.1 x.2 i hi, fun h' => ?_⟩
    have := h _ x.2 i hi h'
    rwa [P70.across_involutive] at this
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Saturated sets descend to the flag sphere. -/
theorem region_exists (M : Decorated n) (Q : Flag n × Triangle → Prop)
    (h : ∀ u p i, barycentric p i = 0 → Q (u, p) → Q (across M.1.val i u, p))
    (ho : ∀ u, IsOpen {p : Triangle | Q (u, p)}) :
    ∃ R : Set (FlagSphere M.1.val), IsOpen R ∧ ∀ u p, flagInclusion M.1.val u p ∈ R ↔ Q (u, p) := by
  refine ⟨{x | Quotient.lift Q (fun _ _ hxy => glue_lift M h hxy) x}, ?_, fun _ _ => Iff.rfl⟩
  let _ : Setoid (Flag n × Triangle) := Relation.EqvGen.setoid (FlagGluing M.1.val)
  refine isQuotientMap_quotient_mk'.isOpen_preimage.mp ?_
  have e : (Quotient.mk' : Flag n × Triangle → FlagSphere M.1.val) ⁻¹'
      {x | Quotient.lift Q (fun _ _ hxy => glue_lift M h hxy) x} =
      ⋃ u : Flag n, Prod.fst ⁻¹' {u} ∩ Prod.snd ⁻¹' {p : Triangle | Q (u, p)} := by
    ext ⟨u, p⟩
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro hq; exact ⟨u, rfl, hq⟩
    · rintro ⟨v, rfl, hq⟩; exact hq
  rw [e]
  exact isOpen_iUnion fun u => ((isOpen_discrete {u}).preimage continuous_fst).inter
    ((ho u).preimage continuous_snd)

theorem blueP_open (M : Decorated n) (u : Flag n) : IsOpen {p : Triangle | BlueP M u p} := by
  unfold BlueP
  split_ifs
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_lt (by fun_prop) (by fun_prop)
theorem redP_open (M : Decorated n) (u : Flag n) : IsOpen {p : Triangle | RedP M u p} := by
  unfold RedP
  split_ifs
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_lt (by fun_prop) (by fun_prop)

theorem segment_line (M : Decorated n) (t : Flag n) (s : unitInterval) :
    (Occ M t → (segmentPoint M.2 t s).val.2 = 1/3) ∧
      (¬ Occ M t → (segmentPoint M.2 t s).val.1 + (segmentPoint M.2 t s).val.2 = 1/3) := by
  constructor <;> intro h <;> unfold segmentPoint
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; change s.val/3 + (1 - s.val)/3 = 1/3; ring

theorem on_segment (M : Decorated n) (u : Flag n) (p : Triangle) (h1 : ¬ BlueP M u p)
    (h2 : ¬ RedP M u p) : ∃ s, p = segmentPoint M.2 u s := by
  obtain ⟨⟨a, b⟩, h3, h4, h5⟩ := p
  simp only at h3 h4 h5
  unfold BlueP at h1
  unfold RedP at h2
  unfold segmentPoint
  by_cases h : Occ M u
  · rw [ite_eq_left h] at h1 h2
    simp only [not_lt] at h1 h2
    have hb : b = 1/3 := le_antisymm h2 h1
    refine ⟨⟨3*a/2, by constructor <;> linarith⟩, ?_⟩
    rw [ite_eq_left h]
    exact Subtype.ext (Prod.ext (by change a = 2*(3*a/2)/3; ring) hb)
  · rw [ite_eq_right h] at h1 h2
    simp only [not_lt] at h1 h2
    have hb : a + b = 1/3 := le_antisymm h2 h1
    refine ⟨⟨3*a, by constructor <;> linarith⟩, ?_⟩
    rw [ite_eq_right h]
    exact Subtype.ext (Prod.ext (by change a = 3*a/3; ring) (by change b = (1 - 3*a)/3; linarith))

/-- Off the loop the sphere splits into two disjoint open sets. -/
theorem regions (H : Sides M L A B bl) : ∃ R S : Set (FlagSphere M.1.val), IsOpen R ∧ IsOpen S ∧
    Disjoint R S ∧ (interfaceTrace M.1.val M.2 L)ᶜ = R ∪ S ∧
    ∀ u p, flagInclusion M.1.val u p ∈ R ↔ InBlue M L A (u, p) := by
  obtain ⟨R, hR, hR'⟩ := region_exists M (InBlue M L A) (fun u p i hp h => blue_step H hp h)
    (fun u => by
      have e : {p : Triangle | InBlue M L A (u, p)} =
        {_p | A u} ∪ ({_p | comp M u = L} ∩ {p | BlueP M u p}) := rfl
      rw [e]; exact isOpen_const.union (isOpen_const.inter (blueP_open M u)))
  obtain ⟨S, hS, hS'⟩ := region_exists M (InRed M L B) (fun u p i hp h => red_step H hp h)
    (fun u => by
      have e : {p : Triangle | InRed M L B (u, p)} =
        {_p | B u} ∪ ({_p | comp M u = L} ∩ {p | RedP M u p}) := rfl
      rw [e]; exact isOpen_const.union (isOpen_const.inter (redP_open M u)))
  have hbr : ∀ u p, BlueP M u p → ¬ RedP M u p := by
    intro u p h h'
    unfold BlueP at h; unfold RedP at h'
    split_ifs at h h' <;> linarith
  refine ⟨R, S, hR, hS, ?_, ?_, hR'⟩
  · rw [Set.disjoint_left]
    intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨u, p⟩ h1 h2
    rcases (hR' u p).mp h1 with h1 | ⟨h1, h3⟩ <;> rcases (hS' u p).mp h2 with h2 | ⟨h2, h4⟩
    · exact H.ab u h1 h2
    · exact H.al u h1 h2
    · exact H.bL u h2 h1
    · exact hbr u p h3 h4
  · ext x
    constructor
    · refine Quotient.inductionOn x ?_
      rintro ⟨u, p⟩ hx
      by_contra hn
      apply hx
      have h1 : ¬ InBlue M L A (u, p) := fun h => hn (Or.inl ((hR' u p).mpr h))
      have h2 : ¬ InRed M L B (u, p) := fun h => hn (Or.inr ((hS' u p).mpr h))
      have h3 : comp M u = L := by
        rcases H.cover u with h | h | h
        · exact (h1 (Or.inl h)).elim
        · exact (h2 (Or.inl h)).elim
        · exact h
      obtain ⟨s, hs⟩ := on_segment M u p (fun h => h1 (Or.inr ⟨h3, h⟩))
        (fun h => h2 (Or.inr ⟨h3, h⟩))
      exact ⟨u, h3, s, congrArg (flagInclusion M.1.val u) hs⟩
    · rintro hx ⟨t, ht, s, rfl⟩
      obtain ⟨h1, h2⟩ := segment_line M t s
      rcases hx with hx | hx
      · rcases (hR' _ _).mp hx with h | ⟨-, h⟩
        · exact H.al t h ht
        · unfold BlueP at h; split_ifs at h with ho
          · exact absurd (h1 ho) h.ne
          · exact absurd (h2 ho) h.ne
      · rcases (hS' _ _).mp hx with h | ⟨-, h⟩
        · exact H.bL t h ht
        · unfold RedP at h; split_ifs at h with ho
          · exact absurd (h1 ho) h.ne'
          · exact absurd (h2 ho) h.ne'

#print axioms regions
end CriticalFK.P84
