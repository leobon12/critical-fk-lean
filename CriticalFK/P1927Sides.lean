import CriticalFK.P1927Reads
import CriticalFK.P1927Ring

/-! P1927: the relation of the names and the omitted far flags, together with the other half of each triangle. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- Both halves of two triangles have the same names. -/
def RelS (W : Stage M) (W' : Stage M') (e : PassageCase) (r P : ℝ) (u : Flag n) (u' : Flag n') : Prop :=
  Rel W W' e r P u u' ∧ Rel W W' e r P (seam M u) (seam M' u') ∧ Sim M M' u u'
/-- Both halves of a triangle are omitted far flags. -/
def OutS (W : Stage M) (W' : Stage M') (e : PassageCase) (r P : ℝ) (u' : Flag n') : Prop := Out W W' e r P u' ∧ Out W W' e r P (seam M' u')

variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ}

theorem RelS.sm {u u'} (h : RelS W W' e r P u u') : RelS W W' e r P (seam M u) (seam M' u') :=
  ⟨h.2.1, by rw [P70.seam_involutive, P70.seam_involutive]; exact h.1, sim_seam h.2.2⟩
theorem OutS.sm {u'} (h : OutS W W' e r P u') : OutS W W' e r P (seam M' u') := ⟨h.2, by rw [P70.seam_involutive]; exact h.1⟩

section Second
variable (hk' : W'.Ok e r P) (hb : Big e r P)
include hk' hb

theorem outs_main {x : ℕ} (hx : x < W'.trace.steps.length) (hne : x ≠ W'.step) (h1 : x < W'.base - outerCut e r false ∨ W'.base + outerCut e r true ≤ x)
    {t : Flag n'} (h : Own (W'.main.state x) (W'.main.state (x+1)) t) : OutS W W' e r P t :=
  ⟨out_main hk' hb hx hne h1 h, out_main hk' hb hx hne h1 (own_seam ((mainW hk').geo x hx.le) ((mainW hk').geo (x+1) hx) h)⟩

theorem outs_disk {t : Flag n'} (h : .inl t ∉ range W'.disk.dart) : OutS W W' e r P t :=
  ⟨out_disk hk' hb h, out_disk hk' hb fun h1 => h (by have := (has_seam hk'.geo h1).1; rwa [P70.seam_involutive] at this)⟩

theorem outs_last (hA : W'.step < W'.trace.steps.length) {t : Flag n'} (h : .inl t ∈ range (W'.main.state W'.trace.steps.length).dart) : OutS W W' e r P t :=
  ⟨out_last hk' hb hA h, out_last hk' hb hA (has_seam ((mainW hk').geo _ le_rfl) h).1⟩

theorem outs_poly {t : Flag n'} (h : .inl t ∈ range W'.used.dart) (h1 : .inl t ∉ range W'.poly.dart) : OutS W W' e r P t :=
  ⟨out_poly hk' hb h h1, out_poly hk' hb (has_seam (used_geo hk') h).1 fun h2 => h1 (by have := (has_seam hk'.polyGeo h2).1; rwa [P70.seam_involutive] at this)⟩

theorem outs_inner {y : ℕ} (hy : helperOuterCut e r ≤ y) (hy2 : y ≤ W'.run.steps.length) {t : Flag n'} (h : .inl t ∈ range (W'.inner.state y).dart) : OutS W W' e r P t :=
  ⟨out_inner hk' hb hy hy2 h, out_inner hk' hb hy hy2 (has_seam ((innerW hk').geo y hy2) h).1⟩

theorem not_chunk {l : List ℕ} {g : ℕ} (D : RingData W' e P l g) {m : ℕ} (hm : m < l.length) (h1 : m + seamFar e P ≤ g ∨ g + seamFar e P < m) :
    ¬ Chunk W' e P (basePos l m) ∧ ¬ Middle W' e P (basePos l m) := by
  have d1 := D.room
  have d2 := D.room'
  have h2 := hb.near
  constructor
  · rintro ⟨c, k, h3, h4⟩
    rw [D.seam] at h3 h4
    dsimp only at h3 h4
    have e1 : W'.corner e P c = if c then g + seamNear e P else g - seamFar e P := by unfold Stage.corner; rw [D.seam]
    rw [e1] at h3 h4
    cases c
    · simp only [Bool.false_eq_true, ite_false] at h3 h4
      rcases h1 with h1 | h1
      · have := basePos_le (l := l) (m := m) (m' := g - seamFar e P) (by omega); omega
      · have := basePos_le (l := l) (m := g - seamFar e P + (seamFar e P - seamNear e P + 1)) (m' := m) (by omega); omega
    · simp only [ite_true] at h3 h4
      rcases h1 with h1 | h1
      · have := basePos_le (l := l) (m := m) (m' := g + seamNear e P) (by omega); omega
      · have := basePos_le (l := l) (m := g + seamNear e P + (seamFar e P - seamNear e P + 1)) (m' := m) (by omega); omega
  · rintro ⟨h3, h4⟩
    rw [D.seam] at h3 h4
    dsimp only at h3 h4
    rcases h1 with h1 | h1
    · have := basePos_lt (l := l) (m := m) (m' := g - seamNear e P + 1) (by omega) hm; omega
    · have := basePos_lt (l := l) (m := g + seamNear e P) (m' := m) (by omega) (by omega); omega

/-- Places of the ring far from the label. -/
theorem outs_place {l : List ℕ} {g : ℕ} (D : RingData W' e P l g) {m : ℕ} {b t} (h : W'.Seam e (basePos l m) b t) (hm : m < l.length)
    (h1 : m + seamFar e P ≤ g ∨ g + seamFar e P < m) : OutS W W' e r P t := by
  obtain ⟨h2, h3⟩ := not_chunk hk' hb D hm h1
  exact ⟨out_ring hk' hb h h2 h3, out_ring hk' hb (D.sm _ _ _ h) h2 h3⟩
end Second

section Uniq
variable (hk : W.Ok e r P) (hk' : W'.Ok e r P)

/-- One step: the place determines the flag, and the flag determines the place. -/
theorem step_left {T C E : EmbeddedDisk M} {T' C' E' : EmbeddedDisk M'} {g : F14.Step} (hT : DiskGeometry T) (hT' : DiskGeometry T') (h : EmbeddedStep T g C E)
    (h' : EmbeddedStep T' g C' E') (hf : C.filling = C'.filling) {u v : Flag n} {t' : Flag n'} (h1 : StepRel T C T' C' g u t') (h2 : StepRel T C T' C' g v t') : u = v := by
  rcases h1 with ⟨m, h3, h4⟩ | ⟨side, runs, i, b, rfl, h3, h4⟩ <;> rcases h2 with ⟨m', h5, h6⟩ | ⟨side', runs', i', b', h7, h5, h6⟩
  · exact Sum.inl.inj (RC.left (step_facts hT' h').1.gC ((child_iff hf).2 ⟨m, h3, h4⟩) ((child_iff hf).2 ⟨m', h5, h6⟩))
  · subst h7; exact ((ring_own hT' h' h6).2 (ChildFlag.mem h4)).elim
  · exact ((ring_own hT' h' h4).2 (ChildFlag.mem h6)).elim
  · cases h7
    obtain ⟨rfl, rfl⟩ := ring_inj hT' h' h4 h6
    exact ring_fn hT h h3 h5

theorem step_own {T C E : EmbeddedDisk M} {T' C' E' : EmbeddedDisk M'} {g : F14.Step} (hT : DiskGeometry T) (hT' : DiskGeometry T') (h : EmbeddedStep T g C E)
    (h' : EmbeddedStep T' g C' E') {u : Flag n} {t' : Flag n'} (h1 : StepRel T C T' C' g u t') : Own T E u ∧ Own T' E' t' := by
  rcases h1 with ⟨m, h3, h4⟩ | ⟨side, runs, i, b, rfl, h3, h4⟩
  · exact ⟨child_own hT h (ChildFlag.mem h3), child_own hT' h' (ChildFlag.mem h4)⟩
  · exact ⟨(ring_own hT h h3).1, (ring_own hT' h' h4).1⟩
end Uniq

/-- Equal type of the two links and equal colour of the base. -/
theorem sim_bits {t : Flag n} {t' : Flag n'} (h1 : P84.Occ M t ↔ P84.Occ M' t') {b : Prop} (h2 : (∃ u, tutteNext M (.inl t) = .inl u) ↔ b) (h2' : (∃ u, tutteNext M' (.inl t') = .inl u) ↔ b) :
    Sim M M' t t' := by
  refine ⟨?_, h1⟩
  have key : ∀ {n : ℕ+} (M : ST1.Decorated n) (t : Flag n), (∃ u, tutteNext M (.inl t) = .inl u) ↔ t.2 = decide (¬ P84.Occ M t) := by
    intro n M t
    change (∃ u, (if t.2 = decide (t.1.1 ∉ M.2) then Sum.inl (seam M t) else Sum.inr (triangleOf M t) : TutteSide M) = .inl u) ↔ _
    by_cases h : t.2 = decide (t.1.1 ∉ M.2)
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
    · rw [ite_eq_right h]; exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h' => (h h').elim⟩
  rw [key] at h2 h2'
  have h3 := h2.trans h2'.symm
  by_cases a : P84.Occ M t <;> by_cases b : P84.Occ M' t' <;> cases hc : t.2 <;> cases hc' : t'.2 <;> simp_all

end CriticalFK.P1927
