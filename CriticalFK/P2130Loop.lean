import CriticalFK.P2130Side
import CriticalFK.P1730Face

/-! P2130: a ring is one strand of one loop, so the loop through a flag of a ring has at least as many flags as the ring has triangles. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P2130
open I01 S03 P1856 P872 P2138 P1311

/-- Number of flags of the loop through a flag. -/
def size {n : ℕ+} (M : ST1.Decorated n) (t : ST1.Flag n) : ℕ∞ := {u | (ST1.interfaceGraph M.1.val M.2).Reachable t u}.encard

theorem size_seam {n : ℕ+} (M : ST1.Decorated n) {t u : ST1.Flag n} (h : triangleOf M t = triangleOf M u) : size M t = size M u := by
  have h1 : (ST1.interfaceGraph M.1.val M.2).Reachable t u := by
    rcases triangle_pair h with rfl | rfl
    · exact .refl _
    · exact (SimpleGraph.ConnectedComponent.eq.1 (P1730.comp_seam t)).symm
  unfold size
  congr 1; ext v
  exact ⟨fun h2 => h1.symm.trans h2, fun h2 => h1.trans h2⟩

theorem strand_size {n : ℕ+} {M : ST1.Decorated n} {m : ℕ} {w : Fin m → Bool} {φ} (h : Strand M m w φ) (i : Fin m) {t} (ht : triangleOf M t = triangleOf M (φ i)) :
    (m : ℕ∞) ≤ size M t := by
  rw [size_seam M ht]
  have h1 : range φ ⊆ {u | (ST1.interfaceGraph M.1.val M.2).Reachable (φ i) u} := by
    rintro _ ⟨k, rfl⟩
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    exact SimpleGraph.ConnectedComponent.eq.1 ((P1730.strand_comp h hm i).trans (P1730.strand_comp h hm k).symm)
  refine le_trans ?_ (encard_le_encard h1)
  rw [← image_univ, h.inj.encard_image, encard_univ]
  simp

theorem word_length (s : F14.Side) (runs : List ℕ) : (runWord s runs).length = runs.length + runs.sum := by
  have key : ∀ l : List ℕ, ((l.map fun r => true :: List.replicate r false).flatten).length = l.length + l.sum := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_replicate, List.sum_cons, ih]; omega
  unfold runWord
  rw [key]
  split_ifs <;> simp

section face
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}

/-- A ring of a face step. -/
theorem face_size (hz : Exact z.disk) (h : IsPeelEvent x z e) {s runs} (hs : e.step = .face s runs) {lo hi : ℕ} {v}
    (hv : (.inl v : TutteSide _) ∈ (facePanel x z e).sides lo hi) : ((runs.length + runs.sum : ℕ) : ℕ∞) ≤ size (ST1.representative x.1.1) v := by
  obtain ⟨-, -, -, e₀, q1, q2, q3, -⟩ := P1343.event_face h hs
  have hex : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g := ⟨e₀, q1, q2, q3⟩
  obtain ⟨i, -, -, hi⟩ := side_flag.1 hv
  obtain ⟨i, hi⟩ := P874.panel_flag hs hex hi
  obtain ⟨⟨hf, hn, hx, -⟩, -, -⟩ := hex.choose_spec
  have hc : ∀ i b, diskCrossed z.disk.filling.2 (hex.choose (.inr (i,b))) := fun i b => (hx _).1 trivial
  have hn' : ∀ i, tutteNext (ST1.representative x.1.1) (z.disk.dart (hex.choose (.inr (i, (runWord s runs)[i])))) = z.disk.dart (hex.choose (.inr (i, !(runWord s runs)[i]))) := fun i => by
    rw [← hz.2.2 _ (hc _ _), ← hn]
    exact congrArg (fun y => z.disk.dart (hex.choose y)) (ite_eq_left rfl)
  obtain ⟨φ, H, hφ⟩ := strand_of (M := ST1.representative x.1.1) (w := fun i : Fin (runWord s runs).length => (runWord s runs)[i])
    (f := fun y => z.disk.dart (hex.choose (.inr y))) (fun a b h' => Sum.inr_injective (hex.choose.injective (h.1.1 h')))
    (fun i b => (hz.2.1 _).1 (hc i b)) (fun i => by rw [← hz.1, ← hf]; rfl) hn'
  have hl : (runWord s runs).length = runs.length + runs.sum := word_length s runs
  rw [← hl]
  refine strand_size H i ?_
  have h1 := hφ i
  cases hb : (runWord s runs)[i] with
  | true => rw [hb, h1] at hi; rw [Sum.inl.inj hi]
  | false =>
    have h2 := hn' i
    rw [hi, hb, Bool.not_false, h1] at h2
    rw [P874.next_flag h2, P872.triangle_seam]
end face

/-- The marked ring. -/
theorem central_size (x : PalmSample) {lo hi : ℕ} {v} (hv : (.inl v : TutteSide _) ∈ (centralPanel x).sides lo hi) : (palmBlue x : ℕ∞) ≤ size (ST1.representative x.2.1.1.1) v := by
  obtain ⟨i, -, -, hi⟩ := side_flag.1 hv
  have key : ∀ r : RingPanel (ST1.representative (markedLoop x).map), r = centralPanel x → ∀ i, r.flag i = some v → (palmBlue x : ℕ∞) ≤ size (ST1.representative (markedLoop x).map) v := by
    clear hi i hv
    intro r hr
    unfold centralPanel at hr
    dsimp only at hr
    split at hr
    · subst hr; exact fun i => i.elim0
    · rename_i q _
      by_cases hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e
      swap
      · replace hr := hr.trans (dite_eq_right hex); subst hr; exact fun i => i.elim0
      replace hr := hr.trans (dite_eq_left hex)
      subst hr
      intro i hi
      have hi := P874.crossed_some hi
      obtain ⟨hf, hn, hc, -⟩ := hex.choose_spec
      have hn' : ∀ i, tutteNext (ST1.representative (markedLoop x).map) (hex.choose.symm (.inr (i, q.1.val i))) = hex.choose.symm (.inr (i, !q.1.val i)) := fun i => by
        rw [eq_comm, Equiv.symm_apply_eq, hn, Equiv.apply_symm_apply]; simp [ringNext]
      obtain ⟨φ, H, hφ⟩ := strand_of (M := ST1.representative (markedLoop x).map) (w := q.1.val) (f := fun y => hex.choose.symm (.inr y))
        (fun a b h => Sum.inr_injective (hex.choose.symm.injective h))
        (fun i b => (hc _).2 (by rw [Equiv.apply_symm_apply]; trivial))
        (fun i => by rw [Equiv.symm_apply_eq, hf, Equiv.apply_symm_apply]; rfl) hn'
      refine le_trans (by exact_mod_cast Nat.le_add_right _ _) (strand_size H i ?_)
      have h1 := hφ i
      cases hb : q.1.val i with
      | true => rw [hb, h1] at hi; rw [Sum.inl.inj hi]
      | false =>
        have h2 := hn' i
        rw [hi, hb, Bool.not_false, h1] at h2
        rw [P874.next_flag h2, P872.triangle_seam]
  exact key _ rfl i hi

end CriticalFK.P2130
#print axioms CriticalFK.P2130.face_size
#print axioms CriticalFK.P2130.central_size
