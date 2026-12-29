import CriticalFK.P1615Pieces
import CriticalFK.P656CompleteFace
import CriticalFK.P659RootCoin

/-! P1615: the ring of triangles behind the active edge is the same in two maps with the same outside, if it
does not meet D. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1615
open I01 S03 S08 S48 P490 P656 P659 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem base_some {k q : ℕ} {A : Disk k} {B : Disk q} {w : List Bool} (H : RW A B w) (i : Fin w.length) :
    ∃ u, faceBase A B w i = some (.inl u) ∧ ¬ faceCrossed A B (m := w.length) (.inl u) := by
  cases hi : w[i] with
  | true =>
    rw [ring_base_true hi]
    split_ifs with h0
    · exact ⟨_, rfl, id⟩
    · have h1 := ct_lt hi
      have h2 := H.outer
      obtain ⟨a, ha⟩ := bd_exists B (by omega) (ct w true i.val - 1)
      exact ⟨.inl (.inr a), by rw [ha]; rfl, Slot.uncrossed ⟨_, ha⟩⟩
  | false =>
    rw [ring_base_false hi]
    have h1 := ct_lt hi
    rw [H.inner] at h1
    obtain ⟨a, ha⟩ := bd_exists A (by omega) ((k - ct w false i.val) % k)
    exact ⟨.inl (.inl a), by rw [ha]; rfl, Slot.uncrossed ⟨_, ha⟩⟩

section
variable {y : PalmSample} {T A B : ED y} {w : List Bool}
  {e : FaceDart A.filling.2 B.filling.2 w.length ≃ DiskDart T.filling.2}

theorem ring_next (hT : Located T) (hj : FJoin A.filling.2 B.filling.2 w T.filling e) (z : Fin w.length × Bool) :
    tutteNext _ (T.dart (e (.inr z))) = T.dart (e (faceNext A.filling.2 B.filling.2 w (.inr z))) := by
  rw [hj.2.1, hT.next]
  exact fun hs => hs.uncrossed ((hj.2.2.1 _).1 trivial)

theorem join_cross (hT : Located T) (hj : FJoin A.filling.2 B.filling.2 w T.filling e) (z) :
    faceCrossed A.filling.2 B.filling.2 z ↔ ∃ t, T.dart (e z) = .inl t :=
  (hj.2.2.1 z).trans (hT.cross _)

/-- The triangle of the ring, read from its first crossed dart. -/
theorem ring_tri (hT : Located T) (H : RW A.filling.2 B.filling.2 w)
    (hj : FJoin A.filling.2 B.filling.2 w T.filling e) (i : Fin w.length) :
    ∃ u, faceBase A.filling.2 B.filling.2 w i = some u ∧
      (w[i] = false ↔ ∃ t, tutteNext _ (T.dart (e (.inr (i,false)))) = .inl t) ∧
      (w[i] = true → T.dart (e u) = tutteNext _ (T.dart (e (.inr (i,false)))) ∧
        T.dart (e (.inr (i,true))) = tutteNext _ (tutteNext _ (T.dart (e (.inr (i,false)))))) ∧
      (w[i] = false → T.dart (e u) = tutteNext _ (tutteNext _ (T.dart (e (.inr (i,false))))) ∧
        T.dart (e (.inr (i,true))) = tutteNext _ (T.dart (e (.inr (i,false))))) := by
  obtain ⟨u, hu, hc⟩ := base_some H i
  refine ⟨_, hu, ?_, ?_, ?_⟩
  · rw [ring_next hT hj, next_ring]
    cases hw : w[i] with
    | true =>
      rw [ite_eq_right (by simp), hu]
      exact ⟨fun h => (by cases h), fun h => (hc ((join_cross hT hj _).2 h)).elim⟩
    | false =>
      rw [ite_eq_left rfl]
      exact ⟨fun _ => (join_cross hT hj _).1 trivial, fun _ => rfl⟩
  · intro hw
    have h1 : tutteNext _ (T.dart (e (.inr (i,false)))) = T.dart (e (.inl u)) := by
      rw [ring_next hT hj, next_ring, hw, ite_eq_right (by simp), hu]; rfl
    have h2 : tutteNext _ (T.dart (e (.inr (i,true)))) = T.dart (e (.inr (i,false))) := by
      rw [ring_next hT hj, next_ring, hw, ite_eq_left rfl]; rfl
    exact ⟨h1.symm, by rw [← h2, P70.tutteNext_cube]⟩
  · intro hw
    have h1 : tutteNext _ (T.dart (e (.inr (i,false)))) = T.dart (e (.inr (i,true))) := by
      rw [ring_next hT hj, next_ring, hw, ite_eq_left rfl]; rfl
    have h2 : tutteNext _ (T.dart (e (.inr (i,true)))) = T.dart (e (.inl u)) := by
      rw [ring_next hT hj, next_ring, hw, ite_eq_right (by simp), hu]; rfl
    exact ⟨by rw [h1, h2], h1.symm⟩
end

variable {T A B : ED x} {T' A' B' : ED x'} {w w' : List Bool}
  {e : FaceDart A.filling.2 B.filling.2 w.length ≃ DiskDart T.filling.2}
  {e' : FaceDart A'.filling.2 B'.filling.2 w'.length ≃ DiskDart T'.filling.2}

/-- The ring at place n. -/
def At (ρ : Sd x → Sd x' → Prop) (e : FaceDart A.filling.2 B.filling.2 w.length ≃ DiskDart T.filling.2)
    (e' : FaceDart A'.filling.2 B'.filling.2 w'.length ≃ DiskDart T'.filling.2) (n : ℕ) : Prop :=
  ∀ (hn : n < w.length) (hn' : n < w'.length), w[n] = w'[n] ∧
    (∀ b, ρ (T.dart (e (.inr (⟨n,hn⟩,b)))) (T'.dart (e' (.inr (⟨n,hn'⟩,b))))) ∧
    ∀ u u', faceBase A.filling.2 B.filling.2 w ⟨n,hn⟩ = some u →
      faceBase A'.filling.2 B'.filling.2 w' ⟨n,hn'⟩ = some u' → ρ (T.dart (e u)) (T'.dart (e' u'))

theorem at_of (h : Outside x x' D D' ρ) (hT : Located T) (hT' : Located T') (H : RW A.filling.2 B.filling.2 w)
    (H' : RW A'.filling.2 B'.filling.2 w') (hj : FJoin A.filling.2 B.filling.2 w T.filling e)
    (hj' : FJoin A'.filling.2 B'.filling.2 w' T'.filling e') {n : ℕ}
    (h0 : ∀ hn hn', ρ (T.dart (e (.inr (⟨n,hn⟩,false)))) (T'.dart (e' (.inr (⟨n,hn'⟩,false))))) :
    At ρ e e' n := by
  intro hn hn'
  have h0 := h0 hn hn'
  have h1 := h.next _ _ h0
  have h2 := h.next _ _ h1
  obtain ⟨u, a1, a2, a3, a4⟩ := ring_tri hT H hj ⟨n,hn⟩
  obtain ⟨u', b1, b2, b3, b4⟩ := ring_tri hT' H' hj' ⟨n,hn'⟩
  have hw : w[n] = false ↔ w'[n] = false := a2.trans ((h.link _ _ h1).trans b2.symm)
  have hw' : w[n] = w'[n] := by
    generalize w[n] = p at hw; generalize w'[n] = q at hw; revert hw; revert p q; decide
  refine ⟨hw', ?_⟩
  rw [a1, b1]
  have key : ∀ {G b G' b'}, T.dart (e (.inr (⟨n,hn⟩,true))) = G → T.dart (e u) = b →
      T'.dart (e' (.inr (⟨n,hn'⟩,true))) = G' → T'.dart (e' u') = b' → ρ G G' → ρ b b' →
      (∀ b, ρ (T.dart (e (.inr (⟨n,hn⟩,b)))) (T'.dart (e' (.inr (⟨n,hn'⟩,b))))) ∧
      ∀ v v', some u = some v → some u' = some v' → ρ (T.dart (e v)) (T'.dart (e' v')) := by
    rintro _ _ _ _ rfl rfl rfl rfl c1 c2
    refine ⟨?_, ?_⟩
    · rintro (_ | _)
      · exact h0
      · exact c1
    · rintro v v' hv hv'; cases hv; cases hv'; exact c2
  cases hc : w[n] with
  | true =>
    obtain ⟨c1, c2⟩ := a3 hc
    obtain ⟨d1, d2⟩ := b3 (hw'.symm.trans hc)
    exact key c2 c1 d2 d1 h2 h1
  | false =>
    obtain ⟨c1, c2⟩ := a4 hc
    obtain ⟨d1, d2⟩ := b4 (hw'.symm.trans hc)
    exact key c2 c1 d2 d1 h1 h2

theorem ring_step (h : Outside x x' D D' ρ) (hT : Located T) (hT' : Located T')
    (hj : FJoin A.filling.2 B.filling.2 w T.filling e) (hj' : FJoin A'.filling.2 B'.filling.2 w' T'.filling e')
    (hX : ∀ y, T.dart (e (.inr y)) ∉ rg D) {i : Fin w.length} {i' : Fin w'.length}
    (hr : ρ (T.dart (e (.inr (i,true)))) (T'.dart (e' (.inr (i',true))))) :
    ρ (T.dart (e (.inr (cyclicNext i,false)))) (T'.dart (e' (.inr (cyclicNext i',false)))) := by
  have := rel_flip h hT hT' hr (hX _)
  rwa [← hj.1, ← hj'.1] at this

theorem ring_rel (h : Outside x x' D D' ρ) (hT : Located T) (hT' : Located T') (H : RW A.filling.2 B.filling.2 w)
    (H' : RW A'.filling.2 B'.filling.2 w') (hj : FJoin A.filling.2 B.filling.2 w T.filling e)
    (hj' : FJoin A'.filling.2 B'.filling.2 w' T'.filling e') (hX : ∀ y, T.dart (e (.inr y)) ∉ rg D)
    (h0 : ρ (T.dart (e (.inr (⟨0,H.pos⟩,true)))) (T'.dart (e' (.inr (⟨0,H'.pos⟩,true))))) (n : ℕ) :
    At ρ e e' n := by
  induction n with
  | zero =>
    refine at_of h hT hT' H H' hj hj' fun _ _ => ?_
    have h1 := h.next _ _ h0
    have e1 : w[(⟨0,H.pos⟩ : Fin w.length)] = true := H.first
    have e2 : w'[(⟨0,H'.pos⟩ : Fin w'.length)] = true := H'.first
    rw [ring_next hT hj, ring_next hT' hj', next_ring, next_ring, e1, e2, ite_eq_left rfl, ite_eq_left rfl] at h1
    exact h1
  | succ n ih =>
    refine at_of h hT hT' H H' hj hj' fun hn hn' => ?_
    have h1 := ring_step h hT hT' hj hj' hX ((ih (by omega) (by omega)).2.1 true)
    have c1 : cyclicNext (⟨n, by omega⟩ : Fin w.length) = ⟨n+1,hn⟩ := by
      rcases P160.next_cases (⟨n, by omega⟩ : Fin w.length) with h | ⟨-, h⟩
      · exact Fin.ext h
      · simp only at h; omega
    have c2 : cyclicNext (⟨n, by omega⟩ : Fin w'.length) = ⟨n+1,hn'⟩ := by
      rcases P160.next_cases (⟨n, by omega⟩ : Fin w'.length) with h | ⟨-, h⟩
      · exact Fin.ext h
      · simp only at h; omega
    rwa [c1, c2] at h1

theorem ring_words (h : Outside x x' D D' ρ) (iT : Function.Injective T.dart) (iT' : Function.Injective T'.dart)
    (hT : Located T) (hT' : Located T') (H : RW A.filling.2 B.filling.2 w)
    (H' : RW A'.filling.2 B'.filling.2 w') (hj : FJoin A.filling.2 B.filling.2 w T.filling e)
    (hj' : FJoin A'.filling.2 B'.filling.2 w' T'.filling e') (hX : ∀ y, T.dart (e (.inr y)) ∉ rg D)
    (hR : ∀ n, At ρ e e' n) : w = w' := by
  have last : ∀ {v : List Bool} (hv : 0 < v.length), cyclicNext (⟨v.length-1, by omega⟩ : Fin v.length) = ⟨0,hv⟩ := by
    intro v hv
    rcases P160.next_cases (⟨v.length-1, by omega⟩ : Fin v.length) with h | ⟨h, -⟩
    · have := (cyclicNext (⟨v.length-1, by omega⟩ : Fin v.length)).isLt
      simp only at h; omega
    · exact Fin.ext h
  have mid : ∀ {v : List Bool} {n : ℕ} (hn : n + 1 < v.length), cyclicNext (⟨n, by omega⟩ : Fin v.length) = ⟨n+1,hn⟩ := by
    intro v n hn
    rcases P160.next_cases (⟨n, by omega⟩ : Fin v.length) with h | ⟨-, h⟩
    · exact Fin.ext h
    · simp only at h; omega
  have p := H.pos
  have p' := H'.pos
  have z := (hR 0 p p').2.1 false
  have hl : w.length = w'.length := by
    rcases Nat.lt_trichotomy w.length w'.length with hh | hh | hh
    · have h1 := ring_step h hT hT' hj hj' hX ((hR (w.length-1) (by omega) (by omega)).2.1 true)
      rw [last p, mid (show w.length - 1 + 1 < w'.length by omega)] at h1
      have h2 := e'.injective (iT' ((h.one _ _ _ _ z h1).1 rfl))
      have h3 := congrArg Fin.val (Prod.ext_iff.1 (Sum.inr.inj h2)).1
      simp only at h3; omega
    · exact hh
    · have h1 := ring_step h hT hT' hj hj' hX ((hR (w'.length-1) (by omega) (by omega)).2.1 true)
      rw [last p', mid (show w'.length - 1 + 1 < w.length by omega)] at h1
      have h2 := e.injective (iT ((h.one _ _ _ _ z h1).2 rfl))
      have h3 := congrArg Fin.val (Prod.ext_iff.1 (Sum.inr.inj h2)).1
      simp only at h3; omega
  exact List.ext_getElem hl fun n hn hn' => (hR n hn hn').1

end CriticalFK.P1615
