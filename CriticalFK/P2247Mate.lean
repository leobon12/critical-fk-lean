import CriticalFK.P2129Ends
import CriticalFK.P2128
import CriticalFK.P2127
import CriticalFK.K19

/-! P2247: over the crossed side the neighbour of a flag lies in the same sweep or terminal disk, or in a slice of the same ring (`mate`). Sweeps and terminal disks are the same inside, without exceptions (`inner_same`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 S03 P1856 P2051 P2129
open P2045 (Side)
open P865 (Adm request_eq isRing cut_of in_roots)

/-- The request of a sweep or of a terminal disk. -/
def Fan (r : MosaicRequest) : Prop := (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t

section one
variable {S : Scene}

/-- The central ring lies outside the disks of all callers. -/
theorem central_off (hF : S.Fit) {k i a b l j r} (H : Num S k i (.central a b)) (H' : Num S l j r) {t} (ht : Side (P1856.rawSides (pc S i (.central a b))) t)
    (hr : Real r) (hd : .inl t ∈ Cs S j r) : False := by
  obtain ⟨c, hc, h1⟩ := cons_sub ((adm hF).valid j r H'.2) hr hd
  obtain ⟨pair, hp⟩ := cut_of hc
  have h2 := H.side_whole hF ht ⟨P874.centre, rfl⟩
  unfold MosaicPiece.cell MosaicPiece.panel at h2
  simp only [request_eq] at h2
  exact (P874.central_split S.real.sample hp).2.2.2 _ _ t h2 (in_roots hp hc h1)

/-- **The neighbour over the crossed side.** -/
theorem mate (hF : S.Fit) {a c : Spot} {t : Fl S} (ha : S.flag a = some t) (hc : S.flag c = some (ST1.across S.map.1.val 1 t)) :
    ∃ i r j r', Num S a.1 i r ∧ Num S c.1 j r' ∧ ((Fan r ∧ a.1 = c.1) ∨ ((∃ x y, r = .central x y) ∧ ∃ x y, r' = .central x y) ∨
      (isRing r = true ∧ isRing r' = true ∧ r.address = r'.address ∧ (pc S i r).first = (pc S j r').first)) := by
  obtain ⟨i, r, H, g⟩ := num_of_flag ha
  obtain ⟨j, r', H', g'⟩ := num_of_flag hc
  refine ⟨i, r, j, r', H, H', ?_⟩
  by_cases h1 : ∃ x y, r = .central x y
  · by_cases h2 : ∃ x y, r' = .central x y
    · exact .inr (.inl ⟨h1, h2⟩)
    · have hn : ∀ x y, r' ≠ .central x y := fun x y h => h2 ⟨x, y, h⟩
      obtain ⟨x, y, rfl⟩ := h1
      refine (central_off hF H H' g (H'.real hF g' hn) ?_).elim
      have h3 := cons_flip.2 (H'.side_cons hF hn g')
      have h4 : tutteFlip S.map (.inl (ST1.across S.map.1.val 1 t)) = .inl t := congrArg Sum.inl (P70.across_involutive S.map.1.val 1 t)
      exact h4 ▸ h3
  · have hn : ∀ x y, r ≠ .central x y := fun x y h => h1 ⟨x, y, h⟩
    have h3 : .inl (ST1.across S.map.1.val 1 t) ∈ Cs S i r := cons_flip.2 (H.side_cons hF hn g)
    by_cases h2 : ∃ x y, r' = .central x y
    · obtain ⟨x, y, rfl⟩ := h2
      exact (central_off hF H' H g' (H.real hF g hn) h3).elim
    · have hn' : ∀ x y, r' ≠ .central x y := fun x y h => h2 ⟨x, y, h⟩
      by_cases hk : a.1 = c.1
      · obtain rfl : i = j := Option.some.inj (H.1.symm.trans (hk ▸ H'.1))
        obtain rfl : r = r' := Option.some.inj (H.2.symm.trans H'.2)
        rcases H.real hF g hn with h | h | h
        · exact .inl ⟨.inl h, hk⟩
        · exact .inl ⟨.inr h, hk⟩
        · exact .inr (.inr ⟨h, h, rfl, rfl⟩)
      · exact .inr (.inr (cons_meet hF H H' hk g g' h3 (H'.side_cons hF hn' g')))
end one

section two
variable {S S' : Scene}

/-- **Sweeps and terminal disks are the same inside.** -/
theorem inner_same (hF : S.Fit) (hF' : S'.Fit) (h : S.data = S'.data) {k r} (hr : request S k = some r) (hf : Fan r) {a c : Spot} (ha : a.1 = k) (hc : c.1 = k) {i : Fin 3}
    (hi : ∀ t, S.flag a = some t → i = side S t → ¬ Op S t ∧ ¬ Op S (opp S t)) : To S a i c ↔ To S' a i c := by
  have key : LocalRigid S S' 0 k → (To S a i c ↔ To S' a i c) := fun R => by
    obtain ⟨E, h1, h2⟩ := R.inner
    obtain rfl : E = ∅ := encard_eq_zero.1 (le_antisymm (by simpa using h1) bot_le)
    exact h2 a (notMem_empty _) ha c hc i hi
  rcases hf with ⟨x, t, u, rfl⟩ | ⟨x, t, rfl⟩
  · refine key ((P2128.rigid_iff S S').2 ?_)
    have hk := P2128.kc_same h k
    unfold P2128.kc at hk
    rw [hr, Option.map_some] at hk
    obtain ⟨r', hr', hk⟩ := Option.map_eq_some_iff.1 hk.symm
    obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 hk
    dsimp only at hk1 hk2
    obtain ⟨x', t', u', rfl⟩ : ∃ x' t' u', r' = .sweep x' t' u' := by
      cases r' <;> first | exact ⟨_, _, _, rfl⟩ | (exfalso; simp only [requestKind] at hk1; omega)
    obtain ⟨i, -, -, hp⟩ := P2128.piece_read hr
    obtain ⟨i', -, -, hp'⟩ := P2128.piece_read hr'
    obtain ⟨j, z, w, h1, h2, h3, h4, h5, H⟩ := P2128.sweep_read hF hp hr
    obtain ⟨j', z', w', h1', h2', h3', h4', h5', H'⟩ := P2128.sweep_read hF' hp' hr'
    have hd := P2128.data_sweep hF hF' h hr hr' hp hp'
    have hn := congrArg List.length hd
    rw [List.length_map, List.length_map] at hn
    have W := P2128.sweep_way hF.1.2 hF'.1.2 hk2.symm h1 h1' hd (by omega) h5 h5' h2 h3 h2' h3'
    have W' := P2128.sweep_way hF'.1.2 hF.1.2 hk2 h1' h1 hd.symm (by omega) h5' h5 h2' h3' h2 h3
    exact P2128.rigid_sweep H H' W.res W'.res
  · exact key (P2127.local_rigid hF hF' hF.1.2 hF'.1.2 h (K19.plain_of hF) (K19.plain_of hF') hr)
end two
end CriticalFK.P2247
