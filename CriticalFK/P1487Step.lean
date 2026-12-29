import CriticalFK.P1487Cut
import CriticalFK.P1498Unique
import CriticalFK.P1282Lifting
import CriticalFK.P1283

/-! P1487: `P579.Splits` against `I01.EmbeddedStep`: each splitting is drawn, and the next polygon is determined. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1487
open I01 S03 ST1 P490 P506 P579

variable {n : ℕ+} {M : ST1.Decorated n}

theorem isom_cast {T : S08.Filling} {k : ℕ} (h : T.1 = k) {α : Type} {f g : α → α} {P : α → Prop} {r : α} :
    DiskIsomorphism (h ▸ T.2) f g P r ↔ DiskIsomorphism T.2 f g P r := by
  rcases T with ⟨t, T⟩
  dsimp only at h
  subst h
  rfl

theorem join_isom {T : S08.Filling} {α : Type} {f g : α → α} {P : α → Prop} {r : α} {e : α ≃ DiskDart T.2}
    (h : S48.IsJoin T f g P r e) : DiskIsomorphism T.2 f g P r := by
  refine ⟨e.symm, fun a => ?_, fun a => ?_, fun a => ?_, ?_, fun i hi => ?_⟩
  · rw [e.symm_apply_eq, h.1, e.apply_symm_apply]
  · rw [e.symm_apply_eq, h.2.1, e.apply_symm_apply]
  · rw [h.2.2.1, e.apply_symm_apply]
  · rw [h.2.2.2 0 (pos_of_dart (e r))]; simp
  · rw [h.2.2.2 i hi]; simp

theorem bridge_assembly {T D E : EmbeddedDisk M} (hT : DiskGeometry T) (h : EmbeddedBridge T.rootState D E)
    {A B : S08.Filling} (hA : D.filling = A) (hB : E.filling = B) :
    ∃ h : T.filling.1 = A.1 + B.1 + 2, BridgeAssembly A.2 B.2 (h ▸ T.filling.2) := by
  subst hA; subst hB
  refine ⟨(bridge_cut hT h).1.symm, ?_⟩
  obtain ⟨e, hj, -⟩ := h
  exact (isom_cast _).2 (join_isom (P1284.active_join hT.injective hj))

theorem reroot_is {D E : EmbeddedDisk M} {i : ℕ} (h : EmbeddedReroot D E i) :
    ∃ A : Disk E.filling.1, D.filling = ⟨_, A⟩ ∧ I01.IsReroot A E.filling.2 i := by
  obtain ⟨h1, -, -, h⟩ := h
  rcases D with ⟨⟨p, D⟩, f, a, b⟩
  rcases E with ⟨⟨q, E⟩, g, a', b'⟩
  dsimp only at h1 h ⊢
  subst h1
  refine ⟨D, rfl, ?_⟩
  unfold I01.IsReroot
  split_ifs at h ⊢ with h0
  · cases h; rfl
  · obtain ⟨r, e, hr, he, hf, hn, hc, -⟩ := h
    refine ⟨r, hr, e, hf, hn, hc, he, fun m _ => ?_⟩
    obtain ⟨x, hx, hxr⟩ := Option.map_eq_some_iff.1 he
    have h2 := P487.bd_iter E hx m
    rw [Nat.zero_add] at h2
    have hs : Function.Semiconj e (diskNext E) (diskNext D) := hn
    rw [h2, Option.map_some, (hs.iterate_right m).eq, hxr]

theorem step_splits {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (h : EmbeddedStep T g C E) :
    Splits T.filling g C.filling E.filling := by
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨hj, h⟩ := h
    exact ⟨hj, bridge_assembly hT h rfl rfl⟩
  · obtain ⟨hj, D, hr, h⟩ := h
    obtain ⟨A, hA, hr⟩ := reroot_is hr
    obtain ⟨h1, h2⟩ := bridge_assembly hT h hA rfl
    exact ⟨hj, A, h1, h2, hr⟩
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨A, hA, hr⟩ := reroot_is hr
    obtain ⟨hk, hsum, hper, e, hj, -⟩ := h
    have h1 := join_isom (P1284.active_join hT.injective hj)
    refine ⟨A, ?_, hr⟩
    rcases D with ⟨F, f, a, b⟩
    dsimp only at hA
    subst hA
    exact ⟨hk, hsum, hper, h1⟩

theorem splits_unique {T C E E' : S08.Filling} {g : F14.Step} (h : Splits T g C E) (h' : Splits T g C E') : E = E' := by
  rcases E with ⟨q, E⟩
  rcases E' with ⟨q', E'⟩
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨-, h1, h2⟩ := h
    obtain ⟨-, h1', h2'⟩ := h'
    exact (P1498.bridge_unique h2 h2' ((P1498.sigma_cast h1 T.2).symm.trans (P1498.sigma_cast h1' T.2))).2
  · obtain ⟨-, D, h1, h2, h3⟩ := h
    obtain ⟨-, D', h1', h2', h3'⟩ := h'
    have h4 := (P1498.bridge_unique h2 h2' ((P1498.sigma_cast h1 T.2).symm.trans (P1498.sigma_cast h1' T.2))).1
    cases h4
    exact congrArg (Sigma.mk q) (P503.isReroot_unique h3 h3')
  · obtain ⟨D, h2, h3⟩ := h
    obtain ⟨D', h2', h3'⟩ := h'
    have hp : 0 < T.1 := by
      obtain ⟨-, -, -, e, -⟩ := h2
      exact pos_of_dart (e.symm (.inl (.inr false)))
    have h4 := (P1498.face_unique hp h2 h2').2.2
    cases h4
    exact congrArg (Sigma.mk q) (P503.isReroot_unique h3 h3')

theorem step_exists {T : EmbeddedDisk M} {C E : S08.Filling} {g : F14.Step} (hT : DiskGeometry T)
    (h : Splits T.filling g C E) : ∃ c e : EmbeddedDisk M, c.filling = C ∧ EmbeddedStep T g c e := by
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨hj, h1, h2⟩ := h
    obtain ⟨f, g, t, u, -, -, h3⟩ := P1282.bridge_lifting n M C.1 E.1 C.2 E.2 T h1 ((isom_cast h1).1 h2) hT
    exact ⟨_, _, rfl, hj, h3⟩
  · obtain ⟨hj, D, h1, h2, h3⟩ := h
    obtain ⟨f, g, t, u, hf, -, h4⟩ := P1282.bridge_lifting n M E.1 C.1 D C.2 T h1 ((isom_cast h1).1 h2) hT
    obtain ⟨f', -, h5⟩ := P1282.reroot_lifting n M E.1 D E.2 f t T.blue _ hf h3
    exact ⟨⟨⟨C.1, C.2⟩, g, u, T.blue⟩, ⟨⟨E.1, E.2⟩, f', t, T.blue⟩, rfl, hj, _, h5, h4⟩
  · obtain ⟨D, h2, h3⟩ := h
    obtain ⟨f, g, d, u, -, hg, h4⟩ := P1283.faceLifting_of n M C.1 E.1 C.2 D T s runs h2 hT
    obtain ⟨g', -, h5⟩ := P1283.rerootLifting_of n M E.1 D E.2 _ g u T.blue h3 hg
    exact ⟨⟨⟨C.1, C.2⟩, f, d, !T.blue⟩, ⟨⟨E.1, E.2⟩, g', u, T.blue⟩, rfl, _, h5, h4⟩

/-- Everything about one drawn step. -/
theorem step_facts {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (h : EmbeddedStep T g C E) :
    Cut T C E ∧ (E.filling.1 : ℤ) = T.filling.1 + g.increment ∧
    ∀ i j : ℕ, 1 ≤ i → i < T.filling.1 → 1 ≤ j → j < E.filling.1 →
      (j : ℤ) = i + (if g.side = .left then g.increment else 0) → T.slotTrace i = E.slotTrace j := by
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨rfl, h⟩ := h
    obtain ⟨hp, hc, -, hs, -⟩ := bridge_cut hT h
    refine ⟨hc, by simp only [F14.Step.increment]; omega, fun i j h1 h2 h3 h4 hij => ?_⟩
    simp only [F14.Step.increment, F14.Step.side, ite_true] at hij
    rw [hs j h4]; congr 1; omega
  · obtain ⟨rfl, D, hr, h⟩ := h
    obtain ⟨hp, -, hc, -, hs⟩ := bridge_cut hT h
    have he := hr.1
    refine ⟨hc.reroot hr, by simp only [F14.Step.increment]; omega, fun i j h1 h2 h3 h4 hij => ?_⟩
    simp only [F14.Step.side, reduceCtorEq, ite_false] at hij
    obtain rfl : j = i := by omega
    obtain ⟨-, -, -, h5⟩ := reroot_dart hr (by omega)
    rw [h5 j h4, show j + (E.filling.1 - 1) = (j - 1) + D.filling.1 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), hs (j - 1) (by omega)]
    congr 1; omega
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨hc, hs⟩ := face_cut hT h
    have he := hr.1
    obtain ⟨hk, -, hp, -⟩ := h
    refine ⟨hc.reroot hr, by simp only [F14.Step.increment]; omega, fun i j h1 h2 h3 h4 hij => ?_⟩
    obtain ⟨-, -, -, h5⟩ := reroot_dart hr (by omega)
    have h6 := hs (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h6
    rw [h6, h5 j h4]
    congr 1
    cases s
    · simp only [F14.Step.increment, F14.Step.side, ite_true] at hij
      simp only [ringRoot, ite_true, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [F14.Step.side, reduceCtorEq, ite_false] at hij
      simp only [ringRoot, reduceCtorEq, ite_false]
      rw [he, Nat.add_mod_mod, show j + (runs.length + D.filling.1 - 2) = (runs.length - 1 + (i - 1)) + D.filling.1 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end CriticalFK.P1487
