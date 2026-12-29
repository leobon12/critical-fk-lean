import CriticalFK.P1439Net

/-! P1439: the cycle without logarithm, and the inside of its simple curve. -/
noncomputable section
open Set Topology unitInterval
open QuantumZipper.CA.Topo (HasLogOn hasLogOn_of_arc circleLoop)
open scoped Classical
namespace CriticalFK.P1439

/-- Two logarithms agree at the common points after one shift. -/
theorem glue_shift {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) {L M : ℂ → ℂ}
    (hL : ContinuousOn L A) (hM : ContinuousOn M B) (eL : ∀ z ∈ A, Complex.exp (L z) = id z)
    (eM : ∀ z ∈ B, Complex.exp (M z) = id z) (c : ℂ) (hc : ∀ z ∈ A, z ∈ B → L z - M z = c) :
    HasLogOn id (A ∪ B) := by
  by_cases h : ∃ z ∈ A, z ∈ B
  · obtain ⟨p, hpA, hpB⟩ := h
    have he : Complex.exp c = 1 := by
      rw [← hc p hpA hpB, Complex.exp_sub, eL p hpA, eM p hpB, div_self]
      rw [← eL p hpA]; exact Complex.exp_ne_zero _
    refine P112.log_glue hA hB hL (l' := fun z => M z + c) (hM.add continuousOn_const) eL ?_ ?_
    · intro z hz; rw [Complex.exp_add, he, mul_one, eM z hz]
    · intro z hz hz'; rw [← hc z hz hz']; ring
  · exact P112.log_glue hA hB hL hM eL eM fun z hz hz' => (h ⟨z, hz, hz'⟩).elim

theorem glue_point {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (h : HasLogOn id A)
    (h' : HasLogOn id B) {p : ℂ} (hp : ∀ z ∈ A, z ∈ B → z = p) : HasLogOn id (A ∪ B) := by
  obtain ⟨L, hL, eL⟩ := h
  obtain ⟨M, hM, eM⟩ := h'
  exact glue_shift hA hB hL hM eL eM (L p - M p) fun z hz hz' => by rw [hp z hz hz']

theorem path_log {x y : ℂ} (p : Path x y) (hp : Function.Injective p) (h0 : ∀ t, p t ≠ 0) :
    HasLogOn id (range p) := by
  have hr : p.extend '' Icc 0 1 = range p := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (Path.extend_apply p ht).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, Path.extend_apply p t.2⟩
  rw [← hr]
  refine hasLogOn_of_arc p.continuous_extend.continuousOn ?_ continuousOn_id ?_
  · intro s hs t ht h
    rw [Path.extend_apply p hs, Path.extend_apply p ht] at h
    exact congrArg Subtype.val (hp h)
  · rw [hr]; rintro _ ⟨t, rfl⟩; exact h0 t

variable {D ι : Type} {N : Net D ι}

theorem Net.tr_mono {E F : Set D} (h : E ⊆ F) : N.tr E ⊆ N.tr F := biUnion_subset_biUnion_left h

/-- A set of edges without logarithm contains a simple cycle without logarithm. -/
theorem Net.exists_cycle [Finite D] (F : Finset ι)
    (h0 : ∀ a, N.k a ∈ F → ∀ t, N.e a t ≠ 0)
    (hF : ¬ HasLogOn id (N.tr {b | N.k b ∈ F})) :
    ∃ a l, N.Arc (N.e a 1) (N.e a 0) l ∧ (∀ b ∈ l, N.k b ≠ N.k a) ∧
      (∀ b ∈ a :: l, N.k b ∈ F) ∧ ¬ HasLogOn id (N.tr {b | b ∈ a :: l}) := by
  induction F using Finset.induction_on with
  | empty => exact (hF ⟨0, by simp [Net.tr], by simp [Net.tr]⟩).elim
  | insert i F hi ih =>
    by_cases hlog : HasLogOn id (N.tr {b | N.k b ∈ F})
    swap
    · obtain ⟨a, l, h1, h2, h3, h4⟩ := ih (fun b hb => h0 b (Finset.mem_insert_of_mem hb)) hlog
      exact ⟨a, l, h1, h2, fun b hb => Finset.mem_insert_of_mem (h3 b hb), h4⟩
    by_cases hia : ∃ a, N.k a = i
    swap
    · refine (hF ?_).elim
      have : {b | N.k b ∈ insert i F} = {b | N.k b ∈ F} := by
        ext b; simp only [mem_ofPred_eq, Finset.mem_insert]
        exact or_iff_right fun h => hia ⟨b, h⟩
      rwa [this]
    obtain ⟨a, rfl⟩ := hia
    have hset : N.tr {b | N.k b ∈ insert (N.k a) F} = N.tr {b | N.k b ∈ F} ∪ range (N.e a) := by
      ext z
      simp only [mem_union, N.mem_tr, mem_ofPred_eq, Finset.mem_insert]
      constructor
      · rintro ⟨b, hb | hb, t, rfl⟩
        · right
          rcases N.k_eq a b hb.symm with rfl | rfl
          · exact ⟨t, rfl⟩
          · rw [← N.rf]; exact ⟨t, rfl⟩
        · exact .inl ⟨b, hb, t, rfl⟩
      · rintro (⟨b, hb, h⟩ | ⟨t, h⟩)
        · exact ⟨b, .inr hb, h⟩
        · exact ⟨a, .inl rfl, t, h⟩
    rw [hset] at hF
    have hca : IsClosed (range (N.e a)) := (isCompact_range (N.e a).continuous).isClosed
    -- the edge meets the others only at its ends
    have hends : ∀ z ∈ N.tr {b | N.k b ∈ F}, z ∈ range (N.e a) → z = N.e a 0 ∨ z = N.e a 1 := by
      rintro z hz ⟨s, rfl⟩
      obtain ⟨b, hb, t, h⟩ := N.mem_tr.1 hz
      have hk : N.k a ≠ N.k b := fun h => hi (h ▸ hb)
      rcases (N.meet a b hk s t h.symm).1 with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    by_cases hr : Relation.ReflTransGen (N.Step {b | N.k b ∈ F}) (N.e a 1) (N.e a 0)
    · obtain ⟨l, hl, hlF⟩ := N.exists_arc hr
      refine ⟨a, l, hl, fun b hb h => hi (h ▸ hlF b hb), ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hlF b hb)
      intro hC
      apply hF
      obtain ⟨L, hL, eL⟩ := hlog
      obtain ⟨M, hM, eM⟩ := hC
      have hsub : range (N.e a) ⊆ N.tr {b | b ∈ a :: l} := fun z hz =>
        N.mem_tr.2 ⟨a, by simp, hz⟩
      refine glue_shift (N.closed _) hca hL (hM.mono hsub) eL (fun z hz => eM z (hsub hz))
        (L (N.e a 0) - M (N.e a 0)) ?_
      have hv : L (N.e a 1) - M (N.e a 1) = L (N.e a 0) - M (N.e a 0) := by
        by_cases hne : l = []
        · subst hne
          rcases hl.head with ⟨-, h⟩ | ⟨b, l', h, -⟩
          · rw [h]
          · simp at h
        · obtain ⟨p, -, hp⟩ := hl.curve hne
          have hs1 : range p ⊆ N.tr {b | N.k b ∈ F} := hp ▸ N.tr_mono hlF
          have hs2 : range p ⊆ N.tr {b | b ∈ a :: l} :=
            hp ▸ N.tr_mono fun b hb => List.mem_cons_of_mem _ hb
          exact P112.log_diff (isPreconnected_range p.continuous) (hL.mono hs1) (hM.mono hs2)
            (fun w hw => by rw [eL w (hs1 hw), eM w (hs2 hw)]) ⟨0, p.source⟩ ⟨1, p.target⟩
      intro z hz hz'
      rcases hends z hz hz' with rfl | rfl
      · rfl
      · exact hv
    · -- the two ends are not joined by the other edges: no obstruction arises
      refine (hF ?_).elim
      let R : ℂ → Prop := Relation.ReflTransGen (N.Step {b | N.k b ∈ F}) (N.e a 1)
      have hne : N.e a 0 ≠ N.e a 1 := fun h => hr (h ▸ .refl)
      let E₁ : Set D := {b | N.k b ∈ F ∧ R (N.e b 0)}
      let E₂ : Set D := {b | N.k b ∈ F ∧ ¬ R (N.e b 0)}
      have hE₁ : ∀ b ∈ E₁, R (N.e b 1) := fun b hb => hb.2.tail ⟨b, hb.1, rfl, rfl⟩
      have hE₂ : ∀ b ∈ E₂, ¬ R (N.e b 1) := fun b hb h =>
        hb.2 (h.tail ⟨N.f b, by rw [mem_ofPred_eq, N.kf]; exact hb.1, N.flip0 b, N.flip1 b⟩)
      have hdisj : ∀ z ∈ N.tr E₁, z ∉ N.tr E₂ := by
        intro z h1 h2
        obtain ⟨b, hb, s, rfl⟩ := N.mem_tr.1 h1
        obtain ⟨c, hc, t, h⟩ := N.mem_tr.1 h2
        have hk : N.k b ≠ N.k c := by
          intro hk
          rcases N.k_eq b c hk with rfl | rfl
          · exact hc.2 hb.2
          · exact hc.2 (by rw [N.flip0]; exact hE₁ b hb)
        have hm := N.meet b c hk s t h.symm
        have hb' : R (N.e b s) := by
          rcases hm.1 with rfl | rfl
          · exact hb.2
          · exact hE₁ b hb
        rw [← h] at hb'
        rcases hm.2 with rfl | rfl
        · exact hc.2 hb'
        · exact hE₂ c hc hb'
      have hun : N.tr {b | N.k b ∈ F} ∪ range (N.e a) = (N.tr E₂ ∪ range (N.e a)) ∪ N.tr E₁ := by
        have : N.tr {b | N.k b ∈ F} = N.tr E₁ ∪ N.tr E₂ := by
          ext z; simp only [mem_union, N.mem_tr]
          constructor
          · rintro ⟨b, hb, h⟩
            by_cases hR : R (N.e b 0)
            · exact .inl ⟨b, ⟨hb, hR⟩, h⟩
            · exact .inr ⟨b, ⟨hb, hR⟩, h⟩
          · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
            · exact ⟨b, hb.1, h⟩
            · exact ⟨b, hb.1, h⟩
        rw [this]; ext z; simp only [mem_union]; tauto
      have hs₁ : N.tr E₁ ⊆ N.tr {b | N.k b ∈ F} := N.tr_mono fun b hb => hb.1
      have hs₂ : N.tr E₂ ⊆ N.tr {b | N.k b ∈ F} := N.tr_mono fun b hb => hb.1
      have mono : ∀ {S}, S ⊆ N.tr {b | N.k b ∈ F} → HasLogOn id S := fun hS =>
        let ⟨L, hL, eL⟩ := hlog; ⟨L, hL.mono hS, fun z hz => eL z (hS hz)⟩
      have hend : ∀ z, (∃ b, N.k b ∈ F ∧ ∃ t, N.e b t = z) → z ∈ range (N.e a) →
          z = N.e a 0 ∨ z = N.e a 1 := fun z hz => hends z (N.mem_tr.2 hz)
      -- an end of the edge which lies on `E₁` or `E₂` is an end there
      have hat : ∀ b, N.k b ∈ F → ∀ s t, N.e b t = N.e a s → t = 0 ∨ t = 1 := by
        intro b hb s t h
        exact (N.meet b a (fun h => hi (h ▸ hb)) t s h).1
      rw [hun]
      refine glue_point ((N.closed _).union hca) (N.closed _) (glue_point (N.closed _) hca
        (mono hs₂) (path_log (N.edge a) (N.edge_injective hne)
          (h0 a (Finset.mem_insert_self _ _))) (p := N.e a 0) ?_)
        (mono hs₁) (p := N.e a 1) ?_
      · intro z hz hz'
        rcases hends z (hs₂ hz) hz' with h | rfl
        · exact h
        · exfalso
          obtain ⟨b, hb, t, h⟩ := N.mem_tr.1 hz
          rcases hat b hb.1 1 t h with rfl | rfl
          · exact hb.2 (h ▸ .refl)
          · exact hE₂ b hb (h ▸ .refl)
      · rintro z (hz | hz) hz'
        · exact (hdisj z hz' hz).elim
        · rcases hends z (hs₁ hz') hz with rfl | h
          · exfalso
            obtain ⟨b, hb, t, h⟩ := N.mem_tr.1 hz'
            rcases hat b hb.1 0 t h with rfl | rfl
            · exact hr (h ▸ hb.2)
            · exact hr (h ▸ hE₁ b hb)
          · exact h

/-- The cycle is drawn by one simple closed curve. -/
theorem Net.cycle_curve {a : D} {l : List D} (h : N.Arc (N.e a 1) (N.e a 0) l)
    (hk : ∀ b ∈ l, N.k b ≠ N.k a) :
    ∃ c : C(I, ℂ), c 0 = c 1 ∧ InjOn c (Iio (1 : I)) ∧ range c = N.tr {b | b ∈ a :: l} := by
  have key : ∀ c : C(I, ℂ), (∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) →
      InjOn c (Iio (1 : I)) := by
    intro c hc s hs t ht hst
    rcases hc s t hst with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact (ne_of_lt ht h).elim
    · exact (ne_of_lt hs h).elim
  by_cases hl : l = []
  · subst hl
    rcases h.head with ⟨-, he⟩ | ⟨b, l', h', -⟩
    · exact ⟨N.e a, he.symm, key _ (N.inj a), by simp [Net.tr]⟩
    · simp at h'
  · obtain ⟨p, hp, hr⟩ := h.curve hl
    have hne : N.e a 0 ≠ N.e a 1 := by
      rcases h.head with ⟨h', -⟩ | ⟨b, l', rfl, hb⟩
      · exact (hl h').elim
      · rw [hb]; exact (h.last b (by simp)).symm
    have hh : ∀ s t, N.edge a s = p t → (s = 1 ∧ t = 0) ∨ (True ∧ s = 0 ∧ t = 1) := by
      intro s t hst
      have hm : p t ∈ N.tr {b | b ∈ l} := hr ▸ mem_range_self t
      obtain ⟨b, hb, r, hbr⟩ := N.mem_tr.1 hm
      rcases (N.meet a b (hk b hb).symm s r (hst.trans hbr.symm)).1 with rfl | rfl
      · exact .inr ⟨trivial, rfl, hp (hst.symm.trans p.target.symm)⟩
      · exact .inl ⟨rfl, hp (hst.symm.trans p.source.symm)⟩
    refine ⟨((N.edge a).trans p).toContinuousMap, ?_, key _ fun s t hst => ?_, ?_⟩
    · exact ((N.edge a).trans p).source.trans ((N.edge a).trans p).target.symm
    · rcases trans_simple (N.edge a) p True (N.edge_injective hne) hp hh s t hst with h | h
      · exact .inl h
      · exact .inr h.2
    · change range ((N.edge a).trans p) = _
      rw [Path.trans_range, hr]
      ext z; simp [Net.tr, Net.edge]

end CriticalFK.P1439
