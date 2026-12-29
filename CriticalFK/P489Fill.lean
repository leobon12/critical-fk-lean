import CriticalFK.P489Home

/-! P489: everything the limit argument needs about one finite disk with its exploration and values on the pieces. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P489
open S03 Function I01 S08 S48 F14 R

/-- `f` has the values `g i` on the piece `i`; `x₀ i` is the value of the piece `i` if it is a point. -/
structure Filled (x : FDisk) (b : SideLengths) (w : List Step) (l : List (Piece x.1)) (c : ℕ → SideLengths)
    (g : ℕ → (P : Piece x.1) → DiskDart P.filling.2 → ℂ) (x₀ : ℕ → ℂ) (f : DiskDart x.1.2 → ℂ) : Prop where
  vf : VF x.1.2 f
  lens : ∀ i ≤ w.length, beforeLengths b (asSequence w) i = some (c i)
  steps : ∀ (i : ℕ) a, w[i]? = some a → lengthStep (c i) a = some (c (i+1))
  length : l.length = w.length + 1
  child : ∀ (i : ℕ) (P : Piece x.1) (a : Step), l[i]? = some P → w[i]? = some a → P.filling.1 = a.child
  emb : ∀ (i : ℕ) (P : Piece x.1), l[i]? = some P → Emb P.filling x.1 P.dart
  disj : ∀ (i j : ℕ) (P Q : Piece x.1) (a : DiskDart P.filling.2) (a' : DiskDart Q.filling.2), l[i]? = some P → l[j]? = some Q → P.dart a = Q.dart a' → i = j
  piece : ∀ (i : ℕ) (P : Piece x.1) (a : DiskDart P.filling.2), l[i]? = some P → f (P.dart a) = g i P a
  occ : ∀ i o a, OccAt x b w i o a → i ≤ w.length ∧ o.height ≤ (c i).get o.side
  home : ∀ i o a, OccAt x b w i o a → ∃ s : ℕ, ∃ P : Piece x.1, i ≤ s ∧ s ≤ w.length ∧ l[s]? = some P ∧
    (∀ m, i ≤ m → m ≤ s → ∃ o' a', OccAt x b w m o' a' ∧ dartVertex _ a' = dartVertex _ a) ∧
    ((s = w.length ∧ ∃ e, f a = g s P e) ∨ ∃ o' a' j, OccAt x b w s o' a' ∧ dartVertex _ a' = dartVertex _ a ∧
      w[s]? = some (.bridge o'.side j) ∧ (c s).get o'.side ≤ o'.height + j ∧
      f a = sv P.filling.2 (g s P) (x₀ s) (leaveIdx (c s) j o'.height o'.side))
  free : ∀ d, diskCrossed x.1.2 d → (∃ i : ℕ, ∃ P : Piece x.1, ∃ a, l[i]? = some P ∧ d = P.dart a) ∨
    ∃ s : ℕ, ∃ P : Piece x.1, ∃ t runs m a' v, w[s]? = some (.face t runs) ∧ l[s]? = some P ∧ 1 ≤ m ∧ m ≤ (runWord t runs).length ∧
      OccAt x b w (s+1) (outOcc (c s) runs.length (ct (runWord t runs) true m - 1) t) a' ∧
      v = sv P.filling.2 (g s P) (x₀ s) (P.filling.1 + 1 - ct (runWord t runs) false m) ∧
      ((f d = f a' ∧ f (diskFlip x.1.2 d) = v) ∨ (f d = v ∧ f (diskFlip x.1.2 d) = f a'))
  root : ∀ (hp : 0 < x.1.1) i, i < x.1.1 → ∃ o, OccAt x b w 0 o (slot x.1.2 hp i) ∧ occSlot b o = i

theorem sub_emb {T : Filling} {Q : Piece T} (h : Sub T Q) : Emb Q.filling T Q.dart where
  inj := h.inj
  flip a := (h.flip a).symm
  next a ha := (h.next a fun h' => ha (by obtain ⟨m, hm, e⟩ := h'.lt; exact ⟨m, hm, e⟩)).1.symm
  cross a := (h.cross a).symm

variable {x : FDisk} {b : SideLengths} {w : List Step} {l : List (Piece x.1)}

/-- The outer end of a link is an occurrence of the next state. -/
theorem outOcc_valid {c c' : SideLengths} {t : Side} {runs : List ℕ} (hc : lengthStep c (.face t runs) = some c') {m : ℕ}
    (h1 : 1 ≤ m) (h2 : m ≤ runs.length) :
    (outOcc c runs.length (m - 1) t).height ≤ c'.get (outOcc c runs.length (m - 1) t).side := by
  simp only [lengthStep] at hc
  split_ifs at hc with hlen
  obtain rfl := Option.some.inj hc
  cases t <;> simp only [outOcc, SideLengths.get, SideLengths.set] at hlen ⊢ <;> split_ifs <;> simp only <;> omega

theorem link_ct {t : Side} {runs : List ℕ} (h0 : 0 < runs.length) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ (runWord t runs).length) :
    1 ≤ ct (runWord t runs) true m ∧ ct (runWord t runs) true m ≤ runs.length := by
  constructor
  · have h3 : (runWord t runs)[0]? = some true := by
      have h1 : 0 < (ord t runs).length := by unfold ord; split_ifs <;> simpa using h0
      have : ∀ l : List ℕ, 0 < l.length → (word l)[0]? = some true := by
        intro l hl
        cases l with
        | nil => simp at hl
        | cons a l => simp [word]
      exact this _ h1
    have h4 : 0 < (runWord t runs).length := by omega
    have h5 := ct_succ true (⟨0, h4⟩ : Fin (runWord t runs).length)
    have h6 : (runWord t runs)[(⟨0, h4⟩ : Fin (runWord t runs).length)] = true := by
      have := (List.getElem?_eq_some_iff.1 h3).2; exact this
    rw [h6] at h5
    have := ct_mono (runWord t runs) true (show 0 + 1 ≤ m from h1)
    simp only [ite_true] at h5; omega
  · rw [← run_true t runs]; exact ct_mono _ _ h2

theorem bridge_uncrossed {T : Filling} {t : Side} {j : ℕ} {C E : Piece T} (h : Attach T (.bridge t j) C E) {d : DiskDart T.2}
    (hd : Exposed C E d) : ¬ diskCrossed T.2 d := by
  intro hc
  cases t
  · obtain ⟨-, E₀, r, e, -, -, hJ, h1, h2⟩ := h
    obtain ⟨y, rfl⟩ := e.surjective d
    rcases y with (a | a) | b
    · exact hd.1 a (h1 a).symm
    · obtain ⟨b, rfl⟩ := r.surjective a; exact hd.2 b (h2 b).symm
    · exact (hJ.2.2.1 (.inr b)).2 hc
  · obtain ⟨-, E₀, r, e, -, -, hJ, h1, h2⟩ := h
    obtain ⟨y, rfl⟩ := e.surjective d
    rcases y with (a | a) | b
    · obtain ⟨b, rfl⟩ := r.surjective a; exact hd.2 b (h2 b).symm
    · exact hd.1 a (h1 a).symm
    · exact (hJ.2.2.1 (.inr b)).2 hc

theorem exists_filled (h : Run x.1 (wholePiece x.1) b w l) (g : ℕ → (P : Piece x.1) → DiskDart P.filling.2 → ℂ) (x₀ : ℕ → ℂ)
    (hg : ∀ i P, l[i]? = some P → VF P.filling.2 (g i P)) : ∃ c f, Filled x b w l c g x₀ f := by
  obtain ⟨c, E, h⟩ := exists_track h
  have hT := Sub.whole x.1
  obtain ⟨f, h1, h2, h3⟩ := h.fill hT g x₀ hg 0 w.length 0 (by omega)
  have hv : VF x.1.2 f := by
    have hs := h.start
    generalize E 0 = E₀ at h1 hs
    subst hs; exact h1
  have hstep : ∀ i a, w[i]? = some a → ∃ hi : i < w.length, w[i] = a := fun i a ha => List.getElem?_eq_some_iff.1 ha
  refine ⟨c, f, hv, fun i hi => h.lens hi, ?_, h.length, ?_, fun i P hP => sub_emb (h.piece hT hP).2,
    fun i j P Q a a' hP hQ he => h.disj hT hP hQ he, fun i P a hP => h2 i (Nat.zero_le _) P hP a,
    fun i o a ho => ⟨((occ_iff h).1 ho).1, ((occ_iff h).1 ho).2.1⟩, ?_, ?_, ?_⟩
  · intro i a ha
    obtain ⟨hi, rfl⟩ := hstep i a ha
    obtain ⟨-, -, -, -, h4, -⟩ := h.step i hi
    exact h4
  · intro i P a hP ha
    obtain ⟨hi, rfl⟩ := hstep i a ha
    obtain ⟨C, E', h4, -, -, h5, -⟩ := h.step i hi
    obtain rfl := Option.some.inj (hP.symm.trans h4)
    exact h5
  · intro i o a ho
    obtain ⟨s, k1, k2, k3, k4⟩ := home h (w.length - i) i (by have := ((occ_iff h).1 ho).1; omega) o a ho
    rcases Nat.lt_or_ge s w.length with hs | hs
    · obtain ⟨C, E', e1, e2, e3, e4, e5⟩ := h.step s hs
      refine ⟨s, _, k1, k2, e1, k3, .inr ?_⟩
      obtain ⟨o', a', j, m1, m2, m3, m4⟩ := k4.resolve_left (by omega)
      refine ⟨o', a', j, m1, m2, m3, m4, ?_⟩
      obtain ⟨hs', m5⟩ := hstep _ _ m3
      obtain ⟨-, m6, m7⟩ := (occ_iff h).1 m1
      obtain ⟨d, m8, rfl⟩ := Option.map_eq_some_iff.1 m7
      rw [vf_eq hv m2.symm]
      exact (h3 s (Nat.zero_le _) hs C E' e1 e2).2.2.2.1 _ _ m5 _ m4 m6 d m8
    · obtain rfl : s = w.length := le_antisymm k2 hs
      obtain ⟨o', a', m1, m2⟩ := k3 _ k1 le_rfl
      obtain ⟨-, -, m7⟩ := (occ_iff h).1 m1
      obtain ⟨d, m8, rfl⟩ := Option.map_eq_some_iff.1 m7
      refine ⟨_, _, k1, k2, h.last, k3, .inl ⟨rfl, d, ?_⟩⟩
      rw [vf_eq hv m2.symm]; exact h2 _ (Nat.zero_le _) _ h.last d
  · intro d hd
    have key : ∀ n i, i + n = w.length → (∃ y, d = (E i).dart y) → (∃ i : ℕ, ∃ P : Piece x.1, ∃ a, l[i]? = some P ∧ d = P.dart a) ∨
        ∃ i, ∃ hi : i < w.length, ∃ (C E' : Piece (E i).filling) (y : DiskDart (E i).filling.2),
          l[i]? = some ((E i).under C) ∧ E (i+1) = (E i).under E' ∧ Exposed C E' y ∧ d = (E i).dart y := by
      intro n
      induction n with
      | zero =>
        rintro i hi ⟨y, hy⟩
        obtain rfl : i = w.length := hi
        exact .inl ⟨_, _, y, h.last, hy⟩
      | succ n ih =>
        rintro i hi ⟨y, rfl⟩
        have hi' : i < w.length := by omega
        obtain ⟨C, E', e1, e2, -⟩ := h.step i hi'
        by_cases hy : Exposed C E' y
        · exact .inr ⟨i, hi', C, E', y, e1, e2, hy, rfl⟩
        · unfold Exposed at hy
          rcases not_and_or.1 hy with hy | hy
          · push Not at hy
            obtain ⟨a, rfl⟩ := hy
            exact .inl ⟨i, _, a, e1, rfl⟩
          · push Not at hy
            obtain ⟨a, rfl⟩ := hy
            exact ih (i+1) (by omega) (by rw [e2]; exact ⟨a, rfl⟩)
    rcases key w.length 0 (by omega) (by rw [h.start]; exact ⟨d, rfl⟩) with h4 | ⟨s, hs, C, E', y, e1, e2, e3, rfl⟩
    · exact .inl h4
    right
    have hS := h.sub hT hs.le
    have hG := h3 s (Nat.zero_le _) hs C E' e1 e2
    obtain ⟨C₁, E₁, q1, q2, q3, -, q5⟩ := h.step s hs
    have hcr : diskCrossed (E s).filling.2 y := (hS.cross y).2 hd
    have hC₁ : ∀ P Q : Piece (E s).filling, (E s).under P = (E s).under Q → P = Q := by
      rintro ⟨P, u⟩ ⟨Q, v⟩ h
      simp only [Piece.under, Piece.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [show u = v from funext fun a => hS.inj (congrFun (eq_of_heq h) a)]
    obtain rfl := hC₁ _ _ (Option.some.inj (q1.symm.trans e1))
    obtain rfl := hC₁ _ _ (q2.symm.trans e2)
    rcases ha : w[s] with ⟨t, j⟩ | ⟨t, runs⟩
    · rw [ha] at q5
      exact absurd hcr (bridge_uncrossed q5 e3)
    · obtain ⟨m, d₁, d₂, m1, m2, m3, m4, m5⟩ := hG.2.2.2.2 t runs ha y e3 hcr
      rw [ha] at q3 q5
      obtain ⟨u1, u2⟩ := link_ct (t := t) q5.1 m1 m2
      have u3 := outOcc_valid q3 u1 u2
      set o := outOcc (c s) runs.length (ct (runWord t runs) true m - 1) t
      have hper : 0 < E₁.filling.1 := by
        have := h.per (s+1) hs
        rw [q2] at this
        change E₁.filling.1 = _ at this
        rw [this]; simp [SideLengths.perimeter]
      obtain ⟨e, he⟩ := bd_exists E₁.filling.2 hper (occSlot (c (s+1)) o)
      obtain ⟨a', v1, v2⟩ := occ_next h hs q2 u3 f ⟨e, he, rfl⟩
      rw [sv_some he] at m4
      have m4 : f ((E s).dart d₁) = f a' := m4.trans v2.symm
      refine ⟨s, _, t, runs, m, a', _, by rw [List.getElem?_eq_getElem hs, ha], q1, m1, m2, v1, rfl, ?_⟩
      have hfl : f (diskFlip x.1.2 ((E s).dart y)) = f ((E s).dart (diskFlip _ y)) := by rw [hS.flip]
      rw [hfl]
      rcases m3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨m4, m5⟩
      · exact .inr ⟨m5, m4⟩
  · intro hp i hi
    have hper := h.per 0 (Nat.zero_le _)
    have e0 : (E 0).filling.1 = x.1.1 := by rw [h.start]; rfl
    rw [e0, h.len0] at hper
    have key : ∀ o : Occurrence, o.height ≤ b.get o.side → occSlot b o = i →
        ∃ o, OccAt x b w 0 o (slot x.1.2 hp i) ∧ occSlot b o = i := fun o h4 h5 => by
      refine ⟨o, (occ_iff h).2 ⟨Nat.zero_le _, by rw [h.len0]; exact h4, ?_⟩, h5⟩
      rw [h.len0, h5, h.start]
      change (boundaryDart x.1.2 i).map id = _
      rw [slot_spec x.1.2 hp i]; rfl
    have hp' : b.perimeter = b.left + b.right + 2 := rfl
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact key ⟨.right, b.right⟩ le_rfl (by
        simp only [occSlot]; rw [show b.left + 2 + b.right = b.perimeter by omega, Nat.mod_self])
    rcases Nat.lt_or_ge i (b.left + 2) with h4 | h4
    · exact key ⟨.left, b.left + 1 - i⟩ (by simp only [SideLengths.get]; omega) (by simp only [occSlot]; omega)
    · exact key ⟨.right, i - (b.left + 2)⟩ (by simp only [SideLengths.get]; omega) (by
        simp only [occSlot]; rw [Nat.mod_eq_of_lt (by omega)]; omega)

end CriticalFK.P489
