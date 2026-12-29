import CriticalFK.P1471Stand
import CriticalFK.P560Subtrees

/-! P1471: every caller below an entry of a chart has a `Site` in the tree, or there is none from some size on. So whether the caller e lies strictly
below the entry settles from some size on, along every rope; the answer depends on tree and marks only. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1471
open I01 S08 P1153 P1159 P560
open P1822 (entryAt)

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}

/-- **Every caller below an entry has a place in the tree.** -/
theorem stand (K : Line c P x t H m) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) :
    (∀ᶠ j in atTop, entryAt c b i a (x j) (P j) m = none) ∨
      ∃ l v f θ, Site P x t H (fun j => entryAt c b i a (x j) (P j) m) l v f θ := by
  by_cases hT : TermIndex c (some b) i
  · obtain ⟨l, v, f, θ, h1, h2, h3, h4, h5⟩ := term_stand K hT
    cases a with
    | nil =>
      refine .inr ⟨l, v, f, θ, h1, h2, h3, ?_⟩
      filter_upwards [h4] with j ⟨d, ca, z, q1, q2, q3, q4, q5⟩
      refine ⟨d, z, by simp only [entryAt, q1, Option.bind_some, descendCaller], ?_, q4, q5⟩
      unfold P872.before at q3
      simp only [requestState, q2, Option.bind_eq_bind, Option.bind_some]
      split_ifs at q3 ⊢ with h0
      · exact q3
      · exact q3
    | cons r a =>
      obtain ⟨n, hn⟩ := h5 r
      obtain ⟨v', S⟩ := site_full K.good (E := fun j => entryAt c b i (r :: a) (x j) (P j) m) (l := P560.below (P873.child l n) a) (by
        filter_upwards [hn] with j ⟨d, e, q1, q2, q3⟩
        simp only [entryAt, q1, Option.bind_some, descendCaller, q2, P560.finiteCaller_below, q3])
      exact .inr ⟨_, v', _, _, S⟩
  · rcases sweep_stand K hT with h | ⟨l, h⟩
    · exact .inl (h.mono fun j hj => by simp only [entryAt, hj, Option.bind_none])
    · obtain ⟨v', S⟩ := site_full K.good (E := fun j => entryAt c b i a (x j) (P j) m) (l := P560.below l a)
        (h.mono fun j hj => by simp only [entryAt, hj, P560.finiteCaller_below])
      exact .inr ⟨_, v', _, _, S⟩

theorem Line.settles (K : Line c P x t H m) (b : Fin c.blocks) (i : ℕ) (a e : S12.Address) :
    (∀ᶠ j in atTop, P1822.Under c b i a (x j) (P j) m e) ∨ ∀ᶠ j in atTop, ¬ P1822.Under c b i a (x j) (P j) m e := by
  rcases stand K b i a with h | ⟨l, v, f, θ, S⟩
  · refine .inr (h.mono fun j hj => ?_)
    rintro ⟨d, d', h1, -⟩
    rw [hj] at h1; cases h1
  · by_cases he : e ∈ Region x l f
    · exact .inl ((S.region K.good e).1 he)
    · exact .inr ((S.region K.good e).2 he)

end

variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks}

theorem shift_ev {Q : ℕ → Prop} (N : ℕ) : (∀ᶠ j in atTop, Q (j + N)) ↔ ∀ᶠ j in atTop, Q j := by
  conv_rhs => rw [← map_add_atTop_eq_nat N]
  rfl

/-- **Below the entry or not settles**, along every rope. -/
theorem Rope.settles (h : Rope c P x t m) (b : Fin c.blocks) (i : ℕ) (a e : S12.Address) :
    (∀ᶠ j in atTop, P1822.Under c b i a (x j) (P j) m e) ∨ ∀ᶠ j in atTop, ¬ P1822.Under c b i a (x j) (P j) m e := by
  obtain ⟨N, hN⟩ := h.line
  exact ((hN fun j => (h.chain.track.place _).some).settles b i a e).imp (shift_ev (Q := fun j => P1822.Under c b i a (x j) (P j) m e) N).1
    (shift_ev (Q := fun j => ¬ P1822.Under c b i a (x j) (P j) m e) N).1

/-- **Two ropes with one tree and the same marks agree.** -/
theorem agree (h : Rope c P x t m) (h' : Rope c P' x' t m) (b : Fin c.blocks) (i : ℕ) (a e : S12.Address)
    (h1 : ∀ᶠ j in atTop, P1822.Under c b i a (x j) (P j) m e) : ∀ᶠ j in atTop, P1822.Under c b i a (x' j) (P' j) m e := by
  have hm : Rope c (P1819.mix P P') (P1819.mix x x') t m := ⟨h.chain.mix h'.chain, h.off⟩
  rcases hm.settles b i a e with h2 | h2
  · exact (P1822.odd_atTop.eventually h2).mono fun n hn => by simpa only [P1822.mix_odd] using hn
  · obtain ⟨n, h3, h4⟩ := ((P1822.even_atTop.eventually h2).and h1).exists
    simp only [P1822.mix_even] at h3
    exact absurd h4 h3

end CriticalFK.P1471
#print axioms CriticalFK.P1471.agree
