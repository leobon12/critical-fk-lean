import CriticalFK.P1276Integral

/-! P1276: sizes and signs as measurable functions of strict ancestral paths. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1276
open S07 S48 P653

/-- Finite size product, using the measurable rank version even on exceptional paths. -/
def sizeM (v : List ℕ → CornerPath) : List ℕ → List ℕ → ℝ
  | _, [] => 1
  | a, i :: b => jumpSize (v a) (P908.rankM (v a) i) * sizeM v (a ++ [i]) b

/-- The sign test has the same fallback convention as `Negative`. -/
def negativeM (v : List ℕ → CornerPath) : List ℕ → List ℕ → Prop
  | _, [] => True
  | a, i :: b => ¬ positiveJump (v a) (P908.rankM (v a) i) ∧ negativeM v (a ++ [i]) b

lemma measurable_rankedSize (i : ℕ) :
    Measurable fun v : CornerPath => jumpSize v (P908.rankM v i) :=
  P564.measurable_varying (fun n => P156.measurable_jumpSize n) (P908.measurable_rankM i)

lemma measurable_rankedHeight (i : ℕ) :
    Measurable fun v : CornerPath => P156.lj (P908.rankM v i) v :=
  P564.measurable_varying (fun n => P156.measurable_lj n) (P908.measurable_rankM i)

lemma measurable_sizeM : ∀ b a, Measurable fun v => sizeM v a b
  | [], _ => measurable_const
  | i :: b, a =>
    ((measurable_rankedSize i).comp (measurable_pi_apply a)).mul (measurable_sizeM b _)

lemma measurableSet_negativeM : ∀ b a, MeasurableSet {v | negativeM v a b}
  | [], _ => MeasurableSet.univ
  | i :: b, a => by
    change MeasurableSet ({v | ¬ positiveJump (v a) (P908.rankM (v a) i)} ∩
      {v | negativeM v (a ++ [i]) b})
    apply MeasurableSet.inter _ (measurableSet_negativeM b _)
    have mh : Measurable fun v : List ℕ → CornerPath =>
        P156.lj (P908.rankM (v a) i) (v a) :=
      (measurable_rankedHeight i).comp (measurable_pi_apply a)
    have hs : MeasurableSet {v : List ℕ → CornerPath |
        0 < P156.lj (P908.rankM (v a) i) (v a)} :=
      measurableSet_lt measurable_const mh
    have he : {v : List ℕ → CornerPath |
        ¬ positiveJump (v a) (P908.rankM (v a) i)} =
        {v : List ℕ → CornerPath | 0 < P156.lj (P908.rankM (v a) i) (v a)}ᶜ := by
      ext v
      exact not_congr (P156.positive_lj _ _)
    rw [he]
    exact hs.compl

/-- No multiplicativity of real powers is needed, so every real exponent is allowed. -/
def massM (p : ℝ) (a b : List ℕ) (v : List ℕ → CornerPath) : ℝ≥0∞ :=
  if negativeM v a b then ENNReal.ofReal (sizeM v a b ^ p) else 0

lemma measurable_massM (p : ℝ) (a b : List ℕ) : Measurable (massM p a b) :=
  Measurable.ite (measurableSet_negativeM b a)
    ((measurable_sizeM b a).pow_const p).ennreal_ofReal measurable_const

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  {T : TreeSpace Ω} {Φ : FanSpace T Z}

lemma negative_cons (z : Z) (a b : List ℕ) (i : ℕ) : Negative Φ z a (i :: b) ↔
    ¬ positiveJump (Φ.path z a) (bySize (Φ.path z a) i) ∧ Negative Φ z (a ++ [i]) b := by
  have h0 : Φ.positive z (a ++ [i]) = false ↔
      ¬ positiveJump (Φ.path z a) (bySize (Φ.path z a) i) := by
    simp [FanSpace.positive]
  rw [← h0]
  constructor
  · intro h
    refine ⟨h [i] (by simp) (by simp), fun c hc hb => ?_⟩
    simpa using h (i :: c) (by simp) (by simpa using hb)
  · rintro ⟨h1, h2⟩ c hc hb
    cases c with
    | nil => exact absurd rfl hc
    | cons j c =>
      obtain ⟨rfl, hb'⟩ := List.cons_prefix_cons.1 hb
      by_cases h : c = []
      · subst h; exact h1
      · simpa using h2 c h hb'

/-- Agreement only needs paths strictly above the destination, including for empty lists. -/
lemma reads_eq {z : Z} (hz : ∀ c, Φ.path z c ∈ P660.RankSet)
    (v : List ℕ → CornerPath) : ∀ b a : List ℕ,
    (∀ c, c <+: b → c ≠ b → v (a ++ c) = Φ.path z (a ++ c)) →
    sizeM v a b = Φ.sizeFrom z a b ∧ (negativeM v a b ↔ Negative Φ z a b)
  | [], a, _ => by
    refine ⟨rfl, ?_⟩
    have hn : Negative Φ z a [] := fun c hc hb => absurd (List.prefix_nil.1 hb) hc
    simp [negativeM, hn]
  | i :: b, a, h => by
    have h0 : v a = Φ.path z a := by
      simpa using h [] List.nil_prefix (by simp)
    have ht : ∀ c, c <+: b → c ≠ b →
        v ((a ++ [i]) ++ c) = Φ.path z ((a ++ [i]) ++ c) := by
      intro c hc hn
      simpa using h (i :: c) (by simpa using hc) (by simpa using hn)
    obtain ⟨hs, hn⟩ := reads_eq hz v b (a ++ [i]) ht
    constructor
    · rw [sizeM, h0, ← P908.bySize_eq (hz a), hs]
      rfl
    · rw [negativeM, h0, ← P908.bySize_eq (hz a), hn, negative_cons]

/-- Extend a strict history by a fixed zero path; these added coordinates are never read. -/
def extendHistory (a : List ℕ) (h : History a) (c : List ℕ) : CornerPath :=
  if hc : c <+: a ∧ c ≠ a then h ⟨c, hc⟩ else (0, ⟨fun _ => 0, IsCadlag.const⟩)

lemma measurable_extendHistory (a : List ℕ) : Measurable (extendHistory a) := by
  apply measurable_pi_iff.mpr
  intro c
  by_cases hc : c <+: a ∧ c ≠ a
  · simpa only [extendHistory, dite_eq_left hc] using (measurable_pi_apply (⟨c, hc⟩ : Ancestor a))
  · simpa only [extendHistory, dite_eq_right hc] using
      (measurable_const : Measurable fun _ : History a =>
        ((0, ⟨fun _ => 0, IsCadlag.const⟩) : CornerPath))

theorem MassReadout_of : MassReadout := by
  intro p Ω Z _ _ T Φ hΦ a b
  refine ⟨fun h => massM p a b (extendHistory (a ++ b) h),
    (measurable_massM p a b).comp (measurable_extendHistory _), ?_⟩
  filter_upwards [P908.paths_ae hΦ] with z hz
  have he : ∀ c, c <+: b → c ≠ b →
      extendHistory (a ++ b) (history Φ (a ++ b) z) (a ++ c) = Φ.path z (a ++ c) := by
    intro c hc hn
    have hp : a ++ c <+: a ++ b ∧ a ++ c ≠ a ++ b :=
      ⟨(List.prefix_append_right_inj a).mpr hc, by simpa using hn⟩
    simp only [extendHistory, dite_eq_left hp, history]
  obtain ⟨hs, hn⟩ := reads_eq (fun c => (hz c).2)
    (extendHistory (a ++ b) (history Φ (a ++ b) z)) b a he
  simp only [massM, mass, hs, hn]

end CriticalFK.P1276
#print axioms CriticalFK.P1276.MassReadout_of
