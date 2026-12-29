import CriticalFK.P581Aux
import CriticalFK.P581Sep

/-! P581: from the limit facts at one base to its witness near the limit reading (pp. 197--198). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

section Selection
variable {d : ℕ} {g : ApertureReading d} {κ : Fin (2*d)}

theorem nearHelper_spec (h : nearHelper g = some κ) : (g.helper κ).seedDistance = 0 := by
  unfold nearHelper at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  exact (Nat.find_spec h1).choose_spec

theorem interfering_none (h : interferingHelper g = none) (hn : nearHelper g = some κ) :
    ∀ k < κ, (g.helper k).consumption ≠ 0 := by
  intro k hk h0
  unfold interferingHelper at h
  split_ifs at h with h1
  exact h1 ⟨k.1,k.2,h0,κ,hn,hk⟩

theorem interfering_some (h : interferingHelper g = some κ) : ∀ k < κ, (g.helper k).consumption ≠ 0 := by
  intro k hk h0
  unfold interferingHelper at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  obtain ⟨-,j,hj,hlt⟩ := (Nat.find_spec h1).choose_spec
  exact Nat.find_min h1 hk ⟨k.2,h0,j,hj,lt_trans hk hlt⟩

end Selection

/-- What the statements of Section 10 say on the limit reading at base `a`. -/
structure Facts (x : PassageArray c.moment) (a : Fin c.moment) : Prop where
  core : S20.SingularCore (x 0 a).main ∨ S20.FiniteCore (x 0 a).main
  halves : S20.FiniteCore (x 0 a).main → ∀ b, S20.TangentDip (x 0 a).main b ∨ S20.TangentPositive (x 0 a).main b
  aperture : S20.ExactlyOnePositive (x 0 a).main → (passageOf (x 0 a)).crossingDistance = ∞ ∧
    ((passageOf (x 0 a)).exteriorMargin = 0 ∨ S20.Protected (passageOf (x 0 a))) ∧
    (passageOf (x 0 a)).transfer ≠ .none
  interference : S20.ExactlyOnePositive (x 0 a).main → S20.Protected (passageOf (x 0 a)) →
    (passageOf (x 0 a)).transfer ≠ .initialWall →
    ((passageOf (x 0 a)).accessible = true ∧ (passageOf (x 0 a)).helperStartOffset = 0 ∧
      (passageOf (x 0 a)).helperStartPerimeter = ∞) ∨
    ((passageOf (x 0 a)).earlierConsumption = true ∧ (∀ e, (passageOf (x 0 a)).sourceDistances e = ∞) ∧
      (passageOf (x 0 a)).ladderError < ∞)
  helper : (passageOf (x 0 a)).accessible = true → S20.Protected (passageOf (x 0 a)) →
    (passageOf (x 0 a)).helperStartPerimeter = ∞ ∧ (passageOf (x 0 a)).helperStartOffset = 0 ∧
    (S20.SingularCore (passageOf (x 0 a)).helper ∨ S20.FiniteCore (passageOf (x 0 a)).helper ∧
      (passageOf (x 0 a)).helperExecutedTime = ∞ ∧
        ((∃ e, S20.TangentPositive (passageOf (x 0 a)).helper ⟨e,true⟩) ∨
          S20.HelperTwoDips (passageOf (x 0 a)).helper))
  dips : ¬ S20.FourDips (x 0 a).main
  uncharged : ¬ S20.UnchargedProtected (passageOf (x 0 a))
  zero : ∀ b e k, S20.FiniteCore (x 0 a).main → S20.TangentPositive (x 0 a).main b →
    dst e a b k 0 x = 0 ∨ dst e a b k 0 x = ∞

/-- A witness at base `a`; an auxiliary one belongs to a protected half and reads an actual charge. -/
def Settled (s : ℕ → S20.LargeParameters) (x : PassageArray c.moment) (a : Fin c.moment) (K : ℕ) (L α : ℝ)
    (p : ℕ × Point c) : Prop := ∃ (tag : S21.WitnessTag c.moment) (q : ℤ),
  S21.WitnessHolds (obs s p) (shells s p) L 1 1 α a (probe p) (assigned K p) tag q ∧
    ∀ bit g, tag = .auxiliary bit g → Prot x a bit ∧ Reads s p a bit g

theorem settled (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s) {x : PassageArray c.moment}
    (hx : (near c buffers s interval x).NeBot) {a : Fin c.moment} (h : Facts x a) (K : ℕ) (L : ℝ) {α : ℝ}
    (hα : 0 < α) : ∀ᶠ p in near c buffers s interval x, Settled s x a K L α p := by
  rcases h.core with hS | hF
  · filter_upwards [wit_singular (buffers := buffers) (interval := interval) hs x a hS K L α] with p hp
    exact ⟨_,_,hp,by simp⟩
  have hhalf := h.halves hF
  by_cases h2 : ∃ b b', b ≠ b' ∧ S20.TangentPositive (x 0 a).main b ∧ S20.TangentPositive (x 0 a).main b'
  · obtain ⟨b,b',hne,hT,hT'⟩ := h2
    filter_upwards [wit_two (interval := interval) hb hs x a hF hT hT' hne K L α] with p hp
    exact ⟨_,_,hp,by simp⟩
  obtain ⟨b,hT⟩ : ∃ b, S20.TangentPositive (x 0 a).main b := by
    by_contra hn
    exact h.dips ⟨hF, fun b => (hhalf b).resolve_right fun h' => hn ⟨b,h'⟩⟩
  have hE : ∃ b, S20.TangentPositive (x 0 a).main b ∧ ∀ b', b' ≠ b → S20.TangentDip (x 0 a).main b' :=
    ⟨b,hT,fun b' hne => (hhalf b').resolve_right fun h' => h2 ⟨b',b,hne,h',hT⟩⟩
  have hone : S20.ExactlyOnePositive (x 0 a).main := ⟨hF,hE⟩
  obtain rfl : positiveHalf (x 0 a).main = b := by
    by_contra hne
    refine h2 ⟨_,b,hne,?_,hT⟩
    unfold positiveHalf; rw [dite_eq_left_of_eq_true (eq_true hE)]
    exact hE.choose_spec.1
  obtain ⟨a1,a2,a3⟩ := h.aperture hone
  rcases a2 with a2 | a2
  · have hm : ∀ k, (lim x a (positiveHalf (x 0 a).main)).margin k = 0 := fun k =>
      le_antisymm ((le_iSup (fun k => (lim x a (positiveHalf (x 0 a).main)).margin k) k).trans (le_of_eq a2))
        zero_le
    filter_upwards [wit_link (interval := interval) hb hs x a hF hT a3 hm K (L := L) α] with p ⟨j,q,hp⟩
    exact ⟨_,_,hp,by simp⟩
  have hnw : (passageOf (x 0 a)).transfer ≠ .initialWall := fun h' => h.uncharged ⟨hone,a2,Or.inl h'⟩
  have hprot : Prot x a (positiveHalf (x 0 a).main) := ⟨a3,hnw,a2,a1⟩
  have fin : (∀ᶠ p in near c buffers s interval x, ∃ g, Reads s p a (positiveHalf (x 0 a).main) g ∧
      S21.WitnessHolds (obs s p) (shells s p) L 1 1 α a (probe p) (assigned K p)
        (.auxiliary (positiveHalf (x 0 a).main) g) 0) →
      ∀ᶠ p in near c buffers s interval x, Settled s x a K L α p := by
    intro h'
    filter_upwards [h'] with p ⟨g,h3,h4⟩
    refine ⟨_,_,h4,fun bit g' he => ?_⟩
    obtain ⟨rfl,rfl⟩ := S21.WitnessTag.auxiliary.inj he
    exact ⟨hprot,h3⟩
  have hzero : ∀ {k}, ((lim x a (positiveHalf (x 0 a).main)).helper k).consumption ≠ 0 →
      ((lim x a (positiveHalf (x 0 a).main)).helper k).consumption = ∞ := fun {k} hk =>
    (h.zero _ true k hF hT).resolve_left hk
  refine fin ?_
  rcases h.interference hone a2 hnw with ⟨hacc,-,-⟩ | ⟨hear,hsrc,hlad⟩
  · obtain ⟨h3,-,h4⟩ := h.helper hacc a2
    have h5 := hacc
    unfold passageOf at h5
    dsimp only at h5
    rw [Bool.and_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h5
    obtain ⟨⟨-,h5⟩,h6⟩ := h5
    cases hn : nearHelper (lim x a (positiveHalf (x 0 a).main)) with
    | none =>
      exfalso
      change ((nearHelper (lim x a (positiveHalf (x 0 a).main))).map _ |>.getD noReading).available = true at h5
      rw [hn] at h5
      simp [noReading] at h5
    | some κ =>
      have e : ((nearHelper (lim x a (positiveHalf (x 0 a).main))).map
          (lim x a (positiveHalf (x 0 a).main)).helper).getD noReading =
            (lim x a (positiveHalf (x 0 a).main)).helper κ := by rw [hn]; rfl
      have e1 : (passageOf (x 0 a)).helper = ((lim x a (positiveHalf (x 0 a).main)).helper κ).record :=
        congrArg HelperReading.record e
      have e2 : (passageOf (x 0 a)).helperStartPerimeter =
          ((lim x a (positiveHalf (x 0 a).main)).helper κ).perimeter := congrArg HelperReading.perimeter e
      refine wit_origin hb hs hF hT (κ := κ) ((congrArg HelperReading.available e).symm.trans h5)
        (fun k hk => hzero (interfering_none h6 hn k hk)) (e2.symm.trans h3) (nearHelper_spec hn) ?_ K L hα
      rw [← e1]
      rcases h4 with h4 | ⟨h4,-,h7 | h7⟩
      · exact Or.inl h4
      · exact Or.inr ⟨h4,h7⟩
      · exact absurd ⟨hone,a2,Or.inr ⟨hacc,h7⟩⟩ h.uncharged
  · obtain ⟨κ,hκ⟩ := Option.isSome_iff_exists.1 hear
    have e : ((interferingHelper (lim x a (positiveHalf (x 0 a).main))).map
          (lim x a (positiveHalf (x 0 a).main)).helper).getD noReading =
            (lim x a (positiveHalf (x 0 a).main)).helper κ := by
      change interferingHelper (lim x a (positiveHalf (x 0 a).main)) = some κ at hκ
      rw [hκ]; rfl
    have e1 : (passageOf (x 0 a)).sourceDistances = ((lim x a (positiveHalf (x 0 a).main)).helper κ).source :=
      congrArg HelperReading.source e
    have e2 : (passageOf (x 0 a)).ladderError = ((lim x a (positiveHalf (x 0 a).main)).helper κ).ladder :=
      congrArg HelperReading.ladder e
    rw [e2] at hlad
    exact wit_obstruct hb hs hF hT (κ := κ) hx (fun k hk => hzero (interfering_some hκ k hk))
      (fun i => by rw [← e1]; exact hsrc i) ((h.zero _ false κ hF hT).resolve_right hlad.ne) K L α

end CriticalFK.P581
