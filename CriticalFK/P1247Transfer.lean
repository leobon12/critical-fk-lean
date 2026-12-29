import CriticalFK.P1247Flip

/-! P1247: `FlipLaw` for the first system and `Exterior` for the second one give `Transfer`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10 P801 P1065 P1207

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

theorem Holds.mono {T : WallSystem} {R : S10.Wall} {r : Side} {D D' : Window} {ch : Bool}
    (h : closure (points D) ⊆ closure (points D')) (hD : Holds T R r D' ch) : Holds T R r D ch := by
  cases ch
  · exact (image_mono h).trans hD
  · obtain ⟨Z, u, h1, h2, h3⟩ := hD
    exact ⟨Z, u, h1, h2, (image_mono h).trans h3⟩

theorem holds_iff {W : ℕ → Window} (hW : ∀ C O : Set ℂ, IsCompact C → IsOpen O → C ⊆ O →
      ∃ j, C ⊆ points (W j) ∧ closure (points (W j)) ⊆ O) {T : WallSystem} {R : S10.Wall}
    (hT : ValidSystem false T) (hR : Occurs T R) {r : Side} {O : Set ST3.Sphere}
    (hp : pole ∉ closure O) {V : Window} (hV : points V = pt ⁻¹' O) (ch : Bool) :
    (∃ j, V ∈ Sub (W j) ∧ Holds T R r (W j) ch) ↔
      if ch then Enclosed T R r O else closure O ⊆ R.side r := by
  have hc : IsCompact (closure (points V)) := hV ▸ bounded_of_pole hp
  have hb : Bornology.IsBounded (points V) := hc.isBounded.subset subset_closure
  have key : ∀ (Z : S10.Wall) (u : Side), Occurs T Z →
      ((∃ j, V ∈ Sub (W j) ∧ pt '' closure (points (W j)) ⊆ Z.side u) ↔
        closure O ⊆ Z.side u) := by
    intro Z u hZ
    rw [closure_sub_iff hp, ← hV]
    constructor
    · rintro ⟨j, h1, h2⟩
      exact (h1.2.trans subset_closure).trans (image_subset_iff.1 h2)
    · intro h
      obtain ⟨j, h1, h2⟩ := hW _ _ hc
        ((P209.side_open (P202.valid_of hT hZ) u).preimage P209.hcoe.continuous) h
      exact ⟨j, ⟨hb, h1⟩, image_subset_iff.2 h2⟩
  cases ch
  · exact key R r hR
  · constructor
    · rintro ⟨j, h1, Z, u, h2, h3, h4⟩
      exact ⟨Z, u, h2, h3, (key Z u h2.1).1 ⟨j, h1, h4⟩⟩
    · rintro ⟨Z, u, h2, h3, h4⟩
      obtain ⟨j, h1, h5⟩ := (key Z u h2.1).2 h4
      exact ⟨j, h1, Z, u, h2, h3, h5⟩

variable {ρ σ : Measure WallSample} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

theorem ae_fst (hρ : ρ.map Prod.fst = auxiliaryLaw) {p : WallSample → Prop}
    (h : ∀ᵐ x ∂ρ, p x) : ∀ᵐ y ∂fullPair ρ σ, p (fstS y) :=
  ae_of_ae_map measurable_fstS.aemeasurable (by rw [fullPair_fst hρ]; exact h)

theorem ae_snd (hσ : σ.map Prod.fst = auxiliaryLaw) {p : WallSample → Prop}
    (h : ∀ᵐ x ∂σ, p x) : ∀ᵐ y ∂fullPair ρ σ, p (sndS y) :=
  ae_of_ae_map measurable_sndS.aemeasurable (by rw [fullPair_snd hσ]; exact h)

theorem two_step {s : Bool} (c : ℝ) :
    |c + (if s then 2 else -2) * heightGap - c| = 2 * heightGap := by
  have := heightGap_pos
  cases s
  · rw [abs_of_nonpos] <;> simp <;> linarith
  · rw [abs_of_nonneg] <;> simp <;> linarith

/-- **The transfer.** -/
theorem transfer_of {a b : ST3.Sphere} (hρ : ρ.map Prod.fst = auxiliaryLaw)
    (hσ : σ.map Prod.fst = auxiliaryLaw) (vS : ∀ᵐ x ∂ρ, ValidSystem false x.2)
    (vT : ∀ᵐ x ∂σ, ValidSystem false x.2) (hF : FlipLaw a ρ) (hE : Exterior b σ) :
    Transfer a b ρ σ := by
  intro hyp
  have hpos := heightGap_pos
  obtain ⟨E, U, K, F, V, P, X, o, t, c, hm, hs, hcov, hlaw⟩ := hF
  choose G R hG1 hG2 hG3 using hE
  obtain ⟨W, hWs, hW⟩ := P1150.exists_stable_family
  choose M w mM mw hMm hMw hMoff using fun r i j e ch =>
    hG3 r i (W j) (hWs j).1 (hWs j).2 e ch
  let e : ℕ → Bool → ℝ := fun n s => c n + (if s then 2 else -2) * heightGap
  let A : ℕ → Side → ℕ → Bool → Bool → Set Pair := fun n r i s ch =>
    {y | ∃ j, V n (fstS y) ∈ Sub (W j) ∧ (K n (fstS y), y.2.2) ∈ M r i j (e n s) ch}
  let Om : ℕ → Bool → Set WallSample := fun n s => if s then E n ∩ U n else E n \ U n
  have hOm : ∀ n s x, x ∈ Om n s ↔ x ∈ E n ∧ (x ∈ U n ↔ s = true) := by
    intro n s x; cases s <;> simp [Om]
  have mOm : ∀ n s, MeasurableSet (Om n s) := by
    intro n s; cases s
    · exact (hm n).1.diff (hm n).2.1
    · exact (hm n).1.inter (hm n).2.1
  -- equal probabilities
  have heq : ∀ n r i s ch, fullPair ρ σ {y | fstS y ∈ Om n true ∧ y ∈ A n r i s ch} =
      fullPair ρ σ {y | fstS y ∈ Om n false ∧ y ∈ A n r i s ch} := by
    intro n r i s ch
    refine flip_eq (H := fun x L j => x ∈ G r i ∧ AngularTrace L (sideChart (R r i x) r) (e n s) ∧
      Holds x.2 (R r i x) r (W j) ch) hρ hσ (hm n).1 (hm n).2.1 (hm n).2.2.1 (hm n).2.2.2.1
      (hm n).2.2.2.2 ?_ (hlaw n) hW (fun j => mM r i j (e n s) ch) (fun j => mw r i j (e n s) ch)
      ?_ (ae_all_iff.2 fun j => hMm r i j (e n s) ch) (ae_all_iff.2 fun j => hMw r i j (e n s) ch)
      (fun j => hMoff r i j (e n s) ch)
    · filter_upwards [hs] with x hx hxE
      obtain ⟨h1, -, -, -, -, h2, h3, -, -, h4⟩ := hx n hxE
      exact ⟨h1, h3 ▸ bounded_of_pole h2, h4⟩
    · exact fun x L i' j h h' => ⟨h'.1, h'.2.1, h'.2.2.mono h⟩
  -- the meaning of the events
  have hread : ∀ᵐ y ∂fullPair ρ σ, ∀ n r i s ch, fstS y ∈ E n → (y ∈ A n r i s ch ↔
      sndS y ∈ G r i ∧ AngularTrace (K n (fstS y)) (sideChart (R r i (sndS y)) r) (e n s) ∧
      if ch then Enclosed y.2.2 (R r i (sndS y)) r ((X n (fstS y)).side (o n (fstS y)))
        else closure ((X n (fstS y)).side (o n (fstS y))) ⊆ (R r i (sndS y)).side r) := by
    have hMm' : ∀ᵐ x ∂σ, ∀ r i j n s ch, ∀ L, IsRealLift x.1 L →
        ((L, x.2) ∈ M r i j (e n s) ch ↔ x ∈ G r i ∧
          AngularTrace L (sideChart (R r i x) r) (e n s) ∧ Holds x.2 (R r i x) r (W j) ch) := by
      have : Countable Side := by
        exact Function.Injective.countable (f := fun s : Side => match s with
          | .left => true | .right => false) (by intro a b; cases a <;> cases b <;> simp)
      simp only [ae_all_iff (ι := Side), ae_all_iff (ι := ℕ), ae_all_iff (ι := Bool)]
      exact fun r i j n s ch => hMm r i j (e n s) ch
    have hG1' : ∀ᵐ x ∂σ, ∀ r i, x ∈ G r i → Occurs x.2 (R r i x) := by
      filter_upwards [hG1 .left, hG1 .right] with x h1 h2 r i hi
      cases r
      · exact (h1 i hi).1
      · exact (h2 i hi).1
    filter_upwards [ae_fst (σ := σ) hρ hs, ae_snd (ρ := ρ) hσ hMm', ae_snd (ρ := ρ) hσ hG1',
      ae_snd (ρ := ρ) hσ vT] with y h1 h2 h3 h4 n r i s ch hE
    obtain ⟨hl, -, -, -, -, hp, hV, -⟩ := h1 n hE
    have h5 : ∀ j, (K n (fstS y), y.2.2) ∈ M r i j (e n s) ch ↔ _ := fun j =>
      h2 r i j n s ch _ hl
    simp only [A, mem_ofPred_eq, h5]
    constructor
    · rintro ⟨j, h6, h7, h8, h9⟩
      exact ⟨h7, h8, (holds_iff hW h4 (h3 r i h7) hp hV ch).1 ⟨j, h6, h9⟩⟩
    · rintro ⟨h7, h8, h9⟩
      obtain ⟨j, h6, h10⟩ := (holds_iff hW h4 (h3 r i h7) hp hV ch).2 h9
      exact ⟨j, h6, h7, h8, h10⟩
  have hsub : ∀ n r i s s', {y | fstS y ∈ Om n s' ∧ y ∈ A n r i s true} ≤ᵐ[fullPair ρ σ]
      {y | fstS y ∈ Om n s' ∧ y ∈ A n r i s false} := by
    intro n r i s s'
    filter_upwards [hread] with y hy hyA
    refine ⟨hyA.1, ?_⟩
    have hE := ((hOm _ _ _).1 hyA.1).1
    obtain ⟨h1, h2, Z, u, h3, h4, h5⟩ := (hy n r i s true hE).1 hyA.2
    exact (hy n r i s false hE).2 ⟨h1, h2, h5.trans h4⟩
  -- the child with the other label is enclosed
  have hgood : ∀ n r i s, {y | fstS y ∈ Om n (!s) ∧ y ∈ A n r i s false} ≤ᵐ[fullPair ρ σ]
      {y | fstS y ∈ Om n (!s) ∧ y ∈ A n r i s true} := by
    intro n r i s
    filter_upwards [hread, hyp, ae_fst (σ := σ) hρ hs, ae_snd (ρ := ρ) hσ (hG1 r)]
      with y hy h0 h1 h2 hyA
    refine ⟨hyA.1, ?_⟩
    obtain ⟨hE, hU⟩ := (hOm _ _ _).1 hyA.1
    obtain ⟨h3, h4, h5⟩ := (hy n r i s false hE).1 hyA.2
    obtain ⟨g1, g2, g3, g4, g5, g6, -, g8, g9, -⟩ := h1 n hE
    obtain ⟨g10, g11⟩ := h2 i h3
    refine (hy n r i s true hE).2 ⟨h3, h4, h0 (K n (fstS y)) _ _ _ _ _ _ _ _ _
      ⟨g2, g10, g3, g11, g4, g5, h5, g6, g1, g8, h4, g9, two_step _, ?_⟩ ?_⟩
    · by_cases hx : fstS y ∈ U n <;> simp only [hx, ite_true, ite_false]
      · exact two_step (s := true) _
      · exact two_step (s := false) _
    · by_cases hx : fstS y ∈ U n
      · have : s = false := by simpa using hU.1 hx
        subst this
        simp only [hx, ite_true, e]
        intro h; simp at h; linarith
      · have : s = true := by
          by_contra hn
          exact hx (hU.2 (by simpa using hn))
        subst this
        simp only [hx, ite_false, e]
        intro h; simp at h; linarith
  have hall : ∀ n r i s, ∀ᵐ y ∂fullPair ρ σ, fstS y ∈ Om n s → y ∈ A n r i s false →
      y ∈ A n r i s true := by
    intro n r i s
    have hle : fullPair ρ σ {y | fstS y ∈ Om n s ∧ y ∈ A n r i s false} ≤
        fullPair ρ σ {y | fstS y ∈ Om n s ∧ y ∈ A n r i s true} := by
      have h1 := measure_mono_ae (hgood n r i s)
      cases s
      · rwa [Bool.not_false, heq, heq] at h1
      · rwa [Bool.not_true, ← heq, ← heq] at h1
    have mA : MeasurableSet {y | fstS y ∈ Om n s ∧ y ∈ A n r i s true} := by
      refine (measurable_fstS (mOm n s)).inter ?_
      have : A n r i s true = ⋃ j, {y | V n (fstS y) ∈ Sub (W j) ∧
          (K n (fstS y), y.2.2) ∈ M r i j (e n s) true} := by ext y; simp [A]
      rw [this]
      exact .iUnion fun j => (((hm n).2.2.2.2.comp measurable_fstS)
        (measurable_closure_sub (W j))).inter
        ((((hm n).2.2.1.comp measurable_fstS).prodMk measurable_snd.snd) (mM r i j (e n s) true))
    have h2 := ae_eq_of_ae_subset_of_measure_ge (hsub n r i s s) hle mA.nullMeasurableSet
      (measure_ne_top _ _)
    filter_upwards [h2] with y hy h3 h4
    exact ((iff_of_eq hy).2 ⟨h3, h4⟩).2
  have hall' : ∀ᵐ y ∂fullPair ρ σ, ∀ n i s, fstS y ∈ Om n s →
      (y ∈ A n .left i s false → y ∈ A n .left i s true) ∧
      (y ∈ A n .right i s false → y ∈ A n .right i s true) := by
    simp only [ae_all_iff (ι := ℕ), ae_all_iff (ι := Bool)]
    intro n i s
    filter_upwards [hall n .left i s, hall n .right i s] with y h1 h2 h3
    exact ⟨h1 h3, h2 h3⟩
  filter_upwards [hyp, hread, hall', ae_fst (σ := σ) hρ hs, ae_fst (σ := σ) hρ hcov,
    ae_fst (σ := σ) hρ vS, ae_snd (ρ := ρ) hσ vT, ae_snd (ρ := ρ) hσ (hG2 .left),
    ae_snd (ρ := ρ) hσ (hG2 .right)] with y h0 hy h1 h2 h3 hvS hvT h4 h5
    m Q R' Y s r u c' e' f' hp
  by_cases hne : f' ≠ e'
  · exact h0 m Q R' Y s r u c' e' f' hp hne
  rw [not_not] at hne
  subst hne
  obtain ⟨n, hE, rfl, rfl, rfl, rfl⟩ := h3 Q Y s u hp.base hp.avoidsA hp.child hp.inside hp.off_pole
  obtain ⟨g1, g2, g3, g4, g5, g6, -, g8, g9, -⟩ := h2 n hE
  obtain ⟨j, rfl⟩ := lifts_shift hp.lift g1
  have hPv := P202.valid_of hvS g2
  have hRv := P202.valid_of hvT hp.other
  have hXv := P202.valid_of hvS g4.1
  let s : Bool := decide (fstS y ∈ U n)
  have hOms : fstS y ∈ Om n s := (hOm _ _ _).2 ⟨hE, by simp [s]⟩
  have hes : (if fstS y ∈ U n then (2 : ℝ) else -2) = if s then 2 else -2 := by
    by_cases hx : fstS y ∈ U n <;> simp [s, hx]
  have hf : f' = e n s + (j : ℝ) * commonPeriod := by
    have := P205.trace_unique hp.trace_child (trace_side hXv g9 _)
    rw [this, hes]
  have htr : AngularTrace (K n (fstS y)) (sideChart R' r) (e n s) := by
    have := trace_side hRv hp.trace_other (-((j : ℝ) * commonPeriod))
    rwa [shift_back, hf, add_neg_cancel_right] at this
  obtain ⟨i, hi, hRi⟩ : ∃ i, sndS y ∈ G r i ∧ R r i (sndS y) = R' := by
    cases r
    · exact h4 R' hp.other hp.avoidsB
    · exact h5 R' hp.other hp.avoidsB
  have hA : y ∈ A n r i s false := (hy n r i s false hE).2 ⟨hi, hRi ▸ htr, hRi ▸ hp.closed⟩
  have hA' : y ∈ A n r i s true := by
    cases r
    · exact (h1 n i s hOms).1 hA
    · exact (h1 n i s hOms).2 hA
  have := ((hy n r i s true hE).1 hA').2.2
  rw [hRi] at this
  exact this

end CriticalFK.P1247
