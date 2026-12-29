import CriticalFK.P1498Step
import CriticalFK.P578Plan

/-! Law of a prefix of the targeted exploration: `P578.Gap1`. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1498
open CriticalFK.I01 F14 S03 P503 P578

theorem slot_moves {p x p' x' : ℕ} {g : Step} (h : Moves p x g p' x') :
    slotDestination p x [g] = some (1,x') := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  obtain ⟨i,rfl⟩ : ∃ i, x = i+1 := ⟨x-1, by omega⟩
  obtain ⟨i',rfl⟩ : ∃ i, x' = i+1 := ⟨x'-1, by omega⟩
  rcases g with ⟨_ | _, j⟩ | ⟨_ | _, r⟩ <;> simp [inc, Step.side, Step.increment] at h3 h4
  · simp only [slotDestination]
    rw [ite_eq_right (by omega), show i+1-(j+2) = i'+1 by omega]; rfl
  · simp only [slotDestination]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega),
      show i+1 = i'+1 by omega]; rfl
  · simp only [slotDestination]
    rw [show i+1+r.length-2 = i'+1 by omega]; rfl
  · simp only [slotDestination]
    rw [Nat.mod_eq_of_lt (by omega), show i+1 = i'+1 by omega]; rfl

theorem steps_split {T C N : S08.Filling} {x x' n : ℕ} {g : Step} {c : List Bool}
    (h : TargetSplit T (c.headD false) x g C N) (hs : slotDestination T.1 x [g] = some (1,x')) :
    (targetedSteps (n+1) T x c).1 = (g,C) :: (targetedSteps n N x' (c.drop (uses g))).1 := by
  have H : ∃ w : Step × S08.Filling × S08.Filling,
      TargetSplit T (c.headD false) x w.1 w.2.1 w.2.2 := ⟨(g,C,N),h⟩
  have he : H.choose = (g,C,N) := by
    obtain ⟨e1,e2,e3⟩ := split_unique H.choose_spec h
    exact Prod.ext e1 (Prod.ext e2 e3)
  rw [targetedSteps, dite_eq_left H]
  simp only [he, hs]
  cases g <;> simp [uses]

/-- The tapes on which the exploration of `T` begins with `w`, for all sufficient fuels. -/
def good (T : S08.Filling) (x : ℕ) (w : List Move) : Set (List Bool) :=
  {c | ∀ n, 2 * P73.diskEdges T.2 < n → w <+: (targetedSteps n T x c).1}

def tape (m : ℕ) : Measure (List Bool) := (Measure.pi fun _ : Fin m => I01.coinLaw).map List.ofFn

instance (m : ℕ) : IsProbabilityMeasure (tape m) := by
  constructor
  rw [tape, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ,
    measure_univ]

theorem coin_atom (b : Bool) : I01.coinLaw {b} = 1/2 := P504.coin_singleton b

theorem tape_succ (m : ℕ) (b : Bool) (S : Set (List Bool)) :
    (1/2) * tape m S ≤ tape (m+1) {c | c.headD false = b ∧ c.drop 1 ∈ S} := by
  rw [tape, tape, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
    Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => I01.coinLaw) 0
  have h2 : (List.ofFn ⁻¹' {c : List Bool | c.headD false = b ∧ c.drop 1 ∈ S} :
      Set (Fin (m+1) → Bool)) = MeasurableEquiv.piFinSuccAbove (fun _ => Bool) 0 ⁻¹'
        ({b} ×ˢ (List.ofFn ⁻¹' S)) := by
    ext u
    simp [MeasurableEquiv.piFinSuccAbove, List.ofFn_succ]
    exact fun _ => Iff.rfl
  rw [h2, h.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet, Measure.prod_prod,
    coin_atom]

/-- Lower bound for all tapes which are long enough. -/
def least (T : S08.Filling) (x : ℕ) (w : List Move) : ℝ≥0∞ :=
  ⨅ m, ⨅ _ : diskLoops T.2 ≤ m, tape m (good T x w)

theorem least_step {p x p' x' : ℕ} {g : Step} (hm : Moves p x g p' x') {T : Disk p}
    {C : S08.Filling} {N : Disk p'} {w : List Move}
    (h : ∀ b, (uses g = 1 → b = coinOf g) → TargetSplit ⟨p,T⟩ b x g C ⟨p',N⟩) :
    (1/2) ^ uses g * least ⟨p',N⟩ x' w ≤ least ⟨p,T⟩ x ((g,C) :: w) := by
  obtain ⟨s1,-,s3⟩ := split_stats (h (coinOf g) fun _ => rfl)
  have key : ∀ c : List Bool, (uses g = 1 → c.headD false = coinOf g) →
      c.drop (uses g) ∈ good ⟨p',N⟩ x' w → c ∈ good ⟨p,T⟩ x ((g,C) :: w) := by
    intro c hc hd n hn
    dsimp only at hn
    obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    rw [steps_split (h _ hc) (slot_moves hm)]
    exact List.cons_prefix_cons.2 ⟨rfl, hd n (by dsimp only; omega)⟩
  refine le_iInf₂ fun m hl => ?_
  dsimp only at hl
  have hu : uses g = 0 ∨ uses g = 1 := by cases g <;> simp [uses]
  rcases hu with hu | hu
  · rw [hu, pow_zero, one_mul]
    refine (iInf₂_le m (by dsimp only; omega)).trans (measure_mono fun c hc => key c ?_ ?_)
    · intro h0; omega
    · rw [hu]; exact hc
  · obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    rw [hu, pow_one]
    refine le_trans (by gcongr; exact iInf₂_le m (by dsimp only; omega))
      ((tape_succ m (coinOf g) _).trans (measure_mono fun c hc => key c (fun _ => hc.1) ?_))
    rw [hu]; exact hc.2

theorem moves_of {p x : ℕ} {m : Move} {w : List Move} (h : Survives p x (m :: w))
    (hr : ∀ s r, m.1 = .face s r → 0 < r.length) :
    ∃ p' x', Moves p x m.1 p' x' ∧ Survives p' x' w ∧
      (p' : ℤ) + wsum w 0 + wsum w 1 = p + wsum (m :: w) 0 + wsum (m :: w) 1 := by
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  simp only [List.take_zero, List.take_succ_cons, wsum_cons] at h0 h1
  simp only [wsum, List.map_nil, List.sum_nil, add_zero] at h0 h1
  refine ⟨((p : ℤ) + inc m.1 0 + inc m.1 1).toNat, ((x : ℤ) + inc m.1 0).toNat,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, hr⟩, ?_, ?_⟩
  · intro j hj
    have := h (j+1) (by simpa using hj)
    simp only [List.take_succ_cons, wsum_cons] at this
    omega
  · rw [wsum_cons, wsum_cons]; omega

theorem least_law (w : List Move) : ∀ p x, Survives p x w →
    wordMass w * ENNReal.ofReal
      (S03.f ((p : ℤ) + wsum w 0 + wsum w 1).toNat / S03.f p) ≤
    ∫⁻ D, least ⟨p,D⟩ x w ∂S03.criticalDisk p := by
  induction w with
  | nil =>
    intro p x _
    have : IsProbabilityMeasure (S03.criticalDisk p) := P397.disk_probability p
    have h1 : ∀ D : Disk p, least ⟨p,D⟩ x [] = 1 := fun D => by
      have : good ⟨p,D⟩ x [] = univ := by ext c; simp [good]
      refine le_antisymm ((iInf₂_le _ le_rfl).trans prob_le_one) (le_iInf₂ fun m _ => ?_)
      rw [this, measure_univ]
    simp [h1, wsum, wordMass, div_self (f_pos p).ne']
  | cons m w ih =>
    intro p x h
    by_cases h0 : moveMass m = 0
    · simp [wordMass, h0]
    obtain ⟨g,C⟩ := m
    have hC : C.1 = g.child := by
      by_contra hne
      exact h0 (by rw [moveMass_eq, dite_eq_right hne])
    have hr : ∀ s r, g = .face s r → 0 < r.length := by
      rintro s r rfl
      by_contra hne
      exact h0 (by rw [moveMass_eq, dite_eq_left hC]; simp [S20.markedMass, S08.markedWeight, hne])
    obtain ⟨p',x',hm,hs,he⟩ := moves_of h hr
    dsimp only at hm
    choose Φ hΦ using split_exists hm C hC
    have hinj : Function.Injective Φ := fun N N' hh => by
      have h2 := hΦ N' (coinOf g) fun _ => rfl
      rw [← hh] at h2
      have := (split_unique (hΦ N (coinOf g) fun _ => rfl) h2).2.2
      exact eq_of_heq (Sigma.mk.inj this).2
    rw [← he]
    set q := ((p' : ℤ) + wsum w 0 + wsum w 1).toNat
    calc _ = moveMass (g,C) * ENNReal.ofReal (S03.f p' / S03.f p) *
          (wordMass w * ENNReal.ofReal (S03.f q / S03.f p')) := by
          have : S03.f q / S03.f p = S03.f p' / S03.f p * (S03.f q / S03.f p') := by
            have := (f_pos p).ne'; have := (f_pos p').ne'; field_simp
          rw [this, ENNReal.ofReal_mul (div_pos (f_pos _) (f_pos _)).le]
          simp only [wordMass, List.map_cons, List.prod_cons]; ring
      _ ≤ moveMass (g,C) * ENNReal.ofReal (S03.f p' / S03.f p) *
          ∫⁻ N, least ⟨p',N⟩ x' w ∂S03.criticalDisk p' := by gcongr; exact ih p' x' hs
      _ = ∑' N : Disk p', least ⟨p',N⟩ x' w * (moveMass (g,C) *
          ENNReal.ofReal (S03.f p' / S03.f p) * S03.criticalDisk p' {N}) := by
          rw [lintegral_countable', ← ENNReal.tsum_mul_left]
          exact tsum_congr fun N => by ring
      _ ≤ ∑' N : Disk p', least ⟨p,Φ N⟩ x ((g,C) :: w) * S03.criticalDisk p {Φ N} := by
          refine ENNReal.tsum_le_tsum fun N => ?_
          calc _ ≤ least ⟨p',N⟩ x' w * (S03.criticalDisk p {Φ N} * (1/2) ^ uses g) := by
                exact mul_le_mul_right (split_mass hm hC (hΦ N (coinOf g) fun _ => rfl)) _
            _ = (1/2) ^ uses g * least ⟨p',N⟩ x' w * S03.criticalDisk p {Φ N} := by ring
            _ ≤ _ := by gcongr; exact least_step hm (hΦ N)
      _ ≤ ∑' D : Disk p, least ⟨p,D⟩ x ((g,C) :: w) * S03.criticalDisk p {D} :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj
            fun D => least ⟨p,D⟩ x ((g,C) :: w) * S03.criticalDisk p {D}
      _ = _ := (lintegral_countable' _).symm

theorem card_darts {p : ℕ} (D : Disk p) : Nat.card (DiskDart D) = 2 * P73.diskEdges D := by
  cases D with
  | inl D => change Nat.card (Fin 0) = 2 * 0; simp
  | inr D =>
    change Nat.card (Fin (D.1 : ℕ) × Bool) = 2 * (D.1 : ℕ)
    simp [mul_comm]

/-- Law of a prefix of the targeted exploration. -/
theorem Gap1_of : CriticalFK.P578.Gap1 := by
  intro p x w h
  refine (least_law w p x h).trans (lintegral_mono fun D => ?_)
  refine (iInf₂_le (diskLoops D) le_rfl).trans (measure_mono fun c hc => ?_)
  exact hc _ (by rw [card_darts]; dsimp only; omega)

#print axioms Gap1_of
end CriticalFK.P1498
