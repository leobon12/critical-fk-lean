import CriticalFK.P2132Count
import CriticalFK.P2132Prob

/-! P2132: from the finite facts and the typical facts on rows and slots to `P2051.LinesApart` on most charts, with the choice of the constants. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2132
open I01 P1856 P2051

/-- The piece number i is a slice of a ring: of a designated one or of the central one. -/
def IsRing (S : Scene) (i : ℕ) : Prop := ∃ r, request S i = some r ∧ (P865.isRing r = true ∨ P873.IsCentral r)
def IsSweep (S : Scene) (i : ℕ) : Prop := ∃ a t u, request S i = some (.sweep a t u)

theorem piece_request {S : Scene} {i : ℕ} {p : MosaicPiece S.real.sample} (h : S.piece i = some p) : request S i = some p.request := by
  obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  refine Option.bind_eq_some_iff.2 ⟨n, h1, ?_⟩
  simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h2
  obtain ⟨⟨r, k⟩, ⟨r', h3, h4⟩, rfl⟩ := h2
  cases h4
  rw [h3]
  rw [P865.request_eq]

/-- Only slices of rings and sweeps have a rim. -/
theorem kind_of {S : Scene} {q : ℕ × ℕ} {p : ℕ} {t : Fl S} (h : At S q p t) : IsRing S q.1 ∨ IsSweep S q.1 := by
  have h := h.2
  unfold P2051.rim at h
  cases hp : S.piece q.1 with
  | none => simp [hp] at h
  | some c =>
    have hr := piece_request hp
    simp only [hp, Option.map_some, Option.getD_some] at h
    cases e : c.request with
    | sweep a t u => exact .inr ⟨a, t, u, hr.trans (by rw [e])⟩
    | face a b => exact .inl ⟨_, hr, .inl (by rw [e]; rfl)⟩
    | chunk a b d f => exact .inl ⟨_, hr, .inl (by rw [e]; rfl)⟩
    | central a b => exact .inl ⟨_, hr, .inr (by rw [e]; exact ⟨a, b, rfl⟩)⟩
    | _ => simp [e, MosaicPiece.outputs] at h

/-- The end of a slice: another slice of the same ring is reached from p in L steps only over an end. -/
def SliceEnds (S : Scene) : Prop := ∀ (i i' y : ℕ), IsRing S i → IsRing S i' → i ≠ i' → ∀ L p p' t t', At S (i,y) p t → At S (i',y) p' t' → Within S L t t' →
  p ≤ L ∨ ∀ p₀ t₀, At S (i,y) p₀ t₀ → p₀ ≤ p + L

/-- Loops of two different pieces are different, except for two slices of one ring. -/
def Owners (S : Scene) : Prop := ∀ (q q' : ℕ × ℕ) (p p' : ℕ) (t t' : Fl S), At S q p t → At S q' p' t' → Same S t t' → q.1 ≠ q'.1 → IsRing S q.1 ∧ IsRing S q'.1

/-- The two sides of one ring never feed the same piece. -/
def OneSide (S : Scene) : Prop := ∀ (k y : ℕ) (l l' : (ℕ × ℕ) × ℤ × ℤ) (p p' : ℕ) (t t' : Fl S), Line S k y l.1 l.2.1 l.2.2 → Line S k y l'.1 l'.2.1 l'.2.2 →
  IsRing S l.1.1 → IsRing S l'.1.1 → At S l.1 p t → At S l'.1 p' t' → Same S t t' → l.1.2 = l'.1.2

/-- A ring which is a step of a sweep leaves slots on one side only; the active slot at the end is in the lists of both sides, at position 0. -/
def SweepSides (S : Scene) : Prop := ∀ (i y y' p p' : ℕ) (t t' : Fl S), IsSweep S i → At S (i,y) p t → At S (i,y') p' t' → Same S t t' → y ≠ y' → p = 0 ∨ p' = 0

theorem rims_apart {S : Scene} (h1 : SliceEnds S) (h2 : SweepSides S) (h3 : Owners S) (h4 : OneSide S) : RimsApart S := by
  rintro k y ⟨⟨i, z⟩, σ, w⟩ ⟨⟨i', z'⟩, σ', w'⟩ hl hl' hne L p p' t t' a a' hw
  by_cases hi : i = i'
  · subst hi
    have hz : z ≠ z' := fun e => hne (by rw [e])
    rcases kind_of a with r | r
    · exact absurd (h4 k y _ _ p p' t t' hl hl' r r a a' hw.same) hz
    · exact (h2 i z z' p p' t t' r a a' hw.same hz).imp (fun h => by omega) .inl
  · obtain ⟨r, r'⟩ := h3 _ _ p p' t t' a a' hw.same hi
    have hz : z = z' := h4 k y _ _ p p' t t' hl hl' r r' a a' hw.same
    subst hz
    exact (h1 i i' z r r' hi L p p' t t' a a' hw).imp id .inr

theorem order_all {S : Scene} (h1 : ∀ q : ℕ × ℕ, IsRing S q.1 → RimOrder S q) (h2 : ∀ q : ℕ × ℕ, IsSweep S q.1 → RimOrder S q) (q : ℕ × ℕ) : RimOrder S q := by
  by_cases h : IsRing S q.1 ∨ IsSweep S q.1
  · exact h.elim (h1 q) (h2 q)
  · have no : ∀ p t, ¬ At S q p t := fun p t a => h (kind_of a)
    exact ⟨fun _ _ _ _ _ _ a => (no _ _ a).elim, fun _ _ _ _ _ _ _ a => (no _ _ a).elim, fun _ _ _ _ _ _ _ a => (no _ _ a).elim⟩

/-- **One chart.** -/
theorem lines_apart {S : Scene} {Z : Set ℂ} (O : ∀ q, RimOrder S q) (X : RimsApart S) {ε ρ K ρ₀ β : ℝ} (hK : 0 ≤ K) (h1 : 0 < ρ₀) (h2 : 2 * ρ₀ ≤ ρ)
    (h3 : 8 * ρ₀ ≤ ε) (hβ : 0 < β) (h4 : 2 * β ≤ ρ₀) (h5 : 8 * (K / ρ₀ + 2) * β ≤ ε) (hA : SepLines S ρ) (hB : ShortSlots S K) (hP : 0 < S.real.scale)
    (hbig : 4 ≤ ρ₀ * S.real.scale) (hbig' : 8 * (K / ρ₀ + 3) ≤ ε * S.real.scale) : LinesApart Z ε β S := by
  intro k y l l' hl hl' hne
  set P := S.real.scale with hPd
  have fR := Nat.floor_le (show 0 ≤ ρ₀ * P by positivity)
  have fR' := Nat.lt_floor_add_one (ρ₀ * P)
  have fL := Nat.floor_le (show 0 ≤ β * P by positivity)
  have hLR : ⌊β * P⌋₊ < ⌊ρ₀ * P⌋₊ := by
    have h6 : 2 * β * P ≤ ρ₀ * P := mul_le_mul_of_nonneg_right h4 hP.le
    have : ((⌊β * P⌋₊ : ℕ) : ℝ) < ⌊ρ₀ * P⌋₊ := by linarith
    exact_mod_cast this
  have key := two_card (Z := Z) (β := β) (M := ⌊K * P⌋₊) hl hl' hne O X rfl hLR (fun e e' => by
    have h6 : l.2.2 ≠ l'.2.2 := fun e'' => hne (Prod.ext e (Prod.ext e' e''))
    have h7 := hA k y l.1 l.2.1 l.2.2 l'.2.2 hl (by rw [e, e']; exact hl') h6
    have h8 : 2 * ρ₀ * P ≤ ρ * P := mul_le_mul_of_nonneg_right h2 hP.le
    have h9 : ((2 * ⌊ρ₀ * P⌋₊ : ℤ) : ℝ) ≤ ((|l.2.2 - l'.2.2| : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h9) fun n v hv => Nat.le_floor (hB k y n v hv)
  have key' : ((TwoAt S Z β k y l l').encard : ℝ≥0∞) ≤
      (((2 * ⌊ρ₀ * P⌋₊ + 1) + 2 * ((⌊K * P⌋₊ / (⌊ρ₀ * P⌋₊ + 1) + 1) * (⌊β * P⌋₊ + 1)) + (2 * ⌊β * P⌋₊ + 3) : ℕ) : ℝ≥0∞) := by exact_mod_cast key
  refine key'.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  set R := ⌊ρ₀ * P⌋₊
  set L := ⌊β * P⌋₊
  have hM : ((⌊K * P⌋₊ / (R + 1) : ℕ) : ℝ) ≤ K / ρ₀ := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_div_iff₀ (by positivity) h1]
    have := Nat.floor_le (show 0 ≤ K * P by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left fR'.le hK]
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hQ : 0 ≤ K / ρ₀ := by positivity
  push_cast
  have e1 : ((⌊K * P⌋₊ / (R + 1) : ℕ) + 1 : ℝ) * (L + 1) ≤ (K / ρ₀ + 1) * (β * P + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have e2 := mul_le_mul_of_nonneg_right h3 hP.le
  have e3 := mul_le_mul_of_nonneg_right h5 hP.le
  nlinarith

/-- **The assembly for one case.** -/
theorem likely_of (C : Case) (hC : PlainCase C) (Z : Set ℂ) (bound : ℕ) {ε : ℝ} (hε : 0 < ε) {θ : ℝ≥0∞} (hθ : θ ≠ 0)
    (O : ∀ S : Scene, S.Fit → Plain S → ∀ q, RimOrder S q) (X : ∀ S : Scene, S.Fit → Plain S → RimsApart S)
    (hA : ∀ θ : ℝ≥0∞, θ ≠ 0 → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, C.stage bound j {s | (C.scene j s).Fit ∧ ¬ SepLines (C.scene j s) ρ} ≤ θ)
    (hB : ∀ θ : ℝ≥0∞, θ ≠ 0 → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop, C.stage bound j {s | (C.scene j s).Fit ∧ ¬ ShortSlots (C.scene j s) K} ≤ θ) :
    ∃ β : ℝ, 0 < β ∧ Likely C Z bound θ (LinesApart Z ε β) := by
  have hθ' : θ / 2 ≠ 0 := (ENNReal.half_pos hθ).ne'
  obtain ⟨ρ, hρ, a⟩ := hA _ hθ'
  obtain ⟨K, hK, b⟩ := hB _ hθ'
  let ρ₀ := min (ρ / 2) (ε / 8)
  have h1 : 0 < ρ₀ := lt_min (by positivity) (by positivity)
  let β := min (ρ₀ / 2) (ε / (8 * (K / ρ₀ + 2)))
  have hQ : 0 ≤ K / ρ₀ := by positivity
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  refine ⟨β, hβ, ?_⟩
  have t := scale_tendsto C
  filter_upwards [a, b, t.eventually_gt_atTop 0, (t.const_mul_atTop h1).eventually_ge_atTop 4, (t.const_mul_atTop hε).eventually_ge_atTop (8 * (K / ρ₀ + 3))]
    with j a b hP c d
  -- the scenes which do not fit have no mass
  have hfit : C.stage bound j {s | ¬ (C.scene j s).Fit} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    have hE : MeasurableSet (finiteChartEvent C.x.primary C.c bound j) :=
      P1115.event_measurable C.x.primary C.c bound j ((P865.Products.surface_measurable C.blocks.1).1 j)
    filter_upwards [P2127.stage_bit C _, ae_restrict_mem hE] with s h2 h3 h4
    exact h4 ⟨⟨C.sep, h2 j⟩, h3.2⟩
  have hsub : {s | s ∈ C.Protects Z ∧ ¬ LinesApart Z ε β (C.scene j s)} ⊆
      {s | ¬ (C.scene j s).Fit} ∪ ({s | (C.scene j s).Fit ∧ ¬ SepLines (C.scene j s) ρ} ∪ {s | (C.scene j s).Fit ∧ ¬ ShortSlots (C.scene j s) K}) := by
    rintro s ⟨-, hn⟩
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hc
    obtain ⟨hF, h2, h3⟩ := hc
    refine hn (lines_apart (O _ hF hC) (X _ hF hC) hK h1 ?_ ?_ hβ ?_ ?_ (h2 hF) (h3 hF) hP c d)
    · have := min_le_left (ρ / 2) (ε / 8); simp only [ρ₀]; linarith
    · have := min_le_right (ρ / 2) (ε / 8); simp only [ρ₀]; linarith
    · have := min_le_left (ρ₀ / 2) (ε / (8 * (K / ρ₀ + 2))); simp only [β]; linarith
    · have := min_le_right (ρ₀ / 2) (ε / (8 * (K / ρ₀ + 2)))
      calc 8 * (K / ρ₀ + 2) * β ≤ 8 * (K / ρ₀ + 2) * (ε / (8 * (K / ρ₀ + 2))) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε := by field_simp
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hfit, zero_add]
  exact (measure_union_le _ _).trans ((add_le_add a b).trans_eq (ENNReal.add_halves θ))

end CriticalFK.P2132
