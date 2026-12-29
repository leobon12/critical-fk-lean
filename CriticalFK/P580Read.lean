import CriticalFK.P580Charge
import CriticalFK.P580Half

/-! P580: what an available helper reading says about the helper of the sample (pp. 183--186). -/
noncomputable section
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P580
open I01 F14 S19 P587 S20

section Read
variable {d : ℕ} {z : HelperSample} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d} {i : Fin 2} {past : Bool}

/-- The aperture used by the readings. -/
def readAperture (z : HelperSample) (t : Fin d → ℤ) (r : ℝ) (a : Fin d) (i : Fin 2) (past : Bool) : Aperture :=
  z.trace.aperture (z.trace.label (t a).toNat i) past
    (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)

/-- Distance of the prescription to the target. -/
def seedDist (z : HelperSample) (t : Fin d → ℤ) (u y k : ℕ) : ℝ≥0∞ :=
  match seedSlot z t u k with
  | none => ∞
  | some x => ENNReal.ofReal (cyclicSeparation (z.trace.fillingAt u).1 y x)

theorem charge_congr {r' : ℝ} (h : readAperture z t r a i past = readAperture z t r' a i past) (k : ℕ) :
    chargeAt z t r a i past k = chargeAt z t r' a i past k := by
  unfold readAperture at h
  unfold chargeAt
  dsimp only
  rw [h]

theorem charge_data {k : ℕ} {q : Charge} (h : chargeAt z t r a i past k = some q) :
    q.aperture = readAperture z t r a i past ∧
    ¬ (q.aperture.kind = .none ∨ q.aperture.kind = .initialWall) ∧
    z.trace.apertureSlot q.aperture.step (z.trace.label (t a).toNat i) = some q.slot ∧
    q.before = helperPolygons z t q.aperture.step k ∧
    q.before.place q.slot = some (q.run.key,q.position) ∧
    scheduledRun z t q.aperture.step k = some q.run := by
  unfold chargeAt at h
  unfold readAperture
  dsimp only at h
  generalize (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊) = u₀ at h ⊢
  split_ifs at h with h1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨y,hy,q',hq',x,hx,h⟩ := h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  exact ⟨rfl,h1,hy,rfl,by rw [hx, ← hk],hq'⟩

theorem consumption_read {y : ℕ} (hA : ¬ ((readAperture z t r a i past).kind = .none ∨
      (readAperture z t r a i past).kind = .initialWall))
    (hy : z.trace.apertureSlot (readAperture z t r a i past).step (z.trace.label (t a).toNat i) = some y)
    (k : ℕ) : (helperReading z t r P a i past k).consumption =
      consumptionDistance z t (readAperture z t r a i past).step k y / ENNReal.ofReal P := by
  unfold readAperture at hA hy ⊢
  unfold helperReading
  dsimp only
  rw [ite_eq_right hA, hy]
  dsimp only
  cases chargeAt z t r a i past k <;> rfl

theorem available_read {k : ℕ} (h : (helperReading z t r P a i past k).available = true) :
    ∃ q, chargeAt z t r a i past k = some q ∧
      (helperReading z t r P a i past k).record = observeTangent (q.run.path q.tail) 0 r P ∧
      (helperReading z t r P a i past k).perimeter = (q.run.filling.1 : ℝ≥0∞) / ENNReal.ofReal P ∧
      (helperReading z t r P a i past k).executed =
        (q.run.trace.steps.length : ℝ≥0∞) / ENNReal.ofReal r ∧
      (helperReading z t r P a i past k).seedDistance =
        seedDist z t q.aperture.step q.slot k / ENNReal.ofReal P := by
  cases hq : chargeAt z t r a i past k with
  | none =>
    exfalso
    unfold helperReading at h
    dsimp only at h
    split at h
    · simp [noReading] at h
    · rw [hq] at h; simp [noReading] at h
  | some q =>
    obtain ⟨h1,h2,h3,-⟩ := charge_data hq
    refine ⟨q,rfl,?_⟩
    rw [h1] at h2 h3 ⊢
    unfold readAperture at h2 h3 ⊢
    unfold helperReading
    dsimp only
    rw [ite_eq_right h2, h3]
    dsimp only
    rw [hq]
    refine ⟨rfl,rfl,rfl,?_⟩
    dsimp only
    unfold seedDist
    cases seedSlot z t _ k with
    | none => simp [ENNReal.top_div]
    | some x => rfl

theorem div_lt {x δ P : ℝ} (hP : 0 < P) (h : ENNReal.ofReal δ < ENNReal.ofReal x / ENNReal.ofReal P) :
    δ * P < x := by
  rw [← ENNReal.ofReal_div_of_pos hP] at h
  exact (lt_div_iff₀ hP).1 (ENNReal.ofReal_lt_ofReal_iff'.1 h).1

theorem lt_div {x δ P : ℝ} (hP : 0 < P) (h : ENNReal.ofReal x / ENNReal.ofReal P < ENNReal.ofReal δ) :
    x < δ * P := by
  rw [← ENNReal.ofReal_div_of_pos hP] at h
  exact (div_lt_iff₀ hP).1 (ENNReal.ofReal_lt_ofReal_iff'.1 h).1

/-- Margins, offset and anchors of a helper which starts near its target and whose target has not lost
its neighbours. -/
theorem anchor_facts {q : Charge} {H : ℤ} {κ M : ℕ} {ε δ : ℝ}
    (h2 : q.before = helperPolygons z t q.aperture.step κ)
    (h3 : q.before.place q.slot = some (q.run.key,q.position))
    (h4 : scheduledRun z t q.aperture.step κ = some q.run)
    (hc : ∀ k < κ, ENNReal.ofReal δ <
      consumptionDistance z t q.aperture.step k q.slot / ENNReal.ofReal P)
    (hs : seedDist z t q.aperture.step q.slot κ / ENNReal.ofReal P < ENNReal.ofReal ε)
    (hP : 0 < P) (hM : (M:ℝ) ≤ δ*P) (hε : ε*P ≤ M) (hMF : 2*M < q.run.filling.1) :
    (∀ ccw, M ≤ q.before.margin (z.trace.fillingAt q.aperture.step) q.slot ccw) ∧
    |(q.offset : ℝ)| ≤ ε*P ∧ ∃ σ : ℤ, |(σ:ℝ)| ≤ ε*P ∧ ∀ (up : ℤ) (s₁ s₂ : ℕ),
      Slots z.trace q.aperture.step (z.trace.fillingAt q.aperture.step).1 H up q.slot s₁ s₂ →
      s₁ ≤ M → s₂ ≤ M → ε*P ≤ s₁ → ε*P ≤ s₂ →
      (q.anchorDistance z.trace (H+up) true : ℤ) = s₁ - σ ∧
      (q.anchorDistance z.trace (H-up) false : ℤ) = s₂ + σ := by
  rw [h2] at h3
  have hy := alive_zero _ _ _ κ (y := q.slot) (by
    change ((helperPolygons z t q.aperture.step κ).place q.slot).isSome; rw [h3]; rfl)
  obtain ⟨hF,hT⟩ := P574.run_some h4
  obtain ⟨x₀,hx₀,hx₀'⟩ := run_from h4
  have hU := untouched_of (z.trace.fillingAt q.aperture.step) (seedSlot z t q.aperture.step)
    (fun i => (runTape z d q.aperture.step i).coins) (κ := κ) (M := M) hy (fun k hk x hx h5 h6 => by
      refine hM.trans_lt (div_lt hP ((hc k hk).trans_le ?_))
      refine ENNReal.div_le_div_right (iInf₂_le x ⟨hx,h5,h6⟩) _)
  have hsep : cyclicSeparation (z.trace.fillingAt q.aperture.step).1 q.slot x₀ ≤ ε*P := by
    unfold seedDist at hs
    rw [hx₀] at hs
    exact (lt_div hP hs).le
  obtain ⟨σ,h5,h6,h7⟩ := near_target _ _ _ hy hF h3 hU hMF hx₀' hsep hε
  refine ⟨fun ccw => ?_, h7, σ, h5, fun up s₁ s₂ hsl hs1 hs2 he1 he2 => ?_⟩
  · rw [h2]; exact margin_ge _ _ _ hy hF h3 hU (by omega) ccw
  · have hσ : ∀ s : ℕ, ε*P ≤ s → |σ| ≤ s := fun s hs => by
      have := h5.trans hs
      rw [← Int.cast_abs] at this
      exact_mod_cast this
    obtain ⟨⟨b,hb,hb'⟩,-⟩ := h6 s₁ hs1 (hσ _ he1)
    obtain ⟨-,b',hb2,hb2'⟩ := h6 s₂ hs2 (hσ _ he2)
    constructor
    · unfold Charge.anchorDistance
      have hb := (congrArg (fun p : PolygonState => p.place ((q.slot+s₁) %
        (z.trace.fillingAt q.aperture.step).1)) h2).trans hb
      rw [hsl.fwd, Option.bind_some]
      rw [hb]
      simp only [ite_true]
      exact hb'
    · unfold Charge.anchorDistance
      have hb2 := (congrArg (fun p : PolygonState => p.place ((q.slot+s₂ *
        ((z.trace.fillingAt q.aperture.step).1-1)) % (z.trace.fillingAt q.aperture.step).1)) h2).trans hb2
      rw [hsl.bwd, Option.bind_some]
      rw [hb2]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      exact hb2'

end Read

end CriticalFK.P580
