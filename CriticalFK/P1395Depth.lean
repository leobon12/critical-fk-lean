import CriticalFK.P580Read

/-! P1395: finite level. If the first slot of a run is `N` slots (in one direction) from the target
in the polygon of the run, then its original slot is within `N` of the target, or an earlier run
has consumed a slot within `N` of the target (p. 184). No scale is needed. -/
noncomputable section
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1395
open I01 F14 S19 P587 S20 P580

theorem slot_of_left {F a b : ℕ} (hb : b < F) :
    b = (a + ((a+F-b)%F)*(F-1)) % F := by
  refine slot_eq hb ?_
  rw [cast_pred (by omega), rot_cast hb]; ring

theorem slot_of_right {F a b : ℕ} (ha : a < F) (hb : b < F) :
    b = (a + (b+F-a)%F) % F := by
  refine slot_eq hb ?_
  rw [Nat.cast_add, rot_cast ha]; ring

section
variable {d : ℕ} {z : HelperSample} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d} {i : Fin 2} {past : Bool}

/-- The exact comparison of a source depth with the seed and consumption distances. -/
theorem depth_gt {k : ℕ} {q : Charge} (hq : chargeAt z t r a i past k = some q) (N : ℕ)
    (hN : N = q.leftDepth ∨ N = q.rightDepth)
    (hc : ∀ m < k, (N : ℝ≥0∞) < consumptionDistance z t q.aperture.step m q.slot) :
    seedDist z t q.aperture.step q.slot k ≤ N := by
  obtain ⟨-,-,-,h2,h3,h4⟩ := charge_data hq
  rw [h2] at h3
  have hy := alive_zero _ _ _ k (y := q.slot) (by
    change ((helperPolygons z t q.aperture.step k).place q.slot).isSome; rw [h3]; rfl)
  obtain ⟨hF,hT⟩ := P574.run_some h4
  obtain ⟨x₀,hx₀,hx₀'⟩ := run_from h4
  have hU := untouched_of (z.trace.fillingAt q.aperture.step) (seedSlot z t q.aperture.step)
    (fun i => (runTape z d q.aperture.step i).coins) (κ := k) (M := N) hy (fun m hm x hx h5 h6 => by
      have h := (hc m hm).trans_le (iInf₂_le x ⟨hx,h5,h6⟩)
      rw [← ENNReal.ofReal_natCast] at h
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 h).1)
  have hG := good_before (z.trace.fillingAt q.aperture.step) (seedSlot z t q.aperture.step)
    (fun i => (runTape z d q.aperture.step i).coins) k
  have hb : ∀ {y b}, (helperPolygons z t q.aperture.step k).place y = some (q.run.key,b) →
      b < q.run.filling.1 := by
    intro y b h
    obtain ⟨F',h1,h2⟩ := hG.bound _ _ h
    dsimp only at h1 h2
    have h1' := hF.symm.trans h1
    rw [Option.some.inj h1']; exact h2
  have ha := hb h3
  have hs := hb hx₀'
  obtain ⟨g1,g2⟩ := arc _ _ _ hy hF h3 hU N le_rfl
  have hsep : cyclicSeparation (z.trace.fillingAt q.aperture.step).1 q.slot x₀ ≤ N := by
    refine sep_le hy ?_
    rcases hN with hN | hN
    · right
      refine hG.inj _ _ _ hx₀' (g2.trans ?_)
      rw [hN]; exact congrArg (fun b => some (q.run.key,b)) (slot_of_left hs).symm
    · left
      refine hG.inj _ _ _ hx₀' (g1.trans ?_)
      rw [hN]; exact congrArg (fun b => some (q.run.key,b)) (slot_of_right ha hs).symm
  unfold seedDist
  rw [hx₀, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hsep

/-- The reading of an available run, for the fields which are used here. -/
theorem source_read {k : ℕ} (e : Fin 2) (h : (helperReading z t r P a i past k).source e ≠ ∞) :
    ∃ q, chargeAt z t r a i past k = some q ∧
      (helperReading z t r P a i past k).source e =
        ((if e = 0 then q.leftDepth else q.rightDepth : ℕ) : ℝ≥0∞) / ENNReal.ofReal P := by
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
    rw [h1] at h2 h3
    unfold readAperture at h2 h3
    unfold helperReading
    dsimp only
    rw [ite_eq_right h2, h3]
    dsimp only
    rw [hq]

theorem available_of_charge {k : ℕ} {q : Charge} (hq : chargeAt z t r a i past k = some q) :
    (helperReading z t r P a i past k).available = true := by
  obtain ⟨h1,h2,h3,-⟩ := charge_data hq
  rw [h1] at h2 h3
  unfold readAperture at h2 h3
  unfold helperReading
  dsimp only
  rw [ite_eq_right h2, h3]
  dsimp only
  rw [hq]

/-- At every finite size and every unit `P`: a source depth is larger than any level which is
exceeded by the seed distance and by all earlier consumption distances. -/
theorem source_ge {k : ℕ} (e : Fin 2) {M : ℝ≥0∞}
    (hc : ∀ m < k, M < (helperReading z t r P a i past m).consumption)
    (hs : M < (helperReading z t r P a i past k).seedDistance) :
    M ≤ (helperReading z t r P a i past k).source e := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q,hq,hsrc⟩ := source_read e (hlt.trans_le le_top).ne
  rw [hsrc] at hlt
  obtain ⟨q',hq',-,-,-,hseed⟩ := available_read (P := P) (available_of_charge (P := P) hq)
  obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
  obtain ⟨h1,h2,h3,-⟩ := charge_data hq
  rw [h1] at h2 h3
  have key := depth_gt hq (if e = 0 then q.leftDepth else q.rightDepth)
    (by split_ifs <;> simp) (fun m hm => by
      by_contra hn
      have h := hc m hm
      rw [consumption_read h2 h3 m, ← h1] at h
      exact absurd ((h.trans_le (ENNReal.div_le_div_right (not_lt.1 hn) _)).trans hlt)
        (lt_irrefl _))
  rw [hseed] at hs
  exact absurd ((hs.trans_le (ENNReal.div_le_div_right key _)).trans hlt) (lt_irrefl _)

end
end CriticalFK.P1395
