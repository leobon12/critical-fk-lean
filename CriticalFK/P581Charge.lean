import CriticalFK.P580Read
import CriticalFK.P398Units

/-! P581: finite facts on the charge of one helper: its observation, its horizon, its margins, and what the
rescaled reading says about its depths (pp. 184--185, 197--198). -/
noncomputable section
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P581
open I01 F14 S20

theorem sum_fin_lt {n v : ℕ} (hv : v ≤ n) (f : ℕ → ℤ) :
    (∑ i : Fin n, if i.val < v then f i.val else 0) = ∑ i ∈ Finset.range v, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < v then f i else 0) n, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- The observation has the raw increments of the run. -/
theorem obs_sum (q : Charge) (J : S08.Filling) {v : ℕ} (hv : v ≤ segmentBudget q.run.filling.1) (a : Fin 2) :
    F10.partialSum ((q.observation J).coordinate a) v = q.run.path q.tail v a := by
  refine (sum_fin_lt hv (fun i => if (if (q.run.increment q.tail i).1 = .left then (0 : Fin 2) else 1) = a
    then (q.run.increment q.tail i).2 else 0)).trans ?_
  unfold HelperRun.path
  rw [Int.toNat_natCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases (q.run.increment q.tail i).1 <;> fin_cases a <;> simp

theorem obs_path (q : Charge) (J : S08.Filling) {v : ℤ} (hv : v ≤ segmentBudget q.run.filling.1) (a : Fin 2) :
    (q.observation J).X v a = q.run.path q.tail v a := by
  unfold S21.HelperObservation.X
  rw [obs_sum q J (by omega) a]
  unfold HelperRun.path; rw [Int.toNat_natCast]

theorem path_neg (q : HelperRun) (tail : List S08.RawMove) {v : ℤ} (hv : v ≤ 0) (a : Fin 2) :
    q.path tail v a = 0 := by
  unfold HelperRun.path; rw [Int.toNat_of_nonpos hv]; simp

/-- The segment of a polygon with perimeter above `M` units lasts at least `M/20` time units. -/
theorem budget_large {r M : ℝ} (hM : 1 ≤ M) (hr : Real.exp 6 ≤ r) (hr' : M ≤ r) {p : ℕ}
    (h : M * (2 / Real.pi^2 * r * Real.log r) ≤ p) : M * r / 20 ≤ segmentBudget p := by
  have hpi3 := Real.pi_gt_three
  have hpi4 : Real.pi^2 < 10 := by nlinarith [Real.pi_lt_d2]
  have hc1 : 1/5 ≤ 2 / Real.pi^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hc2 : 2 / Real.pi^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hr0 : 0 < r := (Real.exp_pos 6).trans_le hr
  have hl : 6 ≤ Real.log r := (Real.le_log_iff_exp_le hr0).2 hr
  set u := 2 / Real.pi^2 with hu
  have h1 : r ≤ u * r * Real.log r := by nlinarith [mul_le_mul_of_nonneg_right hc1 hr0.le]
  have h2 : u * r * Real.log r ≤ r * r := by
    have h3 := Real.log_le_sub_one_of_pos hr0
    have h4 : u * r ≤ 1 * r := mul_le_mul_of_nonneg_right hc2 hr0.le
    nlinarith
  set x := M * (u * r * Real.log r) with hx
  have hrx : r ≤ x := by rw [hx]; nlinarith
  have hx0 : 0 < x := hr0.trans_le hrx
  have hp0 : (0:ℝ) < p := hx0.trans_le h
  have h5 := (P398.budget_bounds (p := p) (hl.trans (Real.log_le_log hr0 (hrx.trans h)))).1
  have he : Real.exp 1 ≤ r := (Real.exp_le_exp.2 (by norm_num)).trans hr
  have h6 := Real.log_div_self_antitoneOn (a := x) (b := p) (he.trans hrx) ((he.trans hrx).trans h) h
  dsimp only at h6
  have hlx : 0 < Real.log x := by linarith [Real.log_le_log hr0 hrx]
  have hlp : 0 < Real.log p := hlx.trans_le (Real.log_le_log hx0 h)
  have h7 : x / Real.log x ≤ p / Real.log p := by
    rw [div_le_div_iff₀ hp0 hx0] at h6
    rw [div_le_div_iff₀ hlx hlp]; linarith
  have h8 : Real.log x ≤ 3 * Real.log r := by
    have : x ≤ r^3 := by
      calc x ≤ r * (r*r) := mul_le_mul hr' h2 (hr0.le.trans h1) hr0.le
        _ = r^3 := by ring
    calc _ ≤ Real.log (r^3) := Real.log_le_log hx0 this
      _ = _ := by rw [Real.log_pow]; norm_num
  refine le_trans ?_ (h7.trans h5)
  rw [le_div_iff₀ hlx]
  have h9 : M * r / 20 * Real.log x ≤ M * r / 20 * (3 * Real.log r) :=
    mul_le_mul_of_nonneg_left h8 (by positivity)
  refine h9.trans ?_
  have h10 : 1/5 * (M * r * Real.log r) ≤ u * (M * r * Real.log r) :=
    mul_le_mul_of_nonneg_right hc1 (by positivity)
  have h11 : 0 ≤ M * r * Real.log r := by positivity
  rw [hx]; nlinarith

/-- A helper run ends within the segment budget of its polygon. -/
theorem run_budget {F : S08.Filling} {i : ℕ} {coins : List Bool} {T : SegmentTrace}
    (h : segmentFrom F i coins = some T) : 0 < F.1 ∧ T.steps.length ≤ segmentBudget F.1 := by
  unfold segmentFrom at h
  split_ifs at h with h0
  obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
  have h2 := (P587.code_facts E (fun k => coins[k]?.getD false)).2.1
  have := P574.trace_budget (diskCode E (fun k => coins[k]?.getD false))
  rw [h2] at this
  exact ⟨Nat.pos_of_ne_zero h0, this⟩

variable {d : ℕ} {z : HelperSample} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d} {i : Fin 2} {past : Bool}

theorem source_read {k : ℕ} {q : Charge} (hq : chargeAt z t r a i past k = some q) :
    (∀ e, (helperReading z t r P a i past k).source e =
      ((if e = 0 then q.leftDepth else q.rightDepth : ℕ) : ℝ≥0∞) / ENNReal.ofReal P) ∧
    (helperReading z t r P a i past k).ladder = q.ladderError / ENNReal.ofReal P := by
  obtain ⟨h1,h2,h3,-⟩ := P580.charge_data hq
  rw [h1] at h2 h3
  unfold P580.readAperture at h2 h3
  unfold helperReading
  dsimp only
  rw [ite_eq_right h2, h3]
  dsimp only
  rw [hq]
  exact ⟨fun _ => rfl, rfl⟩

/-- A finite ladder error is read from an available run only. -/
theorem ladder_available {k : ℕ} (h : (helperReading z t r P a i past k).ladder < ∞) :
    (helperReading z t r P a i past k).available = true := by
  unfold helperReading at h ⊢
  dsimp only at h ⊢
  generalize (if ((z.trace.aperture (z.trace.label (t a).toNat i) past
    (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).kind = .none ∨ (z.trace.aperture
      (z.trace.label (t a).toNat i) past (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).kind =
        .initialWall) then none else _ : Option ℕ) = o at h ⊢
  cases o with
  | none => simp [noReading] at h
  | some y =>
    dsimp only at h ⊢
    cases hq : chargeAt z t r a i past k with
    | none => rw [hq] at h; simp [noReading] at h
    | some q => rfl

/-- Long margins of a charge whose neighbourhood has not been consumed. -/
theorem margins_of {q : Charge} {κ M : ℕ} {δ : ℝ}
    (h2 : q.before = helperPolygons z t q.aperture.step κ)
    (h3 : q.before.place q.slot = some (q.run.key,q.position))
    (h4 : scheduledRun z t q.aperture.step κ = some q.run)
    (hc : ∀ k < κ, ENNReal.ofReal δ <
      consumptionDistance z t q.aperture.step k q.slot / ENNReal.ofReal P)
    (hP : 0 < P) (hM : (M:ℝ) ≤ δ*P) (hMF : M < q.run.filling.1) (ccw : Bool) :
    M ≤ q.before.margin (z.trace.fillingAt q.aperture.step) q.slot ccw := by
  rw [h2] at h3
  have hy := P580.alive_zero _ _ _ κ (y := q.slot) (by
    change ((helperPolygons z t q.aperture.step κ).place q.slot).isSome; rw [h3]; rfl)
  obtain ⟨hF,-⟩ := P574.run_some h4
  have hU := P580.untouched_of (z.trace.fillingAt q.aperture.step) (seedSlot z t q.aperture.step)
    (fun i => (runTape z d q.aperture.step i).coins) (κ := κ) (M := M) hy (fun k hk x hx h5 h6 => by
      refine hM.trans_lt (P580.div_lt hP ((hc k hk).trans_le ?_))
      refine ENNReal.div_le_div_right (iInf₂_le x ⟨hx,h5,h6⟩) _)
  rw [h2]
  exact P580.margin_ge _ _ _ hy hF h3 hU hMF ccw

/-- A record of the run close to the target depth. -/
theorem ladder_record {q : Charge} (J : S08.Filling)
    (hq : segmentFrom q.run.filling q.run.slot coins = some q.run.trace) {ε : ℝ}
    (h : q.ladderError < ENNReal.ofReal ε) : ∃ c : Fin 2, F10.recordIn ((q.observation J).coordinate c)
      (if c = 0 then ((q.observation J).placement.leftDepth) else (q.observation J).placement.rightDepth) ε := by
  unfold Charge.ladderError at h
  obtain ⟨c,h⟩ := iInf_lt_iff.1 h
  obtain ⟨v,h⟩ := iInf_lt_iff.1 h
  obtain ⟨⟨h0,hv,hrec⟩,h⟩ := iInf_lt_iff.1 h
  have hB := (run_budget hq).2
  have h1 := abs_lt.1 (ENNReal.ofReal_lt_ofReal_iff'.1 h).1
  refine ⟨c,v,h0,hv.trans hB,fun u hu => ?_,?_⟩
  · rw [obs_sum q J (hv.trans hB), obs_sum q J (by omega)]; exact hrec u hu
  · rw [obs_sum q J (hv.trans hB)]
    have e : (if c = 0 then ((q.observation J).placement.leftDepth) else (q.observation J).placement.rightDepth) =
        ((if c = 0 then q.leftDepth else q.rightDepth : ℕ) : ℝ) := by
      split_ifs <;> rfl
    rw [e]
    push_cast at h1 ⊢
    constructor <;> linarith

/-- The tag which names the prescription `k` in the aperture of the label `i` of base `a`. -/
def seedOf (a : Fin d) (i : Fin 2) : Fin (2*d) := ⟨2*a.1+i.1, by omega⟩

theorem tagged_eq {k : ℕ} {q : Charge} (hq : chargeAt z t r a i past k = some q) (g : S21.AuxiliaryTag d)
    (h1 : g.seed = seedOf a i) (h2 : g.path.1 = k) (hk : k < 2*d) (h3 : tagPast g = past) :
    taggedHelper z t r a g = q.observation (z.trace.fillingAt q.aperture.step) := by
  have e1 : g.seed.val / 2 = a.val := by rw [h1]; unfold seedOf; dsimp only; omega
  have e2 : (if g.seed.val % 2 = 0 then (0 : Fin 2) else 1) = i := by
    rw [h1]; unfold seedOf; dsimp only; split_ifs with h <;> omega
  unfold taggedHelper
  rw [ite_eq_left ⟨e1,by omega⟩, e2, h2, h3, hq]

end CriticalFK.P581
