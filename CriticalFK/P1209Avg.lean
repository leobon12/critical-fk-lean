import CriticalFK.P1209Nested
import CriticalFK.P1187Records

/-! P1209: the averaged errors on the two sides, each in its own chart, are small
together along one sequence of radii. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE.LocalSets
namespace CriticalFK.P1209
open S10 P801 P1183
open P25 hiding side_bound
open P25.Disc
open P1187 (up side_bound measurable_J)

variable {Ω : Type} {𝒢 𝒢' 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W W₂ W' W₂' : Ω → S10.Wall} {s s₂ s' s₂' : Side} {A₀ G A₀' G' : Set Ω}
  {X X₂ M X' X₂' M' : PlaneTest → Ω → ℝ} {c c' : Ω → ℝ} {v v' : Ω → ℂ → ℝ} {r r' : Ω × ℂ → ℝ}

/-- The averaged error of one side in the chart `(k, n)`, seen from the point `z`. -/
def JS (k n : ℕ) (A₀ G : Set Ω) (W W₂ : Ω → S10.Wall) (s s₂ : Side) (c : Ω → ℝ) (r : Ω × ℂ → ℝ)
    (z : ℂ) (η T ρ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  P1187.J η T ρ (up (lft n) (WA k n A₀ W s ω)) (up (lft n) (WC k n A₀ G W W₂ s s₂ ω)) z
    fun y => dif k n c r (ω, y)

omit [IsProbabilityMeasure P] in
theorem measurable_JS (D : SideData 𝒢 𝒥 P W W₂ s s₂ A₀ G X X₂ M c v r) (k n : ℕ) (z : ℂ)
    (η T ρ : ℝ) : Measurable (JS k n A₀ G W W₂ s s₂ c r z η T ρ) := by
  have h := D.le1.trans D.le2
  exact measurable_J
    ((P1187.measurable_up _).comp (measurable_WA k n s (D.mW.mono h le_rfl) (h _ D.mA)))
    (fun ω => P1187.up_rel _ _)
    ((P1187.measurable_up _).comp (measurable_WC k n s s₂ (D.mW.mono h le_rfl)
      (D.mW₂.mono D.le2 le_rfl) (h _ D.mA) (D.le2 _ D.mG)))
    (fun ω => P1187.up_rel _ _) (measurable_dif k n (D.mc.mono h le_rfl) D.mr) η T ρ z

theorem simply_up {W : S10.Wall} (hW : W.Valid) {k n : ℕ} {s : Side}
    (h : sid (rationalPoint k) W s ≤ dsk n) :
    ∀ y ∈ H \ up (lft n) (sid (rationalPoint k) W s),
      IsSimplyConnected (connectedComponentIn (H \ up (lft n) (sid (rationalPoint k) W s)) y) :=
  P1187.up_simply (lifts_of_dsk h) (P1187.simply_component (P1132.simply (sid_disk hW h).1))

theorem bound_JS (D : SideData 𝒢 𝒥 P W W₂ s s₂ A₀ G X X₂ M c v r) (k n : ℕ) (z : ℂ)
    {η : ℝ} (hη : 0 < η) (T : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∫⁻ ω, JS k n A₀ G W W₂ s s₂ c r z η T ρ ω ∂P ≤ kap η T * mass (ball 0 ρ) := by
  have h := D.le1.trans D.le2
  refine side_bound (nested D k n) D.le1
    ((P1187.measurable_up _).comp (measurable_WA k n s D.mW D.mA)) (fun ω => P1187.up_rel _ _)
    ((P1187.measurable_up _).comp (measurable_WC k n s s₂ (D.mW.mono D.le1 le_rfl)
      D.mW₂ (D.le1 _ D.mA) D.mG)) (fun ω => P1187.up_rel _ _)
    (measurable_dif k n (D.mc.mono h le_rfl) D.mr) D.le2 ?_ hη T hρ z
  filter_upwards [D.valid] with ω hv y hy
  by_cases hL : ω ∈ A₀ ∧ sid (rationalPoint k) (W ω) s ≤ dsk n
  · have e : WA k n A₀ W s ω = sid (rationalPoint k) (W ω) s := ite_eq_left hL
    simp only [e] at hy ⊢
    exact simply_up (hv hL.1) hL.2 y hy
  · have e : WA k n A₀ W s ω = ⊥ := ite_eq_right hL
    rw [e, P1187.compl_up] at hy
    exact hy.2.elim

/-- **The two averages are small together.** -/
theorem small (D : SideData 𝒢 𝒥 P W W₂ s s₂ A₀ G X X₂ M c v r)
    (D' : SideData 𝒢' 𝒥 P W' W₂' s' s₂' A₀' G' X' X₂' M' c' v' r') (k n k' n' : ℕ) (z z' : ℂ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ᶠ j in atTop,
      JS k n A₀ G W W₂ s s₂ c r z t t⁻¹ (rn j) ω +
        JS k' n' A₀' G' W' W₂' s' s₂' c' r' z' t t⁻¹ (rn j) ω ≤
          ENNReal.ofReal ε * mass (ball 0 (rn j)) := by
  set L : ℝ → ℕ → Ω → ℝ≥0∞ := fun t j ω => (mass (ball 0 (rn j)))⁻¹ *
    (JS k n A₀ G W W₂ s s₂ c r z t t⁻¹ (rn j) ω +
      JS k' n' A₀' G' W' W₂' s' s₂' c' r' z' t t⁻¹ (rn j) ω) with hL
  have mL : ∀ t j, Measurable (L t j) := fun t j =>
    ((measurable_JS D k n z t t⁻¹ (rn j)).add (measurable_JS D' k' n' z' t t⁻¹ (rn j))).const_mul _
  set F : ℝ → Ω → ℝ≥0∞ := fun t ω => liminf (fun j => L t j ω) atTop with hF
  have mF : ∀ t, Measurable (F t) := fun t => Measurable.liminf (mL t)
  have hFi : ∀ t, 0 < t → ∫⁻ ω, F t ω ∂P ≤ 2 * kap t t⁻¹ := by
    intro t ht
    refine (lintegral_liminf_le (mL t)).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨j, hj⟩ := hb.exists
    refine hj.trans ?_
    have hm := mass_pos (rn_pos j) (rn_lt j)
    have hm' : mass (ball 0 (rn j)) ≠ ⊤ := (mass_lt_top (rn_lt j)).ne
    rw [hL]
    simp only
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hm),
      lintegral_add_left (measurable_JS D k n z t t⁻¹ (rn j))]
    calc _ ≤ (mass (ball 0 (rn j)))⁻¹ * (kap t t⁻¹ * mass (ball 0 (rn j)) +
          kap t t⁻¹ * mass (ball 0 (rn j))) :=
          mul_le_mul_right (add_le_add (bound_JS D k n z ht t⁻¹ (rn_lt j))
            (bound_JS D' k' n' z' ht t⁻¹ (rn_lt j))) _
      _ = 2 * kap t t⁻¹ * ((mass (ball 0 (rn j)))⁻¹ * mass (ball 0 (rn j))) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hm hm', mul_one]
  set K : ℝ := 4 + 4 * Real.exp (Real.log 48 / 2) with hK
  have hkap : ∀ m, ∫⁻ ω, F (dn m) ω ∂P ≤ ENNReal.ofReal (2 * (K * dn m)) := fun m => by
    have hd := dn_pos m
    refine (hFi _ hd).trans_eq ?_
    rw [kap, inv_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; rw [hK]; ring
  have hinf : ∀ m₀ : ℕ, ∫⁻ ω, ⨅ m, F (dn (m + m₀)) ω ∂P = 0 := by
    intro m₀
    have hl : Tendsto (fun m => ENNReal.ofReal (2 * (K * dn (m + m₀)))) atTop (𝓝 0) := by
      have := ((((tendsto_nhdsWithin_iff.1 dn_lim).1.comp
        (tendsto_add_atTop_nat m₀)).const_mul K).const_mul 2)
      simpa using ENNReal.tendsto_ofReal this
    exact le_zero_iff.1 (ge_of_tendsto' hl fun m =>
      (lintegral_mono fun ω => iInf_le _ m).trans (hkap _))
  have h0 := ae_all_iff.2 fun m₀ =>
    (lintegral_eq_zero_iff (Measurable.iInf fun m => mF (dn (m + m₀)))).1 (hinf m₀)
  filter_upwards [h0] with ω h0 ε hε
  obtain ⟨m₀, hm₀⟩ := (((tendsto_nhdsWithin_iff.1 dn_lim).1.eventually_lt_const hε)).exists_forall_of_atTop
  have h1 : ⨅ m, F (dn (m + m₀)) ω < ENNReal.ofReal ε :=
    (h0 m₀).trans_lt (ENNReal.ofReal_pos.2 hε)
  obtain ⟨m, hm⟩ := iInf_lt_iff.1 h1
  refine ⟨dn (m + m₀), dn_pos _, hm₀ _ (Nat.le_add_left _ _), ?_⟩
  refine (frequently_lt_of_liminf_lt (by isBoundedDefault) hm).mono fun j hj => ?_
  have hp := mass_pos (rn_pos j) (rn_lt j)
  have hp' : mass (ball 0 (rn j)) ≠ ⊤ := (mass_lt_top (rn_lt j)).ne
  have := mul_le_mul_left hj.le (mass (ball 0 (rn j)))
  rw [hL] at this
  simp only at this
  rwa [mul_right_comm, ENNReal.inv_mul_cancel hp hp', one_mul] at this

end CriticalFK.P1209
