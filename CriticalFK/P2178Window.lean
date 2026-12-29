import CriticalFK.P2178Defs

/-! P2178: an interface whose slots are known at a dense set of depths. If close slots have close edges (`Even`), and at a dense set of depths c the edges tend to known points P c, then every part of the interface has the limit closure of these points (`part_eq`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2178
open I01 P1548 P2153

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

theorem goes_floor (hs : Tendsto y.primary.scale atTop atTop) {c : ℝ} (hc : 0 ≤ c) : Goes y (fun j => ⌊c * y.primary.scale j⌋₊) c := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc).comp hs
  exact h

theorem mem_limit {A : ℕ → Set ST1.Sphere} {z : ST1.Sphere} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ w ∈ A j, dist w z < ε) : z ∈ spatialUpperLimit A := by
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, ⟨w, hw, hd⟩, hj⟩ := ((h ε hε).and (eventually_ge_atTop k)).exists
  exact ⟨w, mem_iUnion₂.2 ⟨j, hj, hw⟩, by rwa [dist_comm]⟩

theorem limit_mem {A : ℕ → Set ST1.Sphere} {z : ST1.Sphere} (h : z ∈ spatialUpperLimit A) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ j in atTop, ∃ w ∈ A j, dist z w < ε := by
  refine frequently_atTop.2 fun k => ?_
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 h k) ε hε
  obtain ⟨j, hj, hw⟩ := mem_iUnion₂.1 hw
  exact ⟨j, hj, w, hw, hd⟩

/-- A finite net of good points in an interval. -/
theorem net {D : Set ℝ} {φ ψ : ℝ} (hφ : φ < ψ) (hD : ∀ u w, φ ≤ u → u < w → w ≤ ψ → ∃ c ∈ D, u < c ∧ c < w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset ℝ, (∀ c ∈ T, c ∈ D ∧ φ < c ∧ c < ψ) ∧ ∀ t ∈ Icc φ ψ, ∃ c ∈ T, |t - c| < δ := by
  have hc : IsCompact (Icc φ ψ) := isCompact_Icc
  obtain ⟨T, h1, h2⟩ := hc.elim_finite_subcover_image (b := {c | c ∈ D ∧ φ < c ∧ c < ψ}) (c := fun c => Metric.ball c δ) (fun _ _ => Metric.isOpen_ball) fun t ht => by
    have : ∃ c ∈ D, max φ (t - δ) < c ∧ c < min ψ (t + δ) := by
      obtain ⟨c, h1, h2, h3⟩ := hD (max φ (t - δ)) (min ψ (t + δ)) (le_max_left _ _) (max_lt (lt_min hφ (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))) (min_le_left _ _)
      exact ⟨c, h1, h2, h3⟩
    obtain ⟨c, h1, h2, h3⟩ := this
    obtain ⟨a1, a2⟩ := max_lt_iff.1 h2
    obtain ⟨a3, a4⟩ := lt_min_iff.1 h3
    exact mem_iUnion₂.2 ⟨c, ⟨h1, a1, a3⟩, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  refine ⟨h2.1.toFinset, fun c hc => h1 (h2.1.mem_toFinset.1 hc), fun t ht => ?_⟩
  obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 (h2.2 ht)
  exact ⟨c, h2.1.mem_toFinset.2 hc, by rwa [Metric.mem_ball, Real.dist_eq] at h⟩

/-- At the depth c the edges of the slots S tend to the points of P c. -/
def Tells (y : RawSurfaceData Ω) (ω : Ω) (S : ℕ → ℕ → ℕ → Prop) (L : ℝ) (P : ℝ → Set ST1.Sphere) : Prop :=
  (∀ φ ψ, 0 ≤ φ → φ < ψ → ψ ≤ L → ∃ c, (∃ z, z ∈ P c) ∧ φ < c ∧ c < ψ) ∧
  ∀ c, 0 < c → c < L → ∀ z ∈ P c, ∀ n : ℕ → ℕ, Goes y n c → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ ℓ, S j (n j) ℓ ∧ (trace y ω j ℓ).Nonempty ∧ ∀ w ∈ trace y ω j ℓ, dist w z < ε

theorem part_eq (hs : Tendsto y.primary.scale atTop atTop) {F : ℕ → List (ℕ × ℕ)} {S : ℕ → ℕ → ℕ → Prop} {L : ℝ} (hF : Shown y F S L) (hE : Even y ω S) {P : ℝ → Set ST1.Sphere}
    (hP : Tells y ω S L P) {φ ψ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ < L) : Show y ω F φ ψ = closure {z | ∃ c, φ < c ∧ c < ψ ∧ z ∈ P c} := by
  have hpos := hs.eventually_gt_atTop 0
  refine Subset.antisymm (fun z hz => ?_) (closure_minimal ?_ (isClosed_iInter fun _ => isClosed_closure))
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨δ, hδ, hev⟩ := hE _ hε3
    obtain ⟨T, t1, t2⟩ := net (D := {c | ∃ z, z ∈ P c}) h1 (fun u w a1 a2 a3 => hP.1 u w (h0.trans a1) a2 (a3.trans h2.le)) (half_pos hδ)
    have hT : ∀ᶠ j in atTop, ∀ c ∈ T, ∃ n ℓ z, z ∈ P c ∧ S j n ℓ ∧ (trace y ω j ℓ).Nonempty ∧ (∀ w ∈ trace y ω j ℓ, dist w z < ε / 3) ∧ |(n : ℝ) / y.primary.scale j - c| < δ / 2 := by
      refine (Filter.eventually_all_finset T).2 fun c hc => ?_
      obtain ⟨⟨z, hz⟩, a1, a2⟩ := t1 c hc
      have g := goes_floor hs (h0.trans a1.le)
      filter_upwards [hP.2 c (h0.trans_lt a1) (a2.trans h2) z hz _ g _ hε3, Metric.tendsto_nhds.1 g _ (half_pos hδ)] with j ⟨ℓ, b1, b2, b3⟩ b4
      exact ⟨_, ℓ, z, hz, b1, b2, b3, by rwa [Real.dist_eq] at b4⟩
    obtain ⟨j, ⟨w, hw, hd⟩, k1, k2, k3, k4⟩ := ((limit_mem hz hε3).and_eventually ((hF.2 ψ h2).and (hev.and (hT.and hpos)))).exists
    obtain ⟨⟨ℓ, n⟩, ⟨m1, m2, m3⟩, hw⟩ := mem_iUnion₂.1 hw
    dsimp only at m2 m3 hw
    obtain ⟨c, hc, hcd⟩ := t2 ((n : ℝ) / y.primary.scale j) ⟨(le_div_iff₀ k4).2 m2, (div_le_iff₀ k4).2 m3⟩
    obtain ⟨n', ℓ', z', b0, b1, ⟨w', hw'⟩, b3, b4⟩ := k3 c hc
    refine ⟨z', ⟨c, (t1 c hc).2.1, (t1 c hc).2.2, b0⟩, ?_⟩
    have e : |(n : ℝ) - n'| ≤ δ * y.primary.scale j := by
      have h3 : |(n : ℝ) / y.primary.scale j - n' / y.primary.scale j| ≤ δ := by
        rw [abs_lt] at hcd b4
        exact abs_le.2 ⟨by linarith [hcd.1, b4.2], by linarith [hcd.2, b4.1]⟩
      rwa [← sub_div, abs_div, abs_of_pos k4, div_le_iff₀ k4] at h3
    have h4 := k2 n n' ℓ ℓ' ((k1 n ℓ m3).1 m1) b1 e w hw w' hw'
    linarith [dist_triangle4 z w w' z', b3 w' hw']
  · rintro z ⟨c, a1, a2, hz⟩
    have g := goes_floor hs (h0.trans a1.le)
    refine mem_limit fun ε hε => ?_
    filter_upwards [hP.2 c (h0.trans_lt a1) (a2.trans h2) z hz _ g ε hε, hF.2 ψ h2, hpos, g.eventually_const_lt a1, g.eventually_lt_const a2, g.eventually_const_lt (h0.trans_lt a1)]
      with j ⟨ℓ, b1, ⟨w, hw⟩, b3⟩ k1 k2 k3 k4 k5
    have k3 := ((lt_div_iff₀ k2).1 k3).le
    have k4 := ((div_lt_iff₀ k2).1 k4).le
    have k6 : 0 < ⌊c * y.primary.scale j⌋₊ := by
      have := (lt_div_iff₀ k2).1 k5
      rw [zero_mul] at this
      exact_mod_cast this
    exact ⟨w, mem_iUnion₂.2 ⟨(ℓ, _), ⟨(k1 _ ℓ k4).2 k6 b1, k3, k4⟩, hw⟩, b3 w hw⟩

end CriticalFK.P2178
