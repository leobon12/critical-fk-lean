import CriticalFK.P569Change
import CriticalFK.P569Cut
import CriticalFK.S18StatementsRepairs

/-! P569: one input, one output of a recipe, and what follows from smallness at the shell. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- What a recipe does, for one input and one output. -/
structure Change (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (C : ℝ≥0) (M : ℝ) (s : S15.Shell)
    (ω ω' : Ω) : Prop where
  len : P02.IsLocalLengthMetric (x.metric ξ D ω)
  len' : P02.IsLocalLengthMetric (x.metric ξ D ω')
  weight : ∃ f : ℂ → ℝ, Continuous f ∧ (∀ z, |f z| ≤ M) ∧
    (∀ z ∉ Metric.closedBall s.center (2 * s.radius), f z = 0) ∧
    Weighted ξ.val f (x.metric ξ D ω) (x.metric ξ D ω') ∧
    Weighted ξ.val (fun z => -f z) (x.metric ξ D ω') (x.metric ξ D ω) ∧ x.field ω' = x.field ω + regular ⊤ f
  area : AreaRead (x.field ω) (x.height ω)
  area' : AreaRead (x.field ω') (x.height ω')
  comp : x.NormalizedComparison 0 ω
  comp' : x.NormalizedComparison 0 ω'
  settled : Settled x ξ.val ω
  upper : S17.UpperAt (x.passage ξ.val 0) (x.metric ξ D ω) C ω
  low : ∀ L, SameLower x ξ.val ((Metric.closedBall s.center (4 * s.radius))ᶜ ∩ Metric.ball 0 L) ω ω'

/-- Smallness at the shell for the input. -/
structure Tiny (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (v : S18.Witness prototypeChart.1) (θ : ℝ)
    (s : S15.Shell) (ω : Ω) : Prop where
  radius : 0 < s.radius
  disk : ∀ z : prototypeChart.1, dist z.1 s.center ≤ 40 * s.radius → z ∈ v.U
  far₀ : 40 * s.radius < dist v.p₀.1 s.center
  far₁ : 40 * s.radius < dist v.p₁.1 s.center
  small : ∀ a b : prototypeChart.1, dist a.1 s.center ≤ 40 * s.radius → dist b.1 s.center ≤ 40 * s.radius →
    P02.internalDistance (x.metric ξ D ω) v.U a b ≤ ENNReal.ofReal θ
  mass : areaOf (x.field ω) (Metric.closedBall s.center (2 * s.radius)) ≤ ENNReal.ofReal θ

variable {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {C : ℝ≥0} {M θ : ℝ} {s : S15.Shell} {ω ω' : Ω}
  {v : S18.Witness prototypeChart.1}

theorem distances (h : Change x ξ D C M s ω ω') (hM : 0 ≤ M) (ht : Tiny x ξ D v θ s ω) (hθ : 0 ≤ θ) (hs : v.Safe)
    (a b : prototypeChart.1) :
    P02.internalDistance (x.metric ξ D ω') v.W a b ≤ P02.internalDistance (x.metric ξ D ω) v.W a b +
      ENNReal.ofReal (Real.exp (2 * (ξ.val * M)) * θ) ∧
    P02.internalDistance (x.metric ξ D ω) v.W a b ≤ P02.internalDistance (x.metric ξ D ω') v.W a b +
      ENNReal.ofReal (Real.exp (2 * (ξ.val * M)) * θ) := by
  obtain ⟨f, hf, hfM, hf0, h1, h2, -⟩ := h.weight
  have hξ : (0:ℝ) ≤ ξ.val := le_of_lt ξ.2
  have hUW : v.U ⊆ v.W := subset_closure.trans hs.2.2.2.1
  have hball {z : prototypeChart.1} (hz : z.1 ∈ Metric.closedBall s.center (2 * s.radius)) :
      dist z.1 s.center ≤ 40 * s.radius := (Metric.mem_closedBall.1 hz).trans (by linarith [ht.radius])
  have hρ : ∀ u w : prototypeChart.1, u.1 ∈ Metric.closedBall s.center (2 * s.radius) →
      w.1 ∈ Metric.closedBall s.center (2 * s.radius) →
      P02.internalDistance (x.metric ξ D ω) v.W u w ≤ ENNReal.ofReal θ := fun u w hu hw =>
    (P02.internalDistance_anti _ hUW _ _).trans (ht.small u w (hball hu) (hball hw))
  have hE : 1 ≤ Real.exp (ξ.val * M) := Real.one_le_exp (mul_nonneg hξ hM)
  have hE2 : Real.exp (2 * (ξ.val * M)) = Real.exp (ξ.val * M) * Real.exp (ξ.val * M) := by
    rw [← Real.exp_add]; ring_nf
  constructor
  · refine (weighted_internal_add hξ hf h.len h.len' h1 (fun z => (abs_le.1 (hfM z)).2) hf0 hρ a b).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine add_le_add_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hθ)) _
    rw [hE2]; exact le_mul_of_one_le_left (Real.exp_pos _).le hE
  · refine (weighted_internal_add (f := fun z => -f z) (M := M) (c := s.center) (R := 2 * s.radius) hξ hf.neg h.len' h.len h2
      (fun z => by linarith [(abs_le.1 (hfM z)).1]) (fun z hz => by simp [hf0 z hz])
      (ρ := ENNReal.ofReal (Real.exp (ξ.val * M)) * ENNReal.ofReal θ) (fun u w hu hw => ?_) a b).trans ?_
    · exact (weighted_internal_le hξ hf h.len h1 (fun z => (abs_le.1 (hfM z)).2) _ u w).trans
        (mul_le_mul_right (hρ u w hu hw) _)
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← hE2]

theorem exits {d d' : P02.Distance prototypeChart.1} {ρ : ℝ≥0∞}
    (h : ∀ a b, P02.internalDistance d' v.W a b ≤ P02.internalDistance d v.W a b + ρ) (p : prototypeChart.1) :
    v.exit d' p ≤ v.exit d p + ρ := weighted_exit_add (B := v.W \ v.K) fun y => h p y

/-- U9.5c, exterior cutting, for one output. -/
theorem cutting (hx : ∀ j, 0 < x.unit j) (hE : S17.Splicing (x.passage ξ.val 0))
    (hpu : (x.passage ξ.val 0).PositiveUnits) (h : Change x ξ D C M s ω ω') (ht : Tiny x ξ D v θ s ω) :
    S18.U9_5c_cutting (x.passage ξ.val 0) ω ω' v.U {z | dist z.1 s.center < 8 * s.radius} v.p₀ v.p₁
      (ENNReal.ofReal (C * θ)) := by
  intro K hK hKU t hc
  have hr := ht.radius
  rcases cut hx h.comp h.comp' h.settled hE.1 hpu (R₁ := 4 * s.radius) (R := 6 * s.radius) (by linarith) h.low hc
    (by linarith [ht.far₀]) (by linarith [ht.far₁]) with h1 | ⟨X, Y, a, b, hX, hY, hab, h1, h2⟩
  · exact Or.inl (S17.F_U_le_certificate _ _ _ _ _ _ ⟨K, hK, hKU, h1⟩)
  · refine Or.inr ⟨X, Y, a, b, by change dist X.1 _ < _; linarith, by change dist Y.1 _ < _; linarith,
      by exact_mod_cast hab, S17.F_U_le_certificate _ _ _ _ _ _ ⟨K, hK, hKU, h1⟩,
      S17.F_U_le_certificate _ _ _ _ _ _ ⟨K, hK, hKU, h2⟩, ?_⟩
    have h3 := ht.small X Y (by linarith) (by linarith)
    refine (P363.F_U_le_internal hE.1.1 h.upper (h3.trans_lt ENNReal.ofReal_lt_top)).trans ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right h3 _

theorem certificates (hx : ∀ j, 0 < x.unit j) (hE : S17.Splicing (x.passage ξ.val 0))
    (hpu : (x.passage ξ.val 0).PositiveUnits) (hs : v.Safe) (h : Change x ξ D C M s ω ω') (ht : Tiny x ξ D v θ s ω)
    (hS : S17.SmallCircuitsAt (x.passage ξ.val 0) ω) :
    S17.F_U (x.passage ξ.val 0) ω v.U v.p₀ v.p₁ ≤
      S17.F_U (x.passage ξ.val 0) ω' v.U v.p₀ v.p₁ + ENNReal.ofReal (C * θ) := by
  have hne : v.p₀ ≠ v.p₁ := hs.2.2.2.2.2.2.2.2.1
  conv_rhs => rw [S17.F_U, ite_eq_right hne]
  simp only [ENNReal.iInf_add]
  refine le_iInf fun t => le_iInf fun ⟨K, hK, hKU, hc⟩ => ?_
  rcases cutting hx hE hpu h ht K hK hKU t hc with h1 | ⟨X, Y, a, b, -, -, hab, h1, h2, h3⟩
  · exact h1.trans le_self_add
  · calc _ ≤ S17.F_U (x.passage ξ.val 0) ω v.U v.p₀ X + S17.F_U (x.passage ξ.val 0) ω v.U X v.p₁ :=
        P363.F_U_triangle hE hpu hS _ _ _ _
      _ ≤ a + (ENNReal.ofReal (C * θ) + b) := add_le_add h1
        ((P363.F_U_triangle hE hpu hS _ _ Y _).trans (add_le_add h3 h2))
      _ = (a + b) + ENNReal.ofReal (C * θ) := by ring
      _ ≤ t + ENNReal.ofReal (C * θ) := add_le_add_left hab _

theorem heights (h : Change x ξ D C M s ω ω') (hM : 0 ≤ M) (ht : Tiny x ξ D v θ s ω) (hθ : 0 ≤ θ) {k : ℝ} (hk : 0 ≤ k)
    (ha : |x.height ω| ≤ k) (hsmall : Real.exp (2 * M) * θ * Real.exp (2 * k) ≤ 1 / 2) :
    |x.height ω'| ≤ k + Real.exp (2 * M) * θ * Real.exp (2 * k) := by
  obtain ⟨f, hf, hfM, hf0, -, -, hF⟩ := h.weight
  obtain ⟨h1, h2⟩ := area_change hf (x.field ω) (fun z => (abs_le.1 (hfM z)).2) hM hf0
  have hm : ENNReal.ofReal (Real.exp (2 * M)) * areaOf (x.field ω) (Metric.closedBall s.center (2 * s.radius)) ≤
      ENNReal.ofReal (Real.exp (2 * M) * θ) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; exact mul_le_mul_right ht.mass _
  rw [← hF, h.area.mass, h.area'.mass] at h1 h2
  have hδ : 0 ≤ Real.exp (2 * M) * θ := by positivity
  have conv {a b : ℝ} (h : ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp b) +
      ENNReal.ofReal (Real.exp (2 * M) * θ)) : Real.exp a ≤ Real.exp b + Real.exp (2 * M) * θ := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hδ] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  exact height_change hk ha hδ hsmall (conv (h1.trans (add_le_add_right hm _))) (conv (h2.trans (add_le_add_right hm _)))

#print axioms cutting
#print axioms certificates
#print axioms distances
#print axioms heights
end CriticalFK.P569
