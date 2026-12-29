import CriticalFK.P569Shared
import CriticalFK.P570Covers
import CriticalFK.P570Output

/-! U9.5c for the actual visits: exterior cutting and the joint error record. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01

theorem cutting_mono {Ω : Type} {O : Window} {W : ℕ → Type} {E : S17.PassageData Ω O W} {ω ω' : Ω} {U A B : Set O}
    {p q : O} {e e' : ℝ≥0∞} (h : S18.U9_5c_cutting E ω ω' U A p q e) (hAB : A ⊆ B) (he : e ≤ e') :
    S18.U9_5c_cutting E ω ω' U B p q e' := fun K hK hKU t ht => by
  rcases h K hK hKU t ht with h | ⟨a, b, s, u, h1, h2, h3, h4, h5, h6⟩
  exacts [Or.inl h, Or.inr ⟨a, b, s, u, hAB h1, hAB h2, h3, h4, h5, h6.trans he⟩]

theorem U9_5c_cutting_actual_of (h6 : CriticalFK.I01.L9_6_actual) (hv : CriticalFK.I01.Visits_actual)
    (ha : CriticalFK.I01.U9_5a_actual) : CriticalFK.I01.U9_5c_cutting_actual := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg η₀ hη₀
  obtain ⟨M, hM0, hM⟩ := recipes_bounded (h6 ξ D hD Ω x hu h0 h1 hg).1.2.2.1
  obtain ⟨r, ⟨r1, r2, r3, r4⟩, hr⟩ := shared h6 hv ha ξ D hD Ω x hu h0 h1 hg η₀ hη₀ M hM (fun _ => True)
    (Eventually.of_forall fun _ => trivial) (factor x.val ξ D + 1) (by positivity)
  have hx := x.property.1
  refine ⟨r, r1, r2, r3, r4, fun N e he => (hr N e he).mono ?_⟩
  rintro ω ⟨θ, hθ, e1, -, -, htiny, hch⟩
  refine hch.mono fun ω' h => ?_
  have h2 := cutting hx.2.2.1 (P546.splicing P502.PrimalReaders_of x.val ξ.val 0) (P546.units hx ξ.val 0) h.1 htiny
  refine cutting_mono (E := visitPassage x.val ξ) (ω := ω) (ω' := ω') h2 ?_ ?_
  · intro z hz
    have h4 : (shellGeometry.enlargement : ℝ) = 4 := by norm_num [shellGeometry]
    change dist z.1 _ < 2 * shellGeometry.enlargement * _
    rw [h4]; norm_num; exact hz
  · rw [e1]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hθ.le)

theorem abs_of_errors {a b : ℝ≥0∞} {e : ℝ} (he : 0 ≤ e) (ha : a < ∞) (h1 : b ≤ a + ENNReal.ofReal e)
    (h2 : a ≤ b + ENNReal.ofReal e) : b < ∞ ∧ |b.toReal - a.toReal| ≤ e := by
  have hb : b < ∞ := h1.trans_lt (ENNReal.add_lt_top.2 ⟨ha, ENNReal.ofReal_lt_top⟩)
  refine ⟨hb, abs_le.2 ⟨?_, ?_⟩⟩
  · have := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hb, ENNReal.ofReal_lt_top⟩).ne h2
    rw [ENNReal.toReal_add hb.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] at this
    linarith
  · have := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨ha, ENNReal.ofReal_lt_top⟩).ne h1
    rw [ENNReal.toReal_add ha.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] at this
    linarith

/-- The inequalities of the event pass to the output. -/
theorem relaxed_of {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ e : ℝ}
    {ω ω' : OrdinaryProposalSample Ω} (he : 0 ≤ e) (hs : (visitWitness x ξ D η₀).Safe)
    (hη : 0 ≤ (visitChoice x ξ D η₀).1) (hη' : (visitChoice x ξ D η₀).1 ≤ upperReal x ξ D) (hω : ω ∈ visitEvent x ξ D η₀)
    (h1 : (visitWitness x ξ D η₀).length (visitMetric x ξ D ω') ≤
      (visitWitness x ξ D η₀).length (visitMetric x ξ D ω) + ENNReal.ofReal e)
    (h2 : (visitWitness x ξ D η₀).length (visitMetric x ξ D ω) ≤
      (visitWitness x ξ D η₀).length (visitMetric x ξ D ω') + ENNReal.ofReal e)
    (h3 : ∀ p, (visitWitness x ξ D η₀).exit (visitMetric x ξ D ω) p ≤
      (visitWitness x ξ D η₀).exit (visitMetric x ξ D ω') p + ENNReal.ofReal e)
    (h4 : S17.F_U (visitPassage x ξ) ω (visitWitness x ξ D η₀).U (visitWitness x ξ D η₀).p₀ (visitWitness x ξ D η₀).p₁ ≤
      S17.F_U (visitPassage x ξ) ω' (visitWitness x ξ D η₀).U (visitWitness x ξ D η₀).p₀ (visitWitness x ξ D η₀).p₁ +
        ENNReal.ofReal e)
    (h5 : |x.height ω'.1.1| ≤ ((visitChoice x ξ D η₀).2.2 : ℝ) + e) : ω' ∈ relaxedEvent x ξ D η₀ e := by
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, -⟩ := hω
  have hA := hs.2.2.2.2.2.2.2.2.2.1
  have hA₁ := hs.2.2.2.2.2.2.2.2.2.2.1
  have hs₀ : 1 < (visitWitness x ξ D η₀).s₀ := hs.2.2.2.2.2.2.2.2.2.2.2.2
  -- a linear lower bound passes to the output
  have key {k : ℝ} (hk : 0 ≤ k) {a a' : ℝ≥0∞}
      (h : ENNReal.ofReal k * (visitWitness x ξ D η₀).length (visitMetric x ξ D ω) ≤ a)
      (h' : a ≤ a' + ENNReal.ofReal e) :
      ENNReal.ofReal k * (visitWitness x ξ D η₀).length (visitMetric x ξ D ω') ≤ a' + ENNReal.ofReal ((1 + k) * e) := by
    calc _ ≤ ENNReal.ofReal k * ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω) + ENNReal.ofReal e) :=
        mul_le_mul_right h1 _
      _ = ENNReal.ofReal k * (visitWitness x ξ D η₀).length (visitMetric x ξ D ω) + ENNReal.ofReal (k * e) := by
        rw [mul_add, ENNReal.ofReal_mul hk]
      _ ≤ a' + ENNReal.ofReal e + ENNReal.ofReal (k * e) := add_le_add_left (h.trans h') _
      _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add he (by positivity)]; ring_nf
  refine ⟨g1.le.trans h2, ?_, ?_, ?_, h5⟩
  · rw [ENNReal.ofReal_add (by linarith) he]
    exact h1.trans (add_le_add_left g2.le _)
  · rintro p (rfl | rfl)
    exacts [key (by linarith) g3.le (h3 _), key (by linarith) g4.le (h3 _)]
  · refine (key (sub_nonneg.2 hη') g5.le h4).trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right (by linarith) he

/-- The clauses for one input and one output, except the path and the density. -/
def Near {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ ε : ℝ)
    (ω ω' : OrdinaryProposalSample Ω) : Prop :=
    ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω) < ∞ ∧
      (visitWitness x ξ D η₀).length (visitMetric x ξ D ω') < ∞ ∧
      |((visitWitness x ξ D η₀).length (visitMetric x ξ D ω')).toReal -
        ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω)).toReal| ≤ ε) ∧
    (∀ p ∈ ({(visitWitness x ξ D η₀).p₀, (visitWitness x ξ D η₀).p₁} : Set prototypeChart.1),
      (visitWitness x ξ D η₀).exit (visitMetric x ξ D ω) p < ∞ ∧
      (visitWitness x ξ D η₀).exit (visitMetric x ξ D ω') p < ∞ ∧
      |((visitWitness x ξ D η₀).exit (visitMetric x ξ D ω') p).toReal -
        ((visitWitness x ξ D η₀).exit (visitMetric x ξ D ω) p).toReal| ≤ ε) ∧
    S17.F_U (visitPassage x ξ) ω (visitWitness x ξ D η₀).U (visitWitness x ξ D η₀).p₀ (visitWitness x ξ D η₀).p₁ ≤
      S17.F_U (visitPassage x ξ) ω' (visitWitness x ξ D η₀).U (visitWitness x ξ D η₀).p₀ (visitWitness x ξ D η₀).p₁ +
        ENNReal.ofReal ε ∧
    ω' ∈ relaxedEvent x ξ D η₀ ε

theorem output_spec {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric}
    {η₀ M θ ε : ℝ} {C : ℝ≥0} {s : S15.Shell} {ω ω' : OrdinaryProposalSample Ω} (hx : ∀ j, 0 < x.unit j)
    (hspl : S17.Splicing (x.passage ξ.val 0)) (hpu : (x.passage ξ.val 0).PositiveUnits)
    (hcirc : S17.SmallCircuitsAt (x.passage ξ.val 0) ω.1.1)
    (hsafe : (visitWitness x ξ D η₀).Safe) (he0 : 0 < (visitChoice x ξ D η₀).1)
    (hη2 : 2 * (visitChoice x ξ D η₀).1 < upperReal x ξ D) (hev : ω ∈ visitEvent x ξ D η₀)
    (htiny : Tiny x ξ D (visitWitness x ξ D η₀) θ s ω.1.1) (ch : Change x ξ D C M s ω.1.1 ω'.1.1)
    (hM0 : 0 ≤ M) (hθ : 0 < θ) (hε : 0 ≤ ε)
    (q1 : Real.exp (2 * M) * θ * Real.exp (2 * ((visitChoice x ξ D η₀).2.2 : ℝ)) ≤ 1 / 2)
    (m1 : Real.exp (2 * (ξ.val * M)) * θ ≤ ε)
    (m2 : Real.exp (2 * M) * θ * Real.exp (2 * ((visitChoice x ξ D η₀).2.2 : ℝ)) ≤ ε) (m3 : C * θ ≤ ε) :
    Near x ξ D η₀ ε ω ω' := by
  have d1 a b := ((distances ch hM0 htiny hθ.le hsafe a b).1).trans (add_le_add_right (ENNReal.ofReal_le_ofReal m1) _)
  have d2 a b := ((distances ch hM0 htiny hθ.le hsafe a b).2).trans (add_le_add_right (ENNReal.ofReal_le_ofReal m1) _)
  have hF := (certificates hx hspl hpu hsafe ch htiny hcirc).trans (add_le_add_right (ENNReal.ofReal_le_ofReal m3) _)
  have hlenfin : (visitWitness x ξ D η₀).length (visitMetric x ξ D ω) < ∞ := hev.1.2.1.trans ENNReal.ofReal_lt_top
  have hh := (heights ch hM0 htiny hθ.le (Nat.cast_nonneg _) hev.2 q1).trans (add_le_add_right m2 _)
  refine ⟨⟨hlenfin, abs_of_errors hε hlenfin (d1 _ _) (d2 _ _)⟩, fun p hp => ?_, hF,
    relaxed_of hε hsafe he0.le (by linarith) hev (d1 _ _) (d2 _ _) (fun p => exits d2 p) hF hh⟩
  have hpK : p ∈ (visitWitness x ξ D η₀).K := by
    rcases hp with rfl | rfl
    exacts [hsafe.2.2.2.2.2.2.1, hsafe.2.2.2.2.2.2.2.1]
  have h2 := exit_finite hsafe ch.len hpK
  exact ⟨h2, abs_of_errors hε h2 (exits d1 p) (exits d2 p)⟩

/-- Almost every output of one entry has a minimizing path in the compact set, if it is in the relaxed event. -/
theorem output_path (ha : CriticalFK.I01.U9_5a_actual) {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) {η₀ : ℝ}
    (hsafe : (visitWitness x.val ξ D η₀).Safe) (he0 : 0 < (visitChoice x.val ξ D η₀).1)
    (hη2 : 2 * (visitChoice x.val ξ D η₀).1 < upperReal x.val ξ D) :
    ∀ᵐ ω ∂ordinaryProposalLaw x.val, ∀ e,
      P570.Small (visitWitness x.val ξ D η₀) (upperReal x.val ξ D) (visitChoice x.val ξ D η₀).1 e →
      ω ∈ relaxedEvent x.val ξ D η₀ e → ∃ (L : ℝ) (γ : C(ℝ, prototypeChart.1)),
        S18.ArcGeodesic (visitMetric x.val ξ D ω) (visitWitness x.val ξ D η₀).W (visitWitness x.val ξ D η₀).p₀
          (visitWitness x.val ξ D η₀).p₁ L γ ∧ range γ ⊆ (visitWitness x.val ξ D η₀).K := by
  have hA : 0 < (visitWitness x.val ξ D η₀).A := hsafe.2.2.2.2.2.2.2.2.2.1
  have geod (a b : ℝ) (h2 : 0 < a) (h3 : a < b) (h4 : b ≤ 2 * a) :=
    P570.sample_ae x.property.1 (ha ξ D hD Ω x (P570.shifted (visitWitness x.val ξ D η₀) a b)
      (P570.shifted_safe hsafe h2 h3 h4) (upperReal x.val ξ D)
      (2 * (visitChoice x.val ξ D η₀).1) (by linarith) hη2).1.2
  filter_upwards [geod (9 * (visitWitness x.val ξ D η₀).A / 10) (18 * (visitWitness x.val ξ D η₀).A / 10)
      (by linarith) (by linarith) (by linarith),
    geod (12 * (visitWitness x.val ξ D η₀).A / 10) (24 * (visitWitness x.val ξ D η₀).A / 10)
      (by linarith) (by linarith) (by linarith)] with ω g1 g2 e he hω
  rcases P570.relaxed_windows hsafe he0 hη2 he hω with h2 | h2
  exacts [⟨_, _, (g1 h2).1, (g1 h2).2⟩, ⟨_, _, (g2 h2).1, (g2 h2).2⟩]

/-- The multiple of the level which bounds all changes. -/
def scale {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ M : ℝ) : ℝ :=
  Real.exp (2 * (ξ.val * M)) + Real.exp (2 * M) * Real.exp (2 * ((visitChoice x ξ D η₀).2.2 : ℝ)) + factor x ξ D

/-- The two smallness conditions on the level. -/
def Low {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ M θ : ℝ) : Prop :=
  Real.exp (2 * M) * Real.exp (2 * ((visitChoice x ξ D η₀).2.2 : ℝ)) * θ ≤ 1 / 2 ∧
    P570.Small (visitWitness x ξ D η₀) (upperReal x ξ D) (visitChoice x ξ D η₀).1 (scale x ξ D η₀ M * θ)

theorem scale_pos {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ M : ℝ) :
    0 < scale x ξ D η₀ M := by unfold scale; positivity

theorem low_eventually {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ : ℝ}
    (hsafe : (visitWitness x ξ D η₀).Safe) (he0 : 0 < (visitChoice x ξ D η₀).1) (M : ℝ) :
    ∀ᶠ k in atTop, Low x ξ D η₀ M (level k) := by
  have l1 := level_lim.const_mul (Real.exp (2 * M) * Real.exp (2 * ((visitChoice x ξ D η₀).2.2 : ℝ)))
  have l2 := level_lim.const_mul (scale x ξ D η₀ M)
  rw [mul_zero] at l1 l2
  filter_upwards [l1.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)),
    P570.small_eventually hsafe he0 (fun k => (mul_pos (scale_pos x ξ D η₀ M) (level_pos k)).le) l2]
    with k h2 h3 using ⟨h2.le, h3⟩

/-- `output_spec` with the common multiple. -/
theorem output_scaled {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric}
    {η₀ M θ ε : ℝ} {s : S15.Shell} {ω ω' : OrdinaryProposalSample Ω} (hx : ∀ j, 0 < x.unit j)
    (hspl : S17.Splicing (x.passage ξ.val 0)) (hpu : (x.passage ξ.val 0).PositiveUnits)
    (hcirc : S17.SmallCircuitsAt (x.passage ξ.val 0) ω.1.1)
    (hsafe : (visitWitness x ξ D η₀).Safe) (he0 : 0 < (visitChoice x ξ D η₀).1)
    (hη2 : 2 * (visitChoice x ξ D η₀).1 < upperReal x ξ D) (hev : ω ∈ visitEvent x ξ D η₀)
    (htiny : Tiny x ξ D (visitWitness x ξ D η₀) θ s ω.1.1) (ch : Change x ξ D (factor x ξ D) M s ω.1.1 ω'.1.1)
    (hM0 : 0 ≤ M) (hθ : 0 < θ) (hε : 0 ≤ ε) (e1 : ε = scale x ξ D η₀ M * θ) (hq : Low x ξ D η₀ M θ) :
    Near x ξ D η₀ ε ω ω' :=
  have hf : (0:ℝ) ≤ factor x ξ D := NNReal.coe_nonneg _
  have p1 := Real.exp_pos (2 * (ξ.val * M))
  have p2 := mul_pos (Real.exp_pos (2 * M)) (Real.exp_pos (2 * ((visitChoice x ξ D η₀).2.2 : ℝ)))
  output_spec (ε := ε) hx hspl hpu hcirc hsafe he0 hη2 hev htiny ch hM0 hθ hε
    (by rw [mul_right_comm]; exact hq.1)
    (by rw [e1]; exact mul_le_mul_of_nonneg_right (by unfold scale; linarith) hθ.le)
    (by rw [e1, mul_right_comm]; exact mul_le_mul_of_nonneg_right (by unfold scale; linarith) hθ.le)
    (by rw [e1]; exact mul_le_mul_of_nonneg_right (by unfold scale; linarith) hθ.le)

theorem disk_facts {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric}
    {v : S18.Witness prototypeChart.1} {θ : ℝ} {s : S15.Shell} {ω : Ω} (h : Tiny x ξ D v θ s ω) :
    (∀ z : prototypeChart.1, z.1 ∈ S15.enlargedDisk shellGeometry s → z ∈ v.U) ∧
      v.p₀.1 ∉ S15.enlargedDisk shellGeometry s ∧ v.p₁.1 ∉ S15.enlargedDisk shellGeometry s := by
  have hdisk {z : ℂ} (hz : z ∈ S15.enlargedDisk shellGeometry s) : dist z s.center ≤ 40 * s.radius := by
    have h2 : dist z s.center < shellGeometry.enlargement * s.radius := hz
    have h4 : (shellGeometry.enlargement : ℝ) = 4 := by norm_num [shellGeometry]
    rw [h4] at h2; linarith [h.radius]
  exact ⟨fun z hz => h.disk z (hdisk hz), fun hz => absurd (hdisk hz) (not_le.2 h.far₀),
    fun hz => absurd (hdisk hz) (not_le.2 h.far₁)⟩

/-- Three facts which hold for almost every output of one entry. -/
theorem output_facts (ha : CriticalFK.I01.U9_5a_actual) {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) {η₀ C' : ℝ}
    (hval : (modification x.val ξ D).1.Valid x.val ξ D C')
    (hsafe : (visitWitness x.val ξ D η₀).Safe) (he0 : 0 < (visitChoice x.val ξ D η₀).1)
    (hη2 : 2 * (visitChoice x.val ξ D η₀).1 < upperReal x.val ξ D)
    (hRn : ∀ e, NullMeasurableSet (relaxedEvent x.val ξ D η₀ e) (ordinaryProposalLaw x.val))
    (r : VisitErrors Ω) (N e : ℕ) :
    ∀ᵐ ω ∂(ordinaryProposalLaw x.val).restrict
      ((visitsWith x.val ξ D η₀ r).event ∩ (visitsWith x.val ξ D η₀ r).hit N e),
      ∀ᵐ ω' ∂visitTransport x.val ξ D e ω,
        P570.Small (visitWitness x.val ξ D η₀) (upperReal x.val ξ D) (visitChoice x.val ξ D η₀).1 (r.1 N) →
        ω' ∈ relaxedEvent x.val ξ D η₀ (r.1 N) → ω' ∈ (visitsWith x.val ξ D η₀ r).relaxed N ∧
        ∃ (L : ℝ) (γ : C(ℝ, prototypeChart.1)),
          S18.ArcGeodesic (visitMetric x.val ξ D ω') (visitWitness x.val ξ D η₀).W (visitWitness x.val ξ D η₀).p₀
            (visitWitness x.val ξ D η₀).p₁ L γ ∧ range γ ⊆ (visitWitness x.val ξ D η₀).K := by
  have hsub : (visitsWith x.val ξ D η₀ r).event ∩ (visitsWith x.val ξ D η₀ r).hit N e ⊆
      (modification x.val ξ D).1.success x.val (entryOf e).1 := fun ω hω => (measurableCore_subset _ _ hω.2.1).1.1.1
  refine ae_restrict_of_ae_restrict_of_subset hsub (output_ae hval _ (Fin.ofNat _ (entryOf e).2) ?_)
  filter_upwards [(core_ae (hRn (r.1 N))).mem_iff, output_path ha hD x hsafe he0 hη2] with ω h1 h2 h3 h4
  exact ⟨h1.2 h4, h2 _ h3 h4⟩

theorem U9_5c_joint_actual_of_covers (h6 : CriticalFK.I01.L9_6_actual)
    (hv : CriticalFK.I01.Visits_actual) (ha : CriticalFK.I01.U9_5a_actual)
    (hs : P570.CoverInput) : CriticalFK.I01.U9_5c_joint_actual := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg η₀ hη₀
  have hx := x.property.1
  obtain ⟨hprob, hsafe, he0, he', hEn, hRn, -, -, -⟩ := hv ξ D hD Ω x hu h0 h1 hg η₀ hη₀
  have hval := (h6 ξ D hD Ω x hu h0 h1 hg).1
  obtain ⟨M, hM0, hM⟩ := recipes_bounded hval.2.2.1
  have hη2 : 2 * (visitChoice x.val ξ D η₀).1 < upperReal x.val ξ D := by
    have := he'.trans_le (min_le_right _ _); linarith
  obtain ⟨r, ⟨r1, r2, r3, r4⟩, hr⟩ := shared h6 hv ha ξ D hD Ω x hu h0 h1 hg η₀ hη₀ M hM (Low x.val ξ D η₀ M)
    (low_eventually hsafe he0 M) _ (scale_pos x.val ξ D η₀ M)
  have hlim := relaxed_limit hx (witness_spec he0) hEn hRn (fun N => (r1 N).1) r2 r3
  refine visitErrors_spec ⟨r, r1, r2, r3, r4, fun N e he => ?_, hlim⟩
  obtain ⟨hspl, hpu, hreg⟩ := P570.regular_ae hs hD x h1
  filter_upwards [hr N e he, ae_restrict_of_ae (P570.sample_ae hx hreg),
    output_facts ha hD x hval hsafe he0 hη2 hRn r N e] with ω g1 g2 g3
  obtain ⟨θ, hθ, e1, hq, hev, htiny, hch⟩ := g1
  refine ⟨disk_facts htiny, ?_⟩
  filter_upwards [hch, g3] with ω' h3 h4
  obtain ⟨s1, s2, s3, s4⟩ := output_scaled hx.2.2.1 hspl hpu g2.circuits hsafe he0 hη2 hev htiny h3.1 hM0 hθ (r1 N).1 e1 hq
  obtain ⟨t1, t2⟩ := h4 (e1 ▸ hq.2) s4
  exact ⟨s1, s2, s3, t1, t2, h3.2⟩

theorem U9_5c_joint_actual_of (h6 : CriticalFK.I01.L9_6_actual)
    (hv : CriticalFK.I01.Visits_actual) (ha : CriticalFK.I01.U9_5a_actual)
    (hs : CriticalFK.I01.OrdinaryShortcutInput) : CriticalFK.I01.U9_5c_joint_actual :=
  U9_5c_joint_actual_of_covers h6 hv ha (P570.coverInput_of hs)

#print axioms U9_5c_cutting_actual_of
#print axioms U9_5c_joint_actual_of
end CriticalFK.P569
