import CriticalFK.P472Fam
import CriticalFK.P114Scale

/-! P472, part 23: the length seen from the state after a loop and the length seen from inside the loop agree on every box which misses the
earlier curve. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S07 S04
open P114 (Same kf stq pp arc tgt tch Aff)
open P112 (Marks)
open P106 (Gen)

variable {h : HField} {d : MarkedD} {g : Geometry}

/-! ### Integrals -/

/-- The product of two exponentials in the coordinates of the disk. -/
def two (f₁ f₂ : HTest) (w : ℂ) : ℝ := (Real.exp (fh f₁ w) - 1) * (Real.exp (fh f₂ w) - 1)

theorem int_on {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) {u : ℂ → ℝ} (hu : ContinuousOn u (Metric.closedBall 0 1)) :
    Integrable u μ := by
  have h1 : IntegrableOn u (Metric.closedBall 0 1) μ := hu.integrableOn_compact (isCompact_closedBall _ _)
  have h2 : μ.restrict (Metric.closedBall 0 1) = μ := Measure.restrict_eq_self_of_ae_mem (hμ.mono fun w hw => mem_closedBall_zero_iff.2 hw)
  rwa [IntegrableOn, h2] at h1

theorem comb {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) {φ : ℂ → ℂ} (hφ : ContinuousOn φ (Metric.closedBall 0 1))
    (hm : MapsTo φ (Metric.closedBall 0 1) (Metric.closedBall 0 1)) (f₁ f₂ : HTest) :
    (∫⁻ w, wt (fun w => fh (f₁ + f₂) (φ w)) w ∂μ).toReal - (∫⁻ w, wt (fun w => fh f₁ (φ w)) w ∂μ).toReal -
      (∫⁻ w, wt (fun w => fh f₂ (φ w)) w ∂μ).toReal + (μ univ).toReal = ∫ w, two f₁ f₂ (φ w) ∂μ := by
  have hc : ∀ f : HTest, ContinuousOn (fun w => Real.exp (fh f (φ w))) (Metric.closedBall 0 1) := fun f =>
    Real.continuous_exp.comp_continuousOn ((fh_cont f).comp hφ hm)
  have hi : ∀ f : HTest, Integrable (fun w => Real.exp (fh f (φ w))) μ := fun f => int_on hμ (hc f)
  have e : ∀ f : HTest, (∫⁻ w, wt (fun w => fh f (φ w)) w ∂μ).toReal = ∫ w, Real.exp (fh f (φ w)) ∂μ := fun f => by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => (Real.exp_pos _).le) (hi f).aestronglyMeasurable]; rfl
  rw [e, e, e]
  have e2 : (μ univ).toReal = ∫ _, (1 : ℝ) ∂μ := by simp [Measure.real]
  have e3 : ∫ w, two f₁ f₂ (φ w) ∂μ = ∫ w, (Real.exp (fh (f₁ + f₂) (φ w)) - Real.exp (fh f₁ (φ w)) - Real.exp (fh f₂ (φ w)) + 1) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have : fh (f₁ + f₂) (φ w) = fh f₁ (φ w) + fh f₂ (φ w) := rfl
    dsimp only [two]
    rw [this, Real.exp_add]; ring
  have k1 := integral_sub (hi (f₁ + f₂)) (hi f₁)
  have k2 := integral_sub ((hi (f₁ + f₂)).sub (hi f₁)) (hi f₂)
  have k3 := integral_add (((hi (f₁ + f₂)).sub (hi f₁)).sub (hi f₂)) (integrable_const (1 : ℝ))
  simp only [Pi.sub_apply] at k1 k2 k3
  rw [e2, e3]; linarith

/-! ### Sides -/

/-- The part of the circle on one side. -/
def sarc (t : ℂ) (b : ℝ) : Bool → Set ℂ
  | false => pp t '' Ici b
  | true => arc t b

theorem sarc_meas {t : ℂ} (ht : ‖t‖ = 1) (b : ℝ) (i : Bool) : MeasurableSet (sarc t b i) := by
  have h1 : MeasurableSet (pp t '' Ici b) := (P114.embed_pp ht).measurableSet_image.2 measurableSet_Ici
  cases i
  · exact h1
  · show MeasurableSet (arc t b)
    rw [P114.arc_eq ht]
    exact ((P114.embed_pp ht).measurableSet_image.2 measurableSet_Iio).insert t

theorem state_side (hd : Marks d) (hg : Gen g) {s : ℝ≥0} (H : Good4 (kf 2 (stateAt 2 d g s))) {a b : ℝ} (hA : Aff d g s a b) (i : Bool) :
    sideValue (splitAt 2 d g s) i = ((stateAt 2 d g s).boundary (sarc (tgt d g s) b i)).toReal := by
  have h1 := P114.split_true (γ := 2) hd hg hA (fine_boundary4 H).2.2
  cases i
  · exact h1.1
  · exact h1.2

/-- The side after adding a function. -/
theorem side_add (f : HTest) (hd : Marks d) (hg : Gen g) {s : ℝ≥0} (H : Good4 (kf 2 (stateAt 2 d g s)))
    (H' : Good4 (kf 2 (stateAt 2 (Tj f d) g s))) {a b : ℝ} (hA : Aff d g s a b) (i : Bool) :
    sideValue (splitAt 2 (Tj f d) g s) i =
      (∫⁻ w in sarc (tgt d g s) b i, wt (fun w => fh f (tch d g s w)) w ∂(stateAt 2 d g s).boundary).toReal := by
  have hd' : Marks (Tj f d) := hd
  have hA' : Aff (Tj f d) g s a b := ⟨hA.pos, hA.inv, hA.map⟩
  rw [state_side hd' hg H' hA' i]
  exact congrArg _ (state_dens f hd hg H H' (sarc_meas (P114.tgt_spec hd hg.tame hg.full0 s).1 b i))

/-- The points of the circle go to the circle or the curve. -/
theorem tch_edge (hd : Marks d) (hg : Gen g) (s : ℝ≥0) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖tch d g s w‖ = 1 ∨ ∃ r ≤ s, parentTrace d g r = tch d g s w := by
  have h1 := (P114.tch_cht hd hg.tame hg.full0 s).onRim (P114.trk hg.tame s) (P112.target_spec hd hg.tame s).1 hw
  rcases h1 with h1 | h1
  · exact Or.inl (mem_sphere_zero_iff_norm.1 h1)
  · obtain ⟨r, hr, e⟩ := h1
    exact Or.inr ⟨r, hr.2, e⟩

/-- **The combination of four jumps.** `f₁`, `f₂` have a product which vanishes on the curve before the loop. -/
theorem box_int {n : ℕ} {x : PinchDisk S05.D} {a₀ : ℝ≥0} (E : Env h d g) (hx : rawCut 2 d g n = some x) (hp : x.positive = true)
    (ha : ∀ r : ℝ≥0, g.clock r < g.clock x.time → r ≤ a₀) {f₁ f₂ : HTest}
    (h1 : Env h (Tj f₁ d) g) (h2 : Env h (Tj f₂ d) g) (h3 : Env h (Tj (f₁ + f₂) d) g)
    (h0 : ∀ r ≤ a₀, two f₁ f₂ (parentTrace d g r) = 0) {a b : ℝ} (hA : Aff d g x.time a b) :
    ∫ w in sarc (tgt d g x.time) b x.side, two f₁ f₂ (tch d g x.time w) ∂(stateAt 2 d g x.time).boundary =
      ∫ w, two f₁ f₂ (x.chart w) ∂(x.disk.1.2.2 : Measure ℂ) := by
  have hd := E.smp.marks
  have hg := E.smp.crit.gen
  have hf := E.smp.crit.fair
  have hcut := (P100.raw_iff.1 hx).1
  have h0x := E.smp.raw_pos hx
  obtain ⟨N, X, x1, x2, x3⟩ := E.smp.crit.before hd h0x
  -- states
  have hball : ∀ s, MapsTo (tch d g s) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun s w hw => by
    have h1 : tch d g s w ∈ closure (targetComponent d g s) := by
      rw [← (P114.tch_cht hd hg.tame hg.full0 s).img]; exact mem_image_of_mem _ hw
    exact closure_minimal ((P114.comp_sub_ball hd hg.tame s).trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall h1
  have circ : ∀ s, Good4 (kf 2 (stateAt 2 d g s)) → ∀ᵐ w ∂(stateAt 2 d g s).boundary, ‖w‖ = 1 := fun s H => by
    rw [(fine_boundary4 H).1, ae_iff]; exact LM_circle _
  have S4 : ∀ {m : ℕ} {y : PinchDisk S05.D}, rawCut 2 d g m = some y → ∀ {a b : ℝ}, Aff d g y.time a b → ∀ i,
      sideValue (splitAt 2 (Tj (f₁ + f₂) d) g y.time) i - sideValue (splitAt 2 (Tj f₁ d) g y.time) i - sideValue (splitAt 2 (Tj f₂ d) g y.time) i +
        sideValue (splitAt 2 d g y.time) i =
      ∫ w in sarc (tgt d g y.time) b i, two f₁ f₂ (tch d g y.time w) ∂(stateAt 2 d g y.time).boundary := fun {m y} hy {a b} hA i => by
    have H := E.good_cut hy
    have H' : ∀ f : HTest, Env h (Tj f d) g → Good4 (kf 2 (stateAt 2 (Tj f d) g y.time)) := fun f hf => by
      obtain ⟨y', e1, e2, -⟩ := raw_shift f hy
      rw [← e2]; exact hf.good_cut e1
    rw [side_add _ hd hg H (H' _ h3) hA i, side_add _ hd hg H (H' _ h1) hA i, side_add _ hd hg H (H' _ h2) hA i, state_side hd hg H hA i]
    have := comb (μ := (stateAt 2 d g y.time).boundary.restrict (sarc (tgt d g y.time) b i)) (ae_restrict_of_ae ((circ _ H).mono fun w hw => hw.le))
      (P114.tch_cht hd hg.tame hg.full0 y.time).cont (hball _) f₁ f₂
    rw [Measure.restrict_apply_univ] at this
    exact this
  -- the jumps
  have J : ∀ f : HTest, Env h (Tj f d) g → ∃ x', rawCut 2 (Tj f d) g n = some x' ∧ x'.disk.1 = pulledDisk 2 (Td f d.1.1) x.chart ∧
      Tendsto (fun k => sideValue (splitAt 2 (Tj f d) g (X k).time) x.side) atTop (𝓝 (sideValue (splitAt 2 (Tj f d) g x.time) x.side - x'.perimeter)) :=
    fun f hE => by
      obtain ⟨x', e1, e2, e3, e4, -, e6, -⟩ := raw_shift f hx
      choose Y y1 y2 _ _ _ _ _ using fun k => raw_shift f (x1 k)
      refine ⟨x', e1, e6, ?_⟩
      have := hE.smp.jump_at hE.raw e1 (e4.trans hp) (N := N) (X := Y) y1 (fun k => by rw [y2, e2]; exact x2 k) (by simp only [y2, e2]; exact x3)
      rw [e2, e3] at this
      simpa only [y2] using this
  obtain ⟨y1, p1, q1, t1⟩ := J f₁ h1
  obtain ⟨y2, p2, q2, t2⟩ := J f₂ h2
  obtain ⟨y3, p3, q3, t3⟩ := J (f₁ + f₂) h3
  have t0 := E.smp.jump_at E.raw hx hp x1 x2 x3
  -- before the loop the combination is zero
  have z0 : ∀ k, sideValue (splitAt 2 (Tj (f₁ + f₂) d) g (X k).time) x.side - sideValue (splitAt 2 (Tj f₁ d) g (X k).time) x.side -
      sideValue (splitAt 2 (Tj f₂ d) g (X k).time) x.side + sideValue (splitAt 2 d g (X k).time) x.side = 0 := fun k => by
    obtain ⟨a', b', hA'⟩ := P114.exists_aff hd hg (X k).time
    rw [S4 (x1 k) hA' x.side]
    refine integral_eq_zero_of_ae (ae_restrict_of_ae ((circ _ (E.good_cut (x1 k))).mono fun w hw => ?_))
    show two f₁ f₂ _ = 0
    rcases tch_edge hd hg (X k).time hw with h5 | ⟨r, hr, e⟩
    · unfold two; rw [fh_circle _ h5]; simp
    · rw [← e]; exact h0 r (hr.trans (ha _ (x2 k)))
  have key := tendsto_nhds_unique ((((t3.sub t1).sub t2).add t0).congr z0) tendsto_const_nhds
  have hS := S4 hx hA x.side
  -- the disk
  have C := E.child n x hx
  have hch : P112.Cht (bornRegion d g (rationalPoint n)) x.chart := by
    rw [(P100.raw_iff.1 hx).2.2]; exact hcut.chart hd hf
  have e0 : x.disk.1 = pulledDisk 2 d.1.1 x.chart := by obtain ⟨_, -, -, -, -, -, -, e⟩ := raw_shift f₁ hx; exact e
  have per : ∀ f : HTest, Env h (Tj f d) g → ∀ x', rawCut 2 (Tj f d) g n = some x' → x'.disk.1 = pulledDisk 2 (Td f d.1.1) x.chart →
      x'.perimeter = (∫⁻ w, wt (fun w => fh f (x.chart w)) w ∂(x.disk.1.2.2 : Measure ℂ)).toReal := fun f hE x' e1 e6 => by
    rw [raw_per e1, child_dens f hch hcut.sub e6 e0 C (hE.child n x' e1) MeasurableSet.univ, Measure.restrict_univ]
  have hcc : ∀ᵐ w ∂(x.disk.1.2.2 : Measure ℂ), ‖w‖ ≤ 1 := by
    have : ∀ᵐ w ∂(x.disk.1.2.2 : Measure ℂ), ‖w‖ = 1 := by rw [ae_iff]; exact C.circle.1
    exact this.mono fun w hw => hw.le
  have hm : MapsTo x.chart (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun w hw => by
    have h1 : x.chart w ∈ closure (bornRegion d g (rationalPoint n)) := by rw [← hch.img]; exact mem_image_of_mem _ hw
    exact closure_minimal (hcut.sub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall h1
  have hC := comb hcc hch.cont hm f₁ f₂
  rw [← per _ h3 y3 p3 q3, ← per _ h1 y1 p1 q1, ← per _ h2 y2 p2 q2, ← raw_per hx] at hC
  linarith

end CriticalFK.P472
