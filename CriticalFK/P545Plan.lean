import CriticalFK.P545Local

/-! P545: `I01.L8_8_ordinary_actual` from two independent pieces and named statements. The other goal,
`I01.OrdinaryProfileProducts_actual`, is proved in `P545Products.lean`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P545
open I01

/-- Locality inside a whole wall (Lemma 8.8, first paragraph of the proof, p.154; the isolated disk calculation of p.144).
Two copies F, F' of the fields of ONE surface agree on U, and a wall W of F with its whole disk D lies in U, K inside D.
Couple full inputs over them: walls in U are common (S10.P6_1_local), D is the disk of a caller with positive probability
if the central loop is chosen outside D (P5.16, U8.7c), its boundary and area measure are read from the field on U, its
source and the whole tree inside D can be shared. Then ONE chart in D covers K for both inputs, with the same signature.
From signatures to kernels: `P701.kernels_of_signature`, `P701.EntriesFromPlaces` (t = 1), exactly as in
`P701Weyl.L7_26_repaired_of`; use I01.L7_20_readout_actual, L7_20_kernels_actual, L7_21_kernels_actual, P7_23_actual. Only
absolute continuity of the inputs is asked. Null measurability of the event is proved (`P545Walls.walled_null`). -/
def Gap1 : Prop := SharedWall

/-- Quasi-invariance of the critical sphere field with its three marks at 0, 1, ∞ and a Gaussian height under h ↦ h + f,
f smooth with compact support (Proposition 8.9, first sentence, but f may be nonzero at the marks 0 and 1, which
S16.FullShiftStability excludes). Write f as a sum of a part supported away from 0 and 1, which is `S16.FullShiftStability`
(proved: `P353.FullShiftStability_of`) after passing to the cylinder class, and of parts supported near one mark. For
such a part put that mark at an end of the cylinder (the three marks are exchangeable samples of the area): there
f ∘ exp is a constant plus an exponentially small smooth function; the constant is a change of the height, and the rest
has finite energy, so Cameron–Martin for the lateral part and for the BES(3) tail (P35, P355) applies. No graph and no
auxiliary field occurs. Test: f = 0 trivial; f constant is not in the class, it is a change of height. -/
def Gap2 : Prop := SmoothClass

section
variable {Ω : Type} [MeasurableSpace Ω]

theorem kernel_of_finite {W : ℕ → Type} (E : S16.FieldKernelExperiment Ω W) [h : IsFiniteMeasure E.law] (b : ℕ) :
    E.kernel b = condDistrib (E.output b) E.fields E.law := by
  unfold S16.FieldKernelExperiment.kernel
  exact dite_eq_left h

theorem kernel_carrier {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} (c : Carrier x ξ i) (hx : IsOrdinaryExtraction x)
    (h : P8_7_actual) (hi : FieldInputMeasurable) [IsFiniteMeasure c.law]
    (hp : IsProbabilityMeasure (supportedOrdinaryExperiment x ξ i).law) (b : ℕ) :
    ∀ᵐ F ∂(supportedOrdinaryExperiment x ξ i).fieldLaw,
      (supportedOrdinaryExperiment x ξ i).kernel b F = c.ker (protectedBall b) F := by
  have : IsProbabilityMeasure (ordinaryFieldLaw x) := hp
  have hk := c.free h hi (P704.protectedBall_compact b) costOf_measurable
  simp only [← readK_passOf] at hk
  have h1 := c.kernel_eq hx hi (readK_measurable (protectedBall b)) hk
  have : IsFiniteMeasure (supportedOrdinaryExperiment x ξ i).law := inferInstance
  rw [kernel_of_finite]
  exact h1

end

theorem L8_8_ordinary_actual_plan (h1 : CriticalFK.P545.Gap1) (h2 : CriticalFK.P545.Gap2)
    (hS : CriticalFK.S02.CLE4SphereLaw) (hU : CriticalFK.S10.U6_1b) (hh : CriticalFK.S10.U6_1h)
    (hc : CriticalFK.I01.OrdinarySurfaceCompanion) (h : CriticalFK.I01.P8_7_actual)
    (h26 : CriticalFK.I01.L7_26_actual) (he : CriticalFK.I01.WholeWallExhaustion)
    (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) :
    CriticalFK.I01.L8_8_ordinary_actual := by
  intro Ω _ x ξ i
  have hx := x.property.1
  have hi := fieldInputs hS hU
  obtain ⟨c⟩ := carrier_exists hc (P513.FieldCompanionExtension_of hS hU) hx ξ i
  have := c.prob hi
  have hac : (supportedOrdinaryExperiment x.val ξ i).fieldLaw ≪ c.nu := c.fields_ac hx hi
  have hs : S16.SmoothKernelComparison (supportedOrdinaryExperiment x.val ξ i) := by
    intro hp b _ f hf _ hn P hP hPf
    have hk := kernel_carrier c hx h hi hp b
    filter_upwards [hP.ae_le hk, ae_of_ae_map (P544.measurable_changedFields f).aemeasurable (hPf.ae_le hk),
      c.ker_smooth h1 h2 h26 h he hS hU hh (P705.BothColours_of hS h9 h6 he) (P704.protectedBall_compact b) hf hn (hP.trans hac) (hPf.trans hac)]
      with F a1 a2 a3
    rw [a1, a2, a3]
  refine ⟨fun hp => ⟨ordinaryFields_measurable hx, fun b =>
    (readK_measurable _).comp ((ordinaryProfiles_measurable hx ξ i).comp measurable_fst), fun b hb => ⟨fun U => ?_,
      fun ε hε => ?_⟩⟩, hs, P544.constantBuffer_of_smooth _ hs⟩
  · obtain ⟨Q, hQ, hl⟩ := c.local_on h1 h hS hU hh (P704.protectedBall_compact b) U
    refine ⟨Q.comap Prod.fst measurable_fst, inferInstance, ?_⟩
    filter_upwards [kernel_carrier c hx h hi hp b, hac.ae_le hl] with F a1 a2 wall side hw
    rw [a1, a2 ⟨wall, side, hw⟩]
    rfl
  · have hm := ordinaryFields_measurable hx
    have hfp : IsProbabilityMeasure (supportedOrdinaryExperiment x.val ξ i).fieldLaw :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
    have hK := P704.protectedBall_compact b
    let A : ℕ → Set Fields := fun n => {F | ¬ Walled (protectedBall b) (ballWindow n) F.2}
    have hJ : (supportedOrdinaryExperiment x.val ξ i).fieldLaw.map Prod.snd ≪ S10.auxiliaryLaw :=
      (hac.map measurable_snd).trans (c.nu_snd hS hU)
    have hA : ∀ n, NullMeasurableSet (A n) (supportedOrdinaryExperiment x.val ξ i).fieldLaw := fun n =>
      ((walled_null hh hK (ballWindow n)).compl.mono_ac hJ).preimage
        ⟨measurable_snd, Measure.AbsolutelyContinuous.rfl⟩
    have hanti : Antitone A := fun m n hmn F hF hW => hF (walled_mono
      (U := ballWindow m) (V := ballWindow n) (show Metric.ball (0 : ℂ) m ⊆ Metric.ball (0 : ℂ) n from
        Metric.ball_subset_ball (by exact_mod_cast hmn)) hW)
    have h0 : (supportedOrdinaryExperiment x.val ξ i).fieldLaw (⋂ n, A n) = 0 := by
      refine measure_mono_null (t := {F | ¬ ∃ n, Walled (protectedBall b) (ballWindow n) F.2}) ?_
        (ae_iff.1 (ae_of_ae_map measurable_snd.aemeasurable (hJ.ae_le (walled_some he hK))))
      exact fun F hF ⟨n, hn⟩ => mem_iInter.1 hF n hn
    have ht := tendsto_measure_iInter_atTop hA hanti ⟨0, measure_ne_top _ _⟩
    rw [h0] at ht
    obtain ⟨n, hn, hn1⟩ := ((ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and (eventually_ge_atTop 1)).exists
    refine ⟨n, by exact_mod_cast hn1, ?_⟩
    have h3 : 1 - ENNReal.ofReal ε ≤ (supportedOrdinaryExperiment x.val ξ i).fieldLaw (A n)ᶜ := by
      rw [prob_compl_eq_one_sub₀ (hA n)]
      exact tsub_le_tsub_left hn.le 1
    rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
    refine h3.trans (measure_mono fun F hF => ?_)
    have hW : Walled (protectedBall b) (ballWindow n) F.2 := not_not.1 hF
    have hU : win (Metric.ball (0 : ℂ) n) = ballWindow n := TopologicalSpace.Opens.ext Metric.isOpen_ball.interior_eq
    obtain ⟨wall, side, hw⟩ := hW
    refine ⟨wall, side, ?_⟩
    rw [hU]
    exact hw

end CriticalFK.P545

#print axioms CriticalFK.P545.L8_8_ordinary_actual_plan
