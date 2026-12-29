import CriticalFK.P1723Node
import CriticalFK.P204WallLaw

/-! P1723: `Good` for a random chart which is independent of the field in the chart (`random`), and a measurable family of charts from the values
of a random chart on a dense sequence (`family`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1723
open S44 (levelLaw)

/-- **A random chart.** The proof is that of `P475.random_good`. -/
theorem random_meas {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ → ℂ} (h : S43.U6_1a) (hf : ∀ ω, MoT.Conf (f ω) dWin dWin)
    (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) {b : ℝ}
    {𝒳 : Type} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsFiniteMeasure P] {κ : Measure Ω} [IsFiniteMeasure κ] {X : 𝒳 → Ω} {J0 fld : 𝒳 → Fld dWin}
    (mJ : Measurable J0) (hl : MeasurePreserving (fun x => (X x, fld x)) P (κ.prod (levelLaw b)))
    (hp : ∀ᵐ x ∂P, fld x = pl (f (X x)) (J0 x)) : ∀ᵐ x ∂P, Good (f (X x)) b (J0 x) := by
  have := P475.level_prob b
  have s0 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have mX : Measurable X := measurable_fst.comp hl.measurable
  have mXJ : Measurable fun x => (X x, J0 x) := mX.prodMk mJ
  set lam : Measure (Ω × Fld dWin) := P.map fun x => (X x, J0 x) with hlam
  have hfst : lam.fst = κ := by
    have h2 := congrArg (Measure.map Prod.fst) hl.map_eq
    rw [Measure.map_map measurable_fst hl.measurable] at h2
    rw [Measure.fst, hlam, Measure.map_map measurable_fst mXJ]
    refine Eq.trans ?_ (h2.trans ?_)
    · rfl
    · rw [← Measure.fst, Measure.fst_prod]
  have mT := P475.meas_pull hf mf
  let ηK : Kernel Ω (Fld dWin) := lam.condKernel
  have hdis : κ ⊗ₘ ηK = lam := by rw [← hfst]; exact lam.disintegrate lam.condKernel
  have hη : ∀ᵐ ω ∂κ, (ηK ω).map (pl (f ω)) = levelLaw b := by
    let T : Ω × Fld dWin → Fld dWin := fun p => pl (f p.1) p.2
    let K2 : Kernel Ω (Fld dWin) := (Kernel.id ×ₖ ηK).map T
    have hK2 : ∀ ω, K2 ω = (ηK ω).map (pl (f ω)) := fun ω => by
      show ((Kernel.id ×ₖ ηK).map T) ω = _
      rw [Kernel.map_apply _ mT, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map mT measurable_prodMk_left]
      rfl
    have hK3 : IsMarkovKernel K2 := Kernel.IsMarkovKernel.map _ mT
    have mG : Measurable fun p : Ω × Fld dWin => (p.1, T p) := measurable_fst.prodMk mT
    have e1 : κ ⊗ₘ K2 = lam.map fun p => (p.1, T p) := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.map_apply mG hs, ← hdis, Measure.compProd_apply (mG hs)]
      refine lintegral_congr fun ω => ?_
      have mω : Measurable (pl (f ω) : Fld dWin → Fld dWin) := mT.comp (measurable_prodMk_left (x := ω))
      rw [hK2, Measure.map_apply mω (measurable_prodMk_left hs)]
      rfl
    have e2 : lam.map (fun p => (p.1, T p)) = κ.prod (levelLaw b) := by
      rw [hlam, Measure.map_map mG mXJ, ← hl.map_eq]
      exact Measure.map_congr (hp.mono fun x hx => by
        show (X x, T (X x, J0 x)) = (X x, fld x); rw [hx])
    have e3 : (κ.prod (levelLaw b)).fst = κ := Measure.fst_prod
    have e4 : κ.prod (levelLaw b) = κ ⊗ₘ Kernel.const Ω (levelLaw b) := (Measure.compProd_const).symm
    have u1 := eq_condKernel_of_measure_eq_compProd (ρ := κ.prod (levelLaw b)) K2 (by rw [e3, e1, e2])
    have u2 := eq_condKernel_of_measure_eq_compProd (ρ := κ.prod (levelLaw b)) (Kernel.const Ω (levelLaw b)) (by rw [e3, ← e4])
    rw [e3] at u1 u2
    filter_upwards [u1, u2] with ω a1 a2
    rw [← hK2, a1, ← a2]; rfl
  have key : ∀ᵐ p ∂lam, Good (f p.1) b p.2 := by
    rw [← hdis]
    refine (Measure.ae_compProd_iff (meas_good h hf mf b)).2 ?_
    exact hη.mono fun ω hω => fixed (hf ω) h hω
  exact ae_of_ae_map mXJ.aemeasurable key

theorem random {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ → ℂ} (h : S43.U6_1a) (hf : ∀ ω, MoT.Conf (f ω) dWin dWin)
    (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) {b : ℝ}
    {𝒳 : Type} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsFiniteMeasure P] {κ : Measure Ω} [IsFiniteMeasure κ] {X : 𝒳 → Ω} {J0 fld : 𝒳 → Fld dWin}
    (aX : AEMeasurable X P) (aJ : AEMeasurable J0 P) (aF : AEMeasurable fld P) (hl : P.map (fun x => (X x, fld x)) = κ.prod (levelLaw b))
    (hp : ∀ᵐ x ∂P, fld x = pl (f (X x)) (J0 x)) : ∀ᵐ x ∂P, Good (f (X x)) b (J0 x) := by
  have hl' : MeasurePreserving (fun x => (aX.mk X x, aF.mk fld x)) P (κ.prod (levelLaw b)) := by
    refine ⟨aX.measurable_mk.prodMk aF.measurable_mk, ?_⟩
    rw [← hl]
    refine Measure.map_congr ?_
    filter_upwards [aX.ae_eq_mk, aF.ae_eq_mk] with x h1 h2
    rw [h1, h2]
  have k := random_meas h hf mf aJ.measurable_mk hl' (by
    filter_upwards [aX.ae_eq_mk, aF.ae_eq_mk, aJ.ae_eq_mk, hp] with x h1 h2 h3 h4
    rw [← h1, ← h2, ← h3]; exact h4)
  filter_upwards [k, aX.ae_eq_mk, aJ.ae_eq_mk] with x h1 h2 h3
  rw [h2, h3]; exact h1

/-! ## The family of charts -/

variable {d : ℕ → S07.ClosedDisk}

/-- `x` are the values of the chart `g` on the sequence. -/
structure Vals (d : ℕ → S07.ClosedDisk) (x : ℕ → ℂ) (g : ℂ → ℂ) : Prop where
  conf : MoT.Conf g dWin dWin
  cont : ContinuousOn g (Metric.closedBall 0 1)
  eq : ∀ i, x i = g (d i)

theorem in_closed {z : ℂ} (hz : z ∈ points dWin) : z ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [P465.pts] at hz; exact Metric.ball_subset_closedBall hz

theorem Vals.lim {x : ℕ → ℂ} {g : ℂ → ℂ} (h : Vals d x g) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) {i : ℕ → ℕ}
    (hi : Tendsto (fun k => d (i k)) atTop (𝓝 ⟨z, hz⟩)) : Tendsto (fun k => x (i k)) atTop (𝓝 (g z)) := by
  have hc : Continuous fun y : S07.ClosedDisk => g y := continuousOn_iff_continuous_domRestrict.1 h.cont
  simp only [h.eq]
  exact (hc.tendsto _).comp hi

theorem family (hd : DenseRange d) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℕ → ℂ} (aX : AEMeasurable X P) {ch : Ω → ℂ → ℂ} (h : ∀ᵐ w ∂P, Vals d (X w) (ch w)) :
    ∃ f : (ℕ → ℂ) → ℂ → ℂ, (∀ x, MoT.Conf (f x) dWin dWin) ∧ (∀ z ∈ points dWin, Measurable fun x => f x z) ∧
      ∀ᵐ w ∂P, EqOn (f (X w)) (ch w) (points dWin) := by
  have h' : ∀ᵐ x ∂P.map X, ∃ g, Vals d x g := P204.ae_map_of_aemeasurable aX (h.mono fun w hw => ⟨_, hw⟩)
  obtain ⟨G, hG, mG, G0⟩ : ∃ G : Set (ℕ → ℂ), (∀ x ∈ G, ∃ g, Vals d x g) ∧ MeasurableSet G ∧ ∀ᵐ x ∂P.map X, x ∈ G := by
    refine ⟨(toMeasurable (P.map X) {x | ¬∃ g, Vals d x g})ᶜ, fun x hx => not_not.1 fun hn => hx (subset_toMeasurable _ _ hn),
      (measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [ae_iff]
    simp only [mem_compl_iff, not_not]
    exact (measure_toMeasurable _).trans h'
  have hs : ∀ z : S07.ClosedDisk, ∃ i : ℕ → ℕ, Tendsto (fun k => d (i k)) atTop (𝓝 z) := by
    intro z
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_seq_limit.1 (hd z)
    choose i hi using hu
    exact ⟨i, by simpa only [hi] using hu'⟩
  let f : (ℕ → ℂ) → ℂ → ℂ := fun x => if hx : x ∈ G then (hG x hx).choose else id
  have f1 : ∀ x (hx : x ∈ G), Vals d x (f x) := fun x hx => by
    show Vals d x (if hx : x ∈ G then (hG x hx).choose else id)
    rw [dite_eq_left hx]; exact (hG x hx).choose_spec
  have f2 : ∀ x, x ∉ G → f x = id := fun x hx => dite_eq_right hx
  refine ⟨f, fun x => ?_, fun z hz => ?_, ?_⟩
  · by_cases hx : x ∈ G
    · exact (f1 x hx).conf
    · rw [f2 x hx]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  · obtain ⟨i, hi⟩ := hs ⟨z, in_closed hz⟩
    refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) (x : ℕ → ℂ) => if x ∈ G then x (i k) else z)
      (fun k => Measurable.ite mG (measurable_pi_apply _) measurable_const) ?_
    refine tendsto_pi_nhds.2 fun x => ?_
    by_cases hx : x ∈ G
    · simp only [ite_eq_left hx]; exact (f1 x hx).lim _ hi
    · simp only [ite_eq_right hx, f2 x hx]; exact tendsto_const_nhds
  · filter_upwards [h, ae_of_ae_map aX G0] with w h1 h2 z hz
    obtain ⟨i, hi⟩ := hs ⟨z, in_closed hz⟩
    exact tendsto_nhds_unique ((f1 _ h2).lim _ hi) (h1.lim _ hi)

end CriticalFK.P1723
