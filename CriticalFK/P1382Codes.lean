import CriticalFK.P1382Lift

/-! P1382: the coupling on a space of uniform variables. First the intrinsic part (tree and finite maps) is
coupled together with the conditional laws of everything else; then one more uniform variable reads the rest. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1382

/-- Two sequences of bits in one. -/
def mix (a b : Bits) : Bits := fun n => if n % 2 = 0 then a (n / 2) else b (n / 2)
def evn (x : Bits) : Bits := fun n => x (2 * n)
def odd (x : Bits) : Bits := fun n => x (2 * n + 1)

@[simp] theorem evn_mix (a b : Bits) : evn (mix a b) = a := by ext n; simp [evn, mix]
@[simp] theorem odd_mix (a b : Bits) : odd (mix a b) = b := by
  ext n
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [odd, mix, h1, h2]

theorem measurable_evn : Measurable evn := measurable_pi_iff.2 fun n => measurable_pi_apply (2 * n)
theorem measurable_odd : Measurable odd := measurable_pi_iff.2 fun n => measurable_pi_apply (2 * n + 1)

theorem Measurable.mix {X : Type} [MeasurableSpace X] {f g : X → Bits} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => mix (f x) (g x) := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : n % 2 = 0
  · simpa [P1382.mix, h, Function.comp_def] using (measurable_pi_apply (n / 2)).comp hf
  · simpa [P1382.mix, h, Function.comp_def] using (measurable_pi_apply (n / 2)).comp hg

/-- All rational threshold tests of all masses. -/
def tst (m : List Bool → ℝ) : Bits := fun n =>
  match (Encodable.decode n : Option (List Bool × ℚ)) with
  | some p => decide ((p.2 : ℝ) < m p.1)
  | none => false

theorem tst_encode (m : List Bool → ℝ) (p : List Bool × ℚ) :
    tst m (Encodable.encode p) = decide ((p.2 : ℝ) < m p.1) := by simp [tst]

theorem measurable_tst : Measurable tst := by
  refine measurable_pi_iff.2 fun n => ?_
  unfold tst
  cases (Encodable.decode n : Option (List Bool × ℚ)) with
  | none => exact measurable_const
  | some p =>
    refine measurable_to_bool ?_
    have : (fun m : List Bool → ℝ => decide ((p.2 : ℝ) < m p.1)) ⁻¹' {true} =
        {m | (p.2 : ℝ) < m p.1} := by ext; simp
    rw [this]
    exact measurableSet_lt measurable_const (measurable_pi_apply _)

/-- All bits are constant in the end. -/
def Settles (x : ℕ → Bits) : Prop := ∀ n, ∃ b, ∀ᶠ j in atTop, x j n = b

theorem Settles.evn {x : ℕ → Bits} (h : Settles x) : Settles fun j => evn (x j) := fun n => h (2 * n)
theorem Settles.odd {x : ℕ → Bits} (h : Settles x) : Settles fun j => odd (x j) :=
  fun n => h (2 * n + 1)

theorem Settles.masses {m : ℕ → List Bool → ℝ} (hm : ∀ j, Masses (m j))
    (h : Settles fun j => tst (m j)) : ∃ m' : List Bool → ℝ, ∀ s, Tendsto (fun j => m j s) atTop (𝓝 (m' s)) := by
  have : ∀ s, ∃ l, Tendsto (fun j => m j s) atTop (𝓝 l) := fun s => by
    refine tendsto_of_tests (fun j => (hm j).nonneg s)
      (fun j => by have := low_le (hm j) s; have := low_nonneg (hm j) s; linarith) fun q => ?_
    obtain ⟨b, hb⟩ := h (Encodable.encode (s, q))
    exact ⟨b, by simpa only [tst_encode] using hb⟩
  choose m' hm' using this
  exact ⟨m', hm'⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- Uniform variables: one common value and one for each stage. -/
abbrev Noise := I × (ℕ → I)
def noiseLaw : Measure Noise :=
  (volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
instance : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance

/-- **Intrinsic coupling.** Along a subsequence all bits of the codes settle. -/
theorem couple_codes (P : Measure Ω) [IsProbabilityMeasure P] {G : Type} [MeasurableSpace G]
    [StandardBorelSpace G] {g : ℕ → Ω → G} (hg : ∀ j, Measurable (g j)) {C : ℕ → G → Bits}
    (hC : ∀ j, Measurable (C j)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g' : ℕ → Noise → G, (∀ j, Measurable (g' j)) ∧
      (∀ j, noiseLaw.map (g' j) = P.map (g (r j))) ∧
      ∀ᵐ z ∂noiseLaw, Settles fun j => C (r j) (g' j z) := by
  have hc : ∀ j, Measurable fun ω => C j (g j ω) := fun j => (hC j).comp (hg j)
  have hp : ∀ j, IsProbabilityMeasure (P.map fun ω => C j (g j ω)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hc j).aemeasurable).2 inferInstance
  obtain ⟨r, m', hr, hm⟩ := masses_subseq fun j => masses_mass (P.map fun ω => C j (g j ω))
  have : Nonempty G := (nonempty_of_isProbabilityMeasure P).map (g 0)
  choose f hf hfl using fun j => Kernel.exists_measurable_map_eq_unitInterval
    (condDistrib (g j) (fun ω => C j (g j ω)) P)
  let c : ℕ → I → Bits := fun j u => rep (mass (P.map fun ω => C (r j) (g (r j) ω))) u
  have hcm : ∀ j, Measurable (c j) := fun j => measurable_rep_right _
  let g' : ℕ → Noise → G := fun j z => f (r j) (c j z.1) (z.2 j)
  have hpair : ∀ j, noiseLaw.map (fun z => (c j z.1, g' j z)) =
      P.map (fun ω => (C (r j) (g (r j) ω), g (r j) ω)) := by
    intro j
    rw [← law_lift (compProd_map_condDistrib (hc (r j)).aemeasurable (hg (r j)).aemeasurable).symm
      (hf (r j)) (hfl (r j)) (ν := (volume : Measure I)) (hcm j) (lawOf_mass _),
      ← map_eval (volume : Measure I) j, Measure.map_map]
    · rfl
    · exact ((hcm j).comp measurable_fst).prodMk
        ((hf (r j)).comp (((hcm j).comp measurable_fst).prodMk measurable_snd))
    · exact measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  have hg' : ∀ j, Measurable (g' j) := fun j =>
    (hf (r j)).comp (((hcm j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  refine ⟨r, hr, g', hg', fun j => ?_, ?_⟩
  · have := congrArg (Measure.map Prod.snd) (hpair j)
    have k1 : Measurable fun z : Noise => (c j z.1, g' j z) :=
      ((hcm j).comp measurable_fst).prodMk (hg' j)
    have k2 : Measurable fun ω => (C (r j) (g (r j) ω), g (r j) ω) := (hc _).prodMk (hg _)
    rwa [Measure.map_map measurable_snd k1, Measure.map_map measurable_snd k2] at this
  · have h1 : ∀ᵐ z ∂noiseLaw, ∀ j, C (r j) (g' j z) = c j z.1 := by
      refine ae_all_iff.2 fun j => ?_
      have hs : MeasurableSet {p : Bits × G | C (r j) p.2 = p.1} :=
        measurableSet_eq_fun ((hC _).comp measurable_snd) measurable_fst
      have h2 : ∀ᵐ p ∂P.map (fun ω => (C (r j) (g (r j) ω), g (r j) ω)), C (r j) p.2 = p.1 :=
        (ae_map_iff ((hc _).prodMk (hg _)).aemeasurable hs).2 (Eventually.of_forall fun _ => rfl)
      rw [← hpair j] at h2
      exact (ae_map_iff (((hcm j).comp measurable_fst).prodMk (hg' j)).aemeasurable hs).1 h2
    have h2 : ∀ᵐ z ∂noiseLaw, ∀ s, (z.1 : ℝ) ≠ low m' s :=
      Measure.quasiMeasurePreserving_fst.ae (ae_ne_low m')
    filter_upwards [h1, h2] with z hz1 hz2 n
    refine ⟨rep m' z.1 n, ?_⟩
    filter_upwards [rep_eventually hm hz2 n] with j hj
    rw [hz1 j]
    exact hj

/-- Push a composition product along a map which the kernel factors through. -/
theorem compProd_comap_map {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ] {φ : X → Y} (hφ : Measurable φ)
    (κ : Kernel Y Z) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ.comap φ hφ).map (fun z => (φ z.1, z.2)) = μ.map φ ⊗ₘ κ := by
  have hg : Measurable (fun z : X × Z => (φ z.1, z.2)) :=
    (hφ.comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  ext s hs
  rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hφ]
  rfl

theorem measurable_mass_kernel {G : Type} [MeasurableSpace G] (κ : Kernel G Bits) :
    Measurable fun g => mass (κ g) :=
  measurable_pi_iff.2 fun s => (κ.measurable_coe (measurableSet_word s)).ennreal_toReal

end CriticalFK.P1382
