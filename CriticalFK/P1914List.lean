import CriticalFK.P1747Family

/-! P1914: `P1747.family_bound` for any patch (K,U) and any reader G of the passage profiles which is a Borel function g of the
profiles in K. The proof is the one of P1747. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1914
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P705
open P1747 (pool_bound poolMean poolMean_measurable poolMean_le_one section_measurable Vectors)

theorem reads_of (hK : FieldCompanionExtension) (h87 : I01.P8_7_actual) {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω}
    (hy : IsSurface .free y) (hs : IsSharedInput (inputLaw y)) [IsFiniteMeasure (surfaceLaw .marks y)] {T : CostUnits}
    (hT : T.Positive) (hl : HasSurfaceLimits y T) {K : Set ℂ} (hKc : IsCompact K) {G : PassageProfiles → PassageProfiles}
    {H : SurfaceProfiles → SurfaceProfiles} (hH : Measurable H) {Z : Ω × S10.WallSample → SurfaceProfiles}
    (hZ : Z = H ∘ fun s => restrictProfiles K (surfaceProfiles .marks y T s.1)) {g : SurfaceProfiles → PassageProfiles}
    (hg : Measurable g) (hG : (fun s : Ω × S10.WallSample => G (surfacePassage .marks y T s.1)) = g ∘ Z) :
    (∀ᵐ s ∂surfaceLaw .marks y,
      condDistrib (fun s : Ω × S10.WallSample => G (surfacePassage .marks y T s.1)) (fieldInput y) (surfaceLaw .marks y)
        (fieldInput y s) = readKernel y T G (inputFields .marks (fieldInput y s))) ∧
    ∀ᵐ v ∂fieldInputLaw .marks y,
      (condDistrib Z (fieldInput y) (surfaceLaw .marks y) v).map g = readKernel y T G (inputFields .marks v) := by
  have hv := fieldInput_aemeasurable hK hy
  have hf := inputFields_marks_measurable
  have hR := restricted_measurable K hl
  have hZm : Measurable Z := hZ ▸ hH.comp hR
  have h1 := kernel_readout hv hR.aemeasurable hf (hg.comp hH) ((h87 .free Ω y T hy hs hT hl .marks marks_ne).1 K hKc)
  rw [Function.comp_assoc, ← hZ, ← hG] at h1
  refine ⟨h1, ?_⟩
  filter_upwards [kernel_on_law hv hf h1, condDistrib_comp hv hZm.aemeasurable hg] with v h2 h3
  rw [← Kernel.map_apply _ hg, ← h3, ← hG]
  exact h2

variable {Ω : Type} [MeasurableSpace Ω] {U : Window} {K : Set ℂ}

/-- The probability of A for the entry e of a vector of kernels, at the local fields l. -/
def entry (g : LocalProfiles → PassageProfiles) (A : Set (LocalPair U × PassageProfiles)) (e : ℕ) (l : LocalPair U)
    (y : Vectors) : ℝ≥0∞ := (y e 0 : Measure LocalProfiles) {v | (l,g v) ∈ A}

theorem entry_measurable {g : LocalProfiles → PassageProfiles} (hg : Measurable g) {A : Set (LocalPair U × PassageProfiles)}
    (hA : MeasurableSet A) (e : ℕ) : Measurable (Function.uncurry (entry g A e)) := by
  let k : Kernel (LocalPair U × Vectors) LocalProfiles :=
    ⟨fun p => (p.2 e 0 : Measure LocalProfiles), measurable_subtype_coe.comp
      ((measurable_pi_apply 0).comp ((measurable_pi_apply e).comp measurable_snd))⟩
  have : IsMarkovKernel k := ⟨fun p => by change IsProbabilityMeasure (p.2 e 0 : Measure LocalProfiles); infer_instance⟩
  have hs : MeasurableSet {q : (LocalPair U × Vectors) × LocalProfiles | (q.1.1,g q.2) ∈ A} :=
    (measurable_fst.fst.prodMk (hg.comp measurable_snd)) hA
  exact Kernel.measurable_kernel_prodMk_left (κ := k) hs

/-- The conditional probability of A, given the fields: fields on U, profiles read by G. -/
def value (U : Window) (G : PassageProfiles → PassageProfiles) (y : RawSurfaceData Ω) [IsFiniteMeasure (surfaceLaw .marks y)]
    (T : CostUnits) (A : Set (LocalPair U × PassageProfiles)) (F : PlaneField × S10.AuxiliaryField) : ℝ≥0∞ :=
  readKernel y T G F {p | (S16.localFields U F,p) ∈ A}

theorem value_measurable (G : PassageProfiles → PassageProfiles) (y : RawSurfaceData Ω) [IsFiniteMeasure (surfaceLaw .marks y)]
    (T : CostUnits) {A : Set (LocalPair U × PassageProfiles)} (hA : MeasurableSet A) : Measurable (value U G y T A) :=
  section_measurable _ (P589.localFields_measurable U) hA

theorem value_le (G : PassageProfiles → PassageProfiles) (y : RawSurfaceData Ω) [IsFiniteMeasure (surfaceLaw .marks y)]
    (T : CostUnits) (A : Set (LocalPair U × PassageProfiles)) (F : PlaneField × S10.AuxiliaryField) : value U G y T A F ≤ 1 :=
  (prob_le_one : condDistrib (fun s : Ω × S10.WallSample => G (surfacePassage .marks y T s.1)) (surfaceFields y)
    (surfaceLaw .marks y) F _ ≤ 1)

theorem value_entry (hK : FieldCompanionExtension) {y : ℕ → RawSurfaceData Ω} {T : ℕ → CostUnits}
    (hy : IsSurfaceFamily y T) [∀ e, IsFiniteMeasure (surfaceLaw .marks (y e))]
    {g : LocalProfiles → PassageProfiles} (hg : Measurable g) {G : PassageProfiles → PassageProfiles} {e : ℕ}
    (hr : ∀ᵐ v ∂fieldInputLaw .marks (y e), (condDistrib (fun s : Ω × S10.WallSample => restrictProfiles K
      (surfaceProfiles .marks (y e) (T e) s.1)) (fieldInput (y e)) (surfaceLaw .marks (y e)) v).map (fun v => g (v 0)) =
        readKernel (y e) (T e) G (inputFields .marks v))
    {A : Set (LocalPair U × PassageProfiles)} (hA : MeasurableSet A) :
    ∀ᵐ v ∂fieldInputLaw .marks (y e), value U G (y e) (T e) A (inputFields .marks v) =
      entry g A e (S16.localFields U (inputFields .marks v)) (familyVector .marks y T K U v) := by
  have hi := P589.FieldInputMeasurable_of hK
  filter_upwards [hr, P701.fullKernel_ae hi (hy e).1 (hy e).2.2.1 K U] with v h1 h2
  have hm : MeasurableSet {p : PassageProfiles | (S16.localFields U (inputFields .marks v),p) ∈ A} := measurable_prodMk_left hA
  have hm' : MeasurableSet {w : LocalProfiles | (S16.localFields U (inputFields .marks v),g w) ∈ A} :=
    (measurable_const.prodMk hg) hA
  have hgm : Measurable fun v : SurfaceProfiles => g (v 0) := hg.comp (measurable_pi_apply 0)
  rw [value, ← h1, Measure.map_apply hgm hm]
  change _ = (profileExperiment .marks (y e) (T e) K U).fullKernel 0 v _
  rw [h2 0, Measure.map_apply (measurable_pi_apply 0) hm']
  rfl

/-- One list serves all members: a bound by one function of the fields on U, with a small mean, uniformly in the member. -/
theorem family_bound (hK : FieldCompanionExtension) (h724 : I01.T7_24_family_actual)
    {y : ℕ → RawSurfaceData Ω} {T : ℕ → CostUnits} (hy : IsSurfaceFamily y T)
    (hM : P1816.MixedPair (inputLaw (y 0))) [∀ e, IsFiniteMeasure (surfaceLaw .marks (y e))] (hp : IsPatches (fun _ : Fin 1 => K) fun _ => U)
    {g : LocalProfiles → PassageProfiles} (hg : Measurable g) {G : PassageProfiles → PassageProfiles}
    (hr : ∀ e, ∀ᵐ v ∂fieldInputLaw .marks (y e), (condDistrib (fun s : Ω × S10.WallSample => restrictProfiles K
      (surfaceProfiles .marks (y e) (T e) s.1)) (fieldInput (y e)) (surfaceLaw .marks (y e)) v).map (fun v => g (v 0)) =
        readKernel (y e) (T e) G (inputFields .marks v))
    {η : ℝ≥0∞} (hη : 0 < η) (hη' : η ≠ ∞) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≠ ∞ ∧ ∀ (e : ℕ) (A : Set (LocalPair U × PassageProfiles)), MeasurableSet A →
      ∃ φ : LocalPair U → ℝ≥0∞, Measurable φ ∧ (∀ t, φ t ≤ 1) ∧
        (∀ᵐ F ∂P701.fieldsLaw (y e), value U G (y e) (T e) A F ≤ φ (S16.localFields U F)) ∧
        (∫⁻ F, value U G (y e) (T e) A F ∂P701.fieldsLaw (y e) ≤ q →
          ∫⁻ F, φ (S16.localFields U F) ∂P701.fieldsLaw (y e) ≤ η) := by
  have hi := P589.FieldInputMeasurable_of hK
  obtain ⟨κ, hκ, hC⟩ := h724 Ω y T hy hM 1 (fun _ => K) (fun _ => U) hp
  obtain ⟨C, hC⟩ := hC 0
  obtain ⟨hκm, hκi⟩ := hκ
  have h0 := hi .free Ω (y 0) (hy 0).1 .marks marks_ne
  have := h0.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks (y 0)) := (Measure.isProbabilityMeasure_map_iff h0.2.2.1).2 inferInstance
  have hsame : ∀ e, fieldInputLaw .marks (y e) = fieldInputLaw .marks (y 0) := fun e => P557.family_input hy hi e
  have hf := inputFields_marks_measurable
  have hloc := P589.localFields_measurable U
  have hY : Measurable (familyVector .marks y T K U) := measurable_pi_iff.2 fun e => P701.vector_measurable _
  have m0 : Measurable fun p : Fin 1 → Seeds => p 0 := measurable_pi_apply 0
  have hκ0 : IsMarkovKernel (patchPool κ 0) := Kernel.IsMarkovKernel.map _ m0
  have hind : ((fieldInputLaw .marks (y 0)) ⊗ₘ patchPool κ 0).map (fun v => (inputFields .marks v.1,v.2)) =
      ((fieldInputLaw .marks (y 0)).map (inputFields .marks)).prod seedsLaw := by
    have a1 := congrArg (Measure.map (Prod.map (id : PlaneField × S10.AuxiliaryField → _) fun p : Fin 1 → Seeds => p 0)) hκi
    have a2 := Measure.map_prod_map ((fieldInputLaw .marks (y 0)).map (inputFields .marks))
      (Measure.pi fun _ : Fin 1 => seedsLaw) measurable_id m0
    have a3 : (Measure.pi fun _ : Fin 1 => seedsLaw).map (fun p => p 0) = seedsLaw :=
      (measurePreserving_eval (fun _ : Fin 1 => seedsLaw) 0).map_eq
    have m1 : Measurable fun v : FieldInput × (Fin 1 → Seeds) => (inputFields .marks v.1,v.2) :=
      (hf.comp measurable_fst).prodMk measurable_snd
    have m2 : Measurable fun v : FieldInput × Seeds => (inputFields .marks v.1,v.2) :=
      (hf.comp measurable_fst).prodMk measurable_snd
    rw [← a2, Measure.map_id, a3, Measure.map_map (measurable_id.prodMap m0) m1] at a1
    rw [← a1, patchPool, Measure.compProd_map m0, Measure.map_map m2 (measurable_id.prodMap m0)]
    rfl
  have hl : Measurable fun v : FieldInput × Seeds => (S16.localFields U (inputFields .marks v.1),v.2) :=
    ((hloc.comp hf).comp measurable_fst).prodMk measurable_snd
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((fieldInputLaw .marks (y 0)) ⊗ₘ patchPool κ 0).map
      (fun v => (S16.localFields U (inputFields .marks v.1),v.2)) (C.truncationBad N ((N : ℝ≥0∞) + 1)⁻¹) < η / 2 := by
    let l := fun v : FieldInput × Seeds => (S16.localFields U (inputFields .marks v.1),v.2)
    let C' : S14.AtomCatalogue (FieldInput × Seeds) Vectors :=
      ⟨fun v => C.count (l v), fun v => C.value (l v), fun v => C.weight (l v)⟩
    obtain ⟨N, hN⟩ := P326.exists_truncation ((fieldInputLaw .marks (y 0)) ⊗ₘ patchPool κ 0) C'
      ⟨hC.1.1.comp hl, fun j => (hC.1.2.1 j).comp hl, fun j => (hC.1.2.2 j).comp hl⟩ hC.2.1 (ENNReal.half_pos hη.ne')
    refine ⟨N, ?_⟩
    rw [Measure.map_apply hl (P316.measurableSet_bad C hC.1.1 hC.1.2.2 N _)]
    exact hN
  set δ : ℝ≥0∞ := ((N : ℝ≥0∞) + 1)⁻¹
  have d0 : δ ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
  have d1 : δ ≠ ∞ := ENNReal.inv_ne_top.2 (by positivity)
  refine ⟨δ * (η / 2), ENNReal.mul_pos d0 (ENNReal.half_pos hη.ne').ne',
    ENNReal.mul_ne_top d1 (ENNReal.div_ne_top hη' (by norm_num)), fun e A hA => ?_⟩
  have hv := value_entry (U := U) hK hy hg (hr e) hA
  rw [hsame e] at hv
  have hG := entry_measurable (U := U) hg hA e
  obtain ⟨b1, b2⟩ := pool_bound hf hloc hind hY hC hG (fun _ _ => prob_le_one) (value_measurable G (y e) (T e) hA) hv
  have hlaw : P701.fieldsLaw (y e) = (fieldInputLaw .marks (y 0)).map (inputFields .marks) := by
    rw [P701.fieldsLaw, hsame e]
  refine ⟨poolMean seedsLaw C (entry g A e), poolMean_measurable hC.1 hG, poolMean_le_one, hlaw ▸ b1, fun h => ?_⟩
  rw [hlaw] at h ⊢
  refine (b2 N δ (pos_iff_ne_zero.2 d0) d1.lt_top).trans ?_
  calc _ ≤ η / 2 + δ⁻¹ * (δ * (η / 2)) := by gcongr
    _ = η := by rw [← mul_assoc, ENNReal.inv_mul_cancel d0 d1, one_mul, ENNReal.add_halves]

end CriticalFK.P1914
