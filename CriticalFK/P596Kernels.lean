import CriticalFK.P596Rule
import CriticalFK.P596Same
import CriticalFK.P594Topology
import CriticalFK.P511Topology

/-! P596. Lemma 7.20, kernels: ONE kernel for all pairs (chart, block) of one local type.
The readings of L7.20 and the kernels of (7.2) must then be chosen by local types; the
two repaired inputs say this. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P596
open I01

/-- Pairs (chart, block) of one local type read the raw block in the same way. -/
def LocalUnitReading (Φ : UnitReading) : Prop :=
  ∀ u c b c' b', SameLocal ⟨c,b⟩ ⟨c',b'⟩ → HEq (Φ u c b) (Φ u c' b')

/-- `I01.IsProfileReading` by local types: the map R reads the local type through the
first coordinate of the signature only. -/
def IsProfileReading_repaired (Φ : UnitReading) : Prop :=
  (∀ u c b, Measurable (Φ u c b)) ∧ LocalUnitReading Φ ∧
  ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K →
    ∃ R : LocalSignature × BlockPayload → SurfaceProfiles, ReadsProfiles Φ g K fun _ _ => R

/-- `I01.E7_2_embedded_actual` with one more clause: kernels of the same local type and
the same reference law are the same. -/
def E7_2_embedded_repaired : Prop :=
  ∀ ρ : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload),
    ∃ N : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload,
      (∀ c b, IsMarkovKernel (N c b)) ∧
      (∀ c b c' b', SameLocal ⟨c,b⟩ ⟨c',b'⟩ → ρ c b = ρ c' b' → N c b = N c' b') ∧
      ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
        (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L → L.reference = ρ →
        ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) →
          (∀ b, Measurable (entryData c b)) ∧
          ∀ bound : ℕ, ∀ A : Set ((SurfaceInput × MosaicMarks) × ChartCut c), MeasurableSet A →
          ∀ V : Fin c.blocks → Set BlockPayload, (∀ b, MeasurableSet (V b)) →
            limitChartMeasure x.primary c bound
                {z | (markedInput x z,L.cut c z) ∈ A ∧ ∀ b, (L.actual c b z).2 ∈ V b} =
              ∫⁻ z in {z | (markedInput x z,L.cut c z) ∈ A}, ∏ b, N c b (entryData c b (L.cut c z)) (V b)
                ∂limitChartMeasure x.primary c bound

/-- `I01.L7_20_readout_actual` for the repaired readings. -/
def L7_20_readout_repaired : Prop := ∃ Φ : UnitReading, IsProfileReading_repaired Φ

/-- `I01.L7_20_kernels_actual` for the repaired readings; the rest of the text is the old one. -/
def L7_20_kernels_repaired : Prop :=
  ∀ Φ : UnitReading, IsProfileReading_repaired Φ → ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K →
    ∀ ρ : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload),
      ∃ Q : Kernel LocalSignature SurfaceProfiles, IsMarkovKernel Q ∧
        ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
          [IsFiniteMeasure x.primary.law] (T : CostUnits) (L : BlockLimits Ω),
          IsSurfaceBlocks κ x T (stageReaders Φ T) L → L.reference = ρ →
          ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) → ∀ b, ∀ᵐ z ∂allChartMeasure x.primary c,
            BlockProtects g x c b K z →
              condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
                  x.primary.law (surfaceInput x z.1) =
                Q (localSignature g x L c b z)

theorem IsProfileReading_of {Φ : UnitReading} (h : IsProfileReading_repaired Φ) : IsProfileReading Φ :=
  h

theorem E7_2_embedded_of (h : E7_2_embedded_repaired) : E7_2_embedded_actual := h

theorem L7_20_readout_of (h : L7_20_readout_repaired) : L7_20_readout_actual :=
  h.imp fun _ => IsProfileReading_of

/-- The local type is a natural number: a kernel may be chosen for each. -/
def glueKernel {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (n : A → ℕ) (hn : Measurable n)
    (k : ℕ → Kernel A B) : Kernel A B where
  toFun a := k (n a) a
  measurable' := by
    refine fun s hs => ?_
    have : (fun a => k (n a) a) ⁻¹' s = ⋃ i, n ⁻¹' {i} ∩ k i ⁻¹' s := by
      ext a; simp
    rw [this]
    exact .iUnion fun i => (hn (measurableSet_singleton i)).inter ((k i).measurable hs)

theorem glueKernel_apply {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (n : A → ℕ)
    (hn : Measurable n) (k : ℕ → Kernel A B) (a : A) : glueKernel n hn k a = k (n a) a := rfl

instance glueKernel_markov {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (n : A → ℕ)
    (hn : Measurable n) (k : ℕ → Kernel A B) [∀ i, IsMarkovKernel (k i)] :
    IsMarkovKernel (glueKernel n hn k) :=
  ⟨fun a => inferInstanceAs (IsProbabilityMeasure (k (n a) a))⟩

/-- Kernel of the local type number n: N for the pair with code n, then the reading R. -/
def typeKernel (N : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload)
    (R : LocalSignature × BlockPayload → SurfaceProfiles) (n : ℕ) :
    Kernel LocalSignature SurfaceProfiles :=
  match Encodable.decode (α := LocalChartType) n with
  | some q => (Kernel.id ×ₖ (N q.1 q.2).comap (fun σ : LocalSignature => σ.2.1)
      (measurable_fst.comp measurable_snd)).map R
  | none => Kernel.const _ (Measure.dirac fun _ _ => 0)

theorem typeKernel_markov (N : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload)
    (hN : ∀ c b, IsMarkovKernel (N c b)) {R : LocalSignature × BlockPayload → SurfaceProfiles}
    (hR : Measurable R) (n : ℕ) : IsMarkovKernel (typeKernel N R n) := by
  unfold typeKernel
  split
  · exact Kernel.IsMarkovKernel.map _ hR
  · infer_instance

theorem typeKernel_encode (N : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload)
    (hN : ∀ c b, IsMarkovKernel (N c b)) {R : LocalSignature × BlockPayload → SurfaceProfiles}
    (hR : Measurable R) (q : LocalChartType) (σ : LocalSignature) :
    typeKernel N R (Encodable.encode q) σ = (N q.1 q.2 σ.2.1).map fun u => R (σ,u) := by
  simp only [typeKernel, Encodable.encodek]
  rw [Kernel.map_apply _ hR, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply,
    Measure.dirac_prod, Measure.map_map hR measurable_prodMk_left]
  rfl

theorem weak_congr {μ : ℕ → Measure (BlockParameter × BlockPayload)}
    {ν ν' : Measure (BlockParameter × BlockPayload)} (h : S03.WeakLimit μ ν)
    (h' : S03.WeakLimit μ ν') : ν = ν' := P511.weak_unique h h'

theorem reference_same {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    {T : CostUnits} {Φ : UnitReading} {L : BlockLimits Ω} (hΦ : LocalUnitReading Φ)
    (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) {c c' : FiniteChartCode} {b : Fin c.blocks}
    {b' : Fin c'.blocks} (h : SameLocal ⟨c,b⟩ ⟨c',b'⟩) : L.reference c b = L.reference c' b' := by
  have h1 := (hx.2.2.2.2.1 c b).2
  have h2 := (hx.2.2.2.2.1 c' b').2
  have : (fun j => referencePairLaw c b (x.primary.scale j) (stageReaders Φ T j c b)) =
      fun j => referencePairLaw c' b' (x.primary.scale j) (stageReaders Φ T j c' b') :=
    funext fun j => pairLaw_same h (hΦ _ c b c' b' h) _
  rw [this] at h1
  exact weak_congr h1 h2

theorem L7_20_kernels_repaired_of (hC : ChartsFromInput) (hE : E7_2_embedded_repaired) :
    L7_20_kernels_repaired := by
  intro Φ hΦ g hg K hK ρ
  obtain ⟨N, hN, hNs, hNr⟩ := hE ρ
  obtain ⟨R, hR⟩ := hΦ.2.2 g hg K hK
  have hRm : Measurable R := hR.1 ⟨⟨0,[]⟩,[],[],[],[[]]⟩ ⟨0,by simp [FiniteChartCode.blocks]⟩
  have := typeKernel_markov N hN hRm
  refine ⟨glueKernel (fun σ : LocalSignature => σ.1) measurable_fst (typeKernel N R), inferInstance, ?_⟩
  intro κ Ω _ x _ T L hx hρ c hc hres b
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
  have hV : Measurable (surfaceProfiles g x T) := (hx.2.2.1 g).2.1
  have hk : Measurable (restrictProfiles K) := by unfold restrictProfiles; fun_prop
  have h1 := chart_rule hC hx hg hc (N c) (hNr κ Ω x T _ L hx hρ c hc hres)
    (ι := Unit) (β := fun _ => b) (fun _ _ _ => rfl) (K := fun _ => K) (fun _ => hK)
    (R := fun _ _ _ => R) (fun _ => hR)
  have h2 : ∀ᵐ z ∂allChartMeasure x.primary c,
      condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
        x.primary.law (surfaceInput x z.1) =
      (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law (surfaceInput x z.1)).map
        (restrictProfiles K) := by
    have h := ae_of_ae_map hX (condDistrib_comp hX hV.aemeasurable hk)
    have h' := Measure.quasiMeasurePreserving_fst (μ := x.primary.law) (ν := mosaicMarkLaw) |>.ae h
    refine ae_restrict_of_ae ?_
    filter_upwards [h'] with z hz
    rw [Kernel.map_apply _ hk] at hz
    exact hz
  filter_upwards [h1, h2] with z h1 h2 hz
  have h3 := congrArg (fun μ => μ.map fun f : Unit → SurfaceProfiles => f ()) (h1 fun _ => hz)
  have hj : Measurable fun (v : SurfaceProfiles) (_ : Unit) => restrictProfiles K v :=
    measurable_pi_iff.2 fun _ => hk
  have hu : Measurable fun u => R (localSignature g x L c b z,u) := hRm.comp measurable_prodMk_left
  have hp : IsProbabilityMeasure ((N c b (entryData c b (L.cut c z))).map
      fun u => R (localSignature g x L c b z,u)) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  simp only [Measure.map_map (measurable_pi_apply ()) hj] at h3
  rw [h2, glueKernel_apply]
  obtain ⟨q, hq, hs⟩ := localNumber_spec ⟨c,b⟩
  have h4 : N c b = N q.1 q.2 :=
    hNs c b q.1 q.2 hs (by rw [← hρ]; exact reference_same hΦ.2.1 hx hs)
  change _ = typeKernel N R (localNumber ⟨c,b⟩) _
  rw [← hq, typeKernel_encode N hN hRm, ← h4]
  refine Eq.trans h3 ?_
  exact (measurePreserving_eval (fun _ : Unit => (N c b (entryData c b (L.cut c z))).map
      fun u => R (localSignature g x L c b z,u)) ()).map_eq

theorem L7_20_kernels_of_contract (h1 : ∀ Φ, IsProfileReading Φ → IsProfileReading_repaired Φ)
    (h2 : E7_2_embedded_actual → E7_2_embedded_repaired) (hC : ChartsFromInput)
    (hE : E7_2_embedded_actual) : L7_20_kernels_actual := fun Φ hΦ =>
  L7_20_kernels_repaired_of hC (h2 hE) Φ (h1 Φ hΦ)

/-- Lemma 7.20, kernels: the two texts are installed. -/
theorem L7_20_kernels_actual_of (hC : CriticalFK.I01.ChartsFromInput)
    (hE : CriticalFK.I01.E7_2_embedded_actual) : CriticalFK.I01.L7_20_kernels_actual :=
  L7_20_kernels_of_contract (fun _ h => h) (fun h => h) hC hE

#print axioms L7_20_kernels_repaired_of
#print axioms L7_20_kernels_actual_of
#print axioms L7_20_kernels_of_contract

end CriticalFK.P596
