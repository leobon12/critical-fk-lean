import CriticalFK.P1832Tour
import CriticalFK.K13OneLaw
import CriticalFK.P465Soft
import CriticalFK.P189Borel

/-! P1832. From limits of the history and from pairs of explorations to settled trees (`settled_of_exploration`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1832
open I01 P704 K13

instance history_standard : StandardBorelSpace P1831.History := by
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have : PolishSpace ST3.Loop := ST3.loop_polish
  have : StandardBorelSpace (FiniteMeasure ST1.Sphere) := P189.finite_standard
  let : MetricSpace ST2.SphereProbability := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace ST2.SphereProbability := by infer_instance
  have : StandardBorelSpace ST2.SphereProbability := inferInstance
  have : StandardBorelSpace ST1.AreaMeasure := this
  infer_instance

instance history_nonempty : Nonempty P1831.History := ⟨((((areaOf 0,0),(ST3.loopOf (ContinuousMap.const _ (Classical.arbitrary _)),(default,default))),(0,0)),Classical.arbitrary _)⟩

/-- A change of the parameter of a kernel. -/
theorem map_draw {X Y D : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace D] (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → Y} (hg : Measurable g) (κ : Kernel Y D) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ.comap g hg).map (fun p => (g p.1,p.2)) = μ.map g ⊗ₘ κ := by
  have hm : Measurable fun p : X × D => (g p.1,p.2) := (hg.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hm hS, Measure.compProd_apply (hm hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hg]
  rfl

/-- Convergence in probability along a map which respects null sets. -/
theorem SubLimit.pull {X W E : Type} [MeasurableSpace X] [MeasurableSpace W] [TopologicalSpace E] {μ : Measure X} {ν : Measure W}
    {f : ℕ → X → E} {F : X → E} (h : SubLimit μ f F) {φ : W → X} (hφ : ∀ p : X → Prop, (∀ᵐ a ∂μ, p a) → ∀ᵐ w ∂ν, p (φ w)) :
    SubLimit ν (fun j w => f j (φ w)) fun w => F (φ w) := fun r hr =>
  let ⟨s, hs, a⟩ := h r hr
  ⟨s, hs, hφ _ a⟩

theorem SubLimit.congr {X E : Type} [MeasurableSpace X] [TopologicalSpace E] {μ : Measure X} {f : ℕ → X → E} {F F' : X → E}
    (h : SubLimit μ f F) (e : ∀ᵐ a ∂μ, F a = F' a) : SubLimit μ f F' := fun r hr =>
  let ⟨s, hs, a⟩ := h r hr
  ⟨s, hs, by filter_upwards [a, e] with x a b; rw [← b]; exact a⟩

section Descend
variable {X D E : Type} [MeasurableSpace X] [MeasurableSpace D] [TopologicalSpace E] [T2Space E] [Nonempty E]

/-- A limit in probability of variables which do not read the second coordinate does not read it either. -/
theorem SubLimit.descend {μ : Measure X} [SFinite μ] {κ : Kernel X D} [IsMarkovKernel κ] {f : ℕ → X → E} {F : X × D → E}
    (h : SubLimit (μ ⊗ₘ κ) (fun j p => f j p.1) F) : ∃ H : X → E, SubLimit μ f H ∧ ∀ᵐ p ∂μ ⊗ₘ κ, F p = H p.1 := by
  obtain ⟨s, hs, a⟩ := h id strictMono_id
  let H : X → E := fun x => limUnder atTop fun j => f (id (s j)) x
  have hH : ∀ᵐ p ∂μ ⊗ₘ κ, F p = H p.1 := a.mono fun p hp => hp.limUnder_eq.symm
  refine ⟨H, fun r hr => ?_, hH⟩
  obtain ⟨t, ht, b⟩ := h r hr
  refine ⟨t, ht, ?_⟩
  have c : ∀ᵐ p ∂μ ⊗ₘ κ, Tendsto (fun j => f (r (t j)) p.1) atTop (𝓝 (H p.1)) := by
    filter_upwards [b, hH] with p b c
    rw [← c]; exact b
  filter_upwards [Measure.ae_ae_of_ae_compProd c] with x hx
  exact hx.exists.choose_spec
end Descend

/-- Two draws of the exploration for one law, with equal limit histories, show the same tree and places. -/
def TourRead (r r' : Tour) : Prop :=
  ∀ e e', limitHistory r.1 e r.2.2 = limitHistory r'.1 e' r'.2.2 → treePart r.1 = treePart r'.1

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- The sample with extra seeds and with an exploration of its input. -/
def tourLaw (x : RawSurfaceData Ω) (q : Kernel Input Data) {E : Ω → Input} (hE : Measurable E) : Measure ((Ω × Pool) × Data) :=
  pooledLaw x ⊗ₘ q.comap (fun p : Ω × Pool => E p.1) (hE.comp measurable_fst)

theorem settled_of_exploration [IsProbabilityMeasure x.primary.law] (hs : OnSphere (inputLaw x)) {q : Kernel Input Data}
    (hq : IsExploration q (inputLaw x)) (hr : Generic TourRead) {E : Ω → Input} (hE : Measurable E)
    (he : surfaceInput x =ᵐ[x.primary.law] E) (hm : ∀ j, AEMeasurable (P1831.historyAt x j) (pooledLaw x))
    (hL : AEMeasurable (fun a : Input × Pool × Data => limitHistory a.1 a.2.1 a.2.2.2)
      ((tourLaw x q hE).map fun w => (E w.1.1,w.1.2,w.2)))
    (hl : SubLimit (tourLaw x q hE) (fun j w => P1831.historyAt x j w.1) fun w => limitHistory (E w.1.1) w.1.2 w.2.2)
    {B : Type} [MeasurableSpace B] {f : Ω → B} {k : S12.PrimaryInput × (S12.Address → ℕ → Bool) → B} (hk : Measurable k)
    (hf : ∀ᵐ ω ∂x.primary.law, f ω = k (treePart (surfaceInput x ω))) : P1831.Settled x f := by
  have hp : IsProbabilityMeasure (pooledLaw x) := by unfold pooledLaw; infer_instance
  have := hq.markov
  have eL : x.primary.law.map E = inputLaw x := (Measure.map_congr he).symm
  have hpr : IsProbabilityMeasure (inputLaw x) := eL ▸ (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hE1 : Measurable fun p : Ω × Pool => E p.1 := hE.comp measurable_fst
  have e1 : (pooledLaw x).map (fun p => E p.1) = inputLaw x := by
    rw [← eL, show (fun p : Ω × Pool => E p.1) = E ∘ Prod.fst from rfl, ← Measure.map_map hE measurable_fst, pooledLaw, Measure.map_fst_prod]
    simp
  have e2 : (tourLaw x q hE).map (fun w => (E w.1.1,w.2)) = inputLaw x ⊗ₘ q := by
    rw [← e1]; exact map_draw (pooledLaw x) hE1 q
  have hM : IsProbabilityMeasure (tourLaw x q hE) := by unfold tourLaw; infer_instance
  -- one Borel function of the limit history
  obtain ⟨S, hS, hS'⟩ := hr _ q hpr hs hq
  have hΦ : Measurable fun w : (Ω × Pool) × Data => (E w.1.1,w.1.2,w.2) :=
    (hE1.comp measurable_fst).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hΨ : Measurable fun w : (Ω × Pool) × Data => (E w.1.1,w.2) := (hE1.comp measurable_fst).prodMk measurable_snd
  obtain ⟨S₀, a1, a2, a3⟩ := P465.exists_core hS
  have hgood : ∀ᵐ a ∂(tourLaw x q hE).map (fun w => (E w.1.1,w.1.2,w.2)), (a.1,a.2.2) ∈ S₀ := by
    refine (ae_map_iff hΦ.aemeasurable (a1.preimage (measurable_fst.prodMk measurable_snd.snd))).2 ?_
    rw [← e2] at a2
    exact ae_of_ae_map hΨ.aemeasurable a2
  obtain ⟨L', hL', hLe⟩ := hL
  obtain ⟨S₁, b1, b2, b3⟩ := P465.exists_core (hgood.and hLe)
  have hgr : MeasurableSet {c : (Input × Pool × Data) × P1831.History | c.1 ∈ S₁ ∧ c.2 = L' c.1} :=
    (b1.preimage measurable_fst).inter (measurableSet_eq_fun measurable_snd (hL'.comp measurable_fst))
  obtain ⟨F, hF, hF'⟩ := borel_reading hgr (f := fun a : Input × Pool × Data => treePart a.1) (treePart_measurable.comp measurable_fst) (by
    rintro a a' h ⟨h1, h2⟩ ⟨h3, h4⟩
    obtain ⟨c1, c2⟩ := b3 _ h1
    obtain ⟨c3, c4⟩ := b3 _ h3
    have h5 : L' a = L' a' := h2.symm.trans h4
    exact hS' _ (a3 _ c1) _ (a3 _ c3) a.2.1 a'.2.1 (c2.trans (h5.trans c4.symm)))
  have hread : ∀ᵐ w ∂tourLaw x q hE, treePart (E w.1.1) = F (limitHistory (E w.1.1) w.1.2 w.2.2) := by
    filter_upwards [ae_of_ae_map hΦ.aemeasurable b2] with w hw
    have h1 := hF' _ _ (show (((E w.1.1,w.1.2,w.2) : Input × Pool × Data),L' (E w.1.1,w.1.2,w.2)) ∈
      {c : (Input × Pool × Data) × P1831.History | c.1 ∈ S₁ ∧ c.2 = L' c.1} from ⟨hw, rfl⟩)
    have h2 := (b3 _ hw).2
    rw [h1, ← h2]
  -- the limit as a variable of the sample and the extra seeds
  obtain ⟨H, hH, hH'⟩ := hl.descend
  have hHm : AEMeasurable H (pooledLaw x) := by
    obtain ⟨s, -, hs⟩ := hH id strictMono_id
    exact aemeasurable_of_tendsto_metrizable_ae atTop (fun j => hm _) hs
  refine settled_of_read hm hHm hH (hk.comp hF) ?_
  have h1 : ∀ᵐ w ∂tourLaw x q hE, treePart (E w.1.1) = F (H w.1) := by
    filter_upwards [hread, hH'] with w a b
    rw [a, b]
  have h2 : ∀ᵐ p ∂pooledLaw x, treePart (E p.1) = F (H p) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with p hp
    exact hp.exists.choose_spec
  have h3 : ∀ᵐ p ∂pooledLaw x, surfaceInput x p.1 = E p.1 := Measure.quasiMeasurePreserving_fst.ae he
  filter_upwards [h2, h3, Measure.quasiMeasurePreserving_fst.ae hf] with p a b c
  rw [c, b, a]; rfl

end CriticalFK.P1832
