import CriticalFK.P131Finite
import CriticalFK.P206Coding
import CriticalFK.P227Transfer
import CriticalFK.P226Random
import MoT.S26TR11T

/-! P227: the base of a comparison is a standard Borel space. So one may condition on the chart and the datum of one caller:
what holds for almost every Gaussian field in each fixed chart holds for the caller. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

theorem quantum_standard : StandardBorelSpace QuantumChart := by
  have : CompactSpace S07.ClosedDisk := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : PolishSpace C(S07.ClosedDisk, Sph) := LQGMetric.polishSpace_continuousMap _ _
  have h : Measurable fun q : QuantumChart => (q.disk, q.chart) := comap_measurable _
  exact P206.standardBorel_retract (decode := fun p : S04.DiskState × C(S07.ClosedDisk, Sph) => (⟨p.1, p.2⟩ : QuantumChart)) h
    (measurable_comap_iff.2 measurable_id) fun _ => rfl

theorem base_standard : StandardBorelSpace ComparisonBase := by
  have := quantum_standard
  have := P206.auxiliary_standardBorel
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have h : Measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum) := comap_measurable _
  exact P206.standardBorel_retract (decode := fun p : ExtensionArray × (ℕ → PlaneField) × (ℕ → ℕ) × (ℕ → ℕ → QuantumChart) =>
    (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : ComparisonBase)) h (measurable_comap_iff.2 measurable_id) fun _ => rfl

/-- **Conditioning on `x`.** The event `A` is measurable; the relation `R` need not be. -/
theorem cond_ae {Ω X F : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace F] {M : Measure Ω} [IsFiniteMeasure M] {x : Ω → X} (hx : Measurable x) {k : Ω → F} (hk : Measurable k)
    [MeasurableSpace.CountableOrCountablyGenerated X F] {G : Kernel X F} [IsFiniteKernel G]
    (hac : M.map (fun ω => (x ω, k ω)) ≪ (M.map x) ⊗ₘ G) {R : Ω → Prop} (hR : ∀ᵐ ω ∂M, R ω) {A : Set Ω} (hA : MeasurableSet A)
    (h : ∀ x₀, ∀ᵐ k₀ ∂G x₀, ∀ ω, R ω → x ω = x₀ → k ω = k₀ → ω ∈ A) : ∀ᵐ ω ∂M, ω ∈ A := by
  let κ := condDistrib id x M
  have hj : (M.map x) ⊗ₘ κ = M.map fun ω => (x ω, ω) := compProd_map_condDistrib hx.aemeasurable measurable_id.aemeasurable
  have hm : Measurable fun ω => (x ω, ω) := hx.prodMk measurable_id
  -- the relation and the value of `x`
  have h1 : ∀ᵐ p ∂(M.map x) ⊗ₘ κ, R p.2 ∧ x p.2 = p.1 := by
    rw [hj]
    obtain ⟨N, hN, mN, N0⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
    have mS : MeasurableSet ({p : X × Ω | p.2 ∉ N} ∩ {p | x p.2 = p.1}) :=
      (measurable_snd mN).compl.inter (measurableSet_eq_fun (hx.comp measurable_snd) measurable_fst)
    have h2 : ∀ᵐ p ∂M.map fun ω => (x ω, ω), p ∈ {p : X × Ω | p.2 ∉ N} ∩ {p | x p.2 = p.1} :=
      (ae_map_iff hm.aemeasurable mS).2 ((measure_eq_zero_iff_ae_notMem.1 N0).mono fun ω h => ⟨h, rfl⟩)
    exact h2.mono fun p hp => ⟨by_contra fun hn => hp.1 (hN hn), hp.2⟩
  have h1' := Measure.ae_ae_of_ae_compProd h1
  -- the field given `x`
  have h2 : (M.map x) ⊗ₘ (κ.map k) = M.map fun ω => (x ω, k ω) := by
    rw [Measure.compProd_map hk, hj, Measure.map_map (measurable_id.prodMap hk) hm]; rfl
  rw [← h2] at hac
  have h3 := Measure.AbsolutelyContinuous.kernel_of_compProd hac
  have h4 : ∀ᵐ x₀ ∂M.map x, ∀ᵐ ω ∂κ x₀, ω ∈ A := by
    filter_upwards [h1', h3] with x₀ a1 a2
    have a3 := a2.ae_le (h x₀)
    rw [Kernel.map_apply _ hk] at a3
    filter_upwards [a1, ae_of_ae_map hk.aemeasurable a3] with ω b1 b2
    exact b2 ω b1.1 b1.2 rfl
  have h5 : ∀ᵐ p ∂(M.map x) ⊗ₘ κ, p.2 ∈ A := (Measure.ae_compProd_iff (measurable_snd hA)).2 h4
  rw [hj] at h5
  exact ae_of_ae_map hm.aemeasurable h5

/-- The free fields on the disk with a random constant mean. -/
def freshKernel {X : Type} [MeasurableSpace X] (c : X → ℝ) (hc : Measurable c) : Kernel X (Fld dWin) where
  toFun x := gffLaw dWin fun _ => c x
  measurable' := by
    have : IsProbabilityMeasure (gffLaw dWin fun _ => (0 : ℝ)) :=
      N25_2.isProbabilityMeasure_gffLaw P226.adm_disk' (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hm : Measurable fun p : X × Fld dWin => shift p.2 (c p.1) :=
      N25_2.measurable_shiftMap.comp (measurable_snd.prodMk (hc.comp measurable_fst))
    have he : (fun x => gffLaw dWin (fun _ => c x) B) =
        fun x => gffLaw dWin (fun _ => 0) (Prod.mk x ⁻¹' ((fun p : X × Fld dWin => shift p.2 (c p.1)) ⁻¹' B)) := by
      funext x
      have e : (gffLaw dWin fun _ => c x) = (gffLaw dWin fun _ => 0).map fun h => shift h (c x) := by
        rw [N29_8Prop.gffLaw_shift P226.greenian_disk continuousOn_const]; simp
      rw [e, Measure.map_apply (P226.measurable_shift' _) hB]; rfl
    rw [he]
    exact measurable_measure_prodMk_left (hm hB)

instance {X : Type} [MeasurableSpace X] (c : X → ℝ) (hc : Measurable c) : IsMarkovKernel (freshKernel c hc) :=
  ⟨fun x => N25_2.isProbabilityMeasure_gffLaw P226.adm_disk' (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)⟩

theorem fresh_bind {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν] (c : X → ℝ) (hc : Measurable c) :
    (ν.bind fun x => (gffLaw dWin fun _ => c x).map fun z => (x, z)) = ν ⊗ₘ freshKernel c hc := by
  have hm : Measurable fun x => (gffLaw dWin fun _ => c x).map fun z => (x, z) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun x => ((gffLaw dWin fun _ => c x).map fun z => (x, z)) B) = fun x => freshKernel c hc x (Prod.mk x ⁻¹' B) := by
      funext x; rw [Measure.map_apply measurable_prodMk_left hB]; rfl
    rw [e]; exact Kernel.measurable_kernel_prodMk_left hB
  refine Measure.ext fun B hB => ?_
  rw [Measure.bind_apply hB hm.aemeasurable, Measure.compProd_apply hB]
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply measurable_prodMk_left hB]; rfl

/-- **One caller.** What holds for almost every Gaussian field in each fixed chart with each fixed datum holds for the
caller; the event has to be measurable, up to a null set. -/
theorem caller_ae {d : DepthReader} {P : Measure ComparisonBase} [IsProbabilityMeasure P] {s n : ℕ}
    (hP : CallerBirthMarginal d P s n) (hpres : ∀ᵐ b ∂P.restrict {b | Present d b s n}, Present d b s n)
    {R : ComparisonBase → Prop} (hR : ∀ᵐ b ∂P, Present d b s n → R b)
    {A : ℝ → Fld dWin → Set ComparisonBase} (hA : MeasurableSet {p : (ℝ × Fld dWin) × ComparisonBase | p.2 ∈ A p.1.1 p.1.2})
    (h : ∀ (c : ℝ) (q : QuantumChart), ∀ᵐ k ∂gffLaw dWin (fun _ => c), ∀ b, R b → Present d b s n → b.quantum s n = q →
      (callerMetadata d b s n).2 = c → unitScalar d b s n = k → b ∈ A c k) :
    ∀ᵐ b ∂P, Present d b s n → b ∈ A (callerMetadata d b s n).2 (unitScalar d b s n) := by
  obtain ⟨hm, hu, -, hac⟩ := hP
  set M := P.restrict {b | Present d b s n} with hM
  have := base_standard
  have := quantum_standard
  have : Nonempty ComparisonBase := P.nonempty_of_neZero
  have hq := measurable_quantum s n
  let x : ComparisonBase → CallerMetadata × QuantumChart := fun b => (hm.mk _ b, b.quantum s n)
  have hx : Measurable x := hm.measurable_mk.prodMk hq
  let k := hu.mk
  have hk : Measurable k := hu.measurable_mk
  have mc : Measurable fun x : CallerMetadata × QuantumChart => x.1.2 := measurable_fst.snd
  rw [fresh_bind _ _ mc] at hac
  have e1 : M.map (fun b => ((callerMetadata d b s n, b.quantum s n), unitScalar d b s n)) = M.map fun b => (x b, k b) :=
    Measure.map_congr (by filter_upwards [hm.ae_eq_mk, hu.ae_eq_mk] with b h1 h2; simp only [x, k, h1, h2])
  have e2 : M.map (fun b => (callerMetadata d b s n, b.quantum s n)) = M.map x :=
    Measure.map_congr (by filter_upwards [hm.ae_eq_mk] with b h1; simp only [x, h1])
  rw [e1, e2] at hac
  apply ae_imp_of_ae_restrict
  have h3 := cond_ae hx hk hac (R := fun b => (Present d b s n ∧ R b) ∧ callerMetadata d b s n = hm.mk _ b ∧ unitScalar d b s n = k b)
    (A := {b | b ∈ A (hm.mk _ b).2 (k b)}) (by
      filter_upwards [hpres, ae_restrict_of_ae hR, hm.ae_eq_mk, hu.ae_eq_mk] with b a1 a2 a3 a4 using ⟨⟨a1, a2 a1⟩, a3, a4⟩)
    (((hm.measurable_mk.snd.prodMk hk).prodMk measurable_id) hA) fun x₀ => by
      filter_upwards [h x₀.1.2 x₀.2] with k₀ hk₀ b hb hxb hkb
      subst hxb
      have := hk₀ b hb.1.2 hb.1.1 rfl (by rw [hb.2.1]) (hb.2.2.trans hkb)
      show b ∈ A _ _
      rw [hkb]; exact this
  filter_upwards [h3, hm.ae_eq_mk, hu.ae_eq_mk] with b a1 a2 a3
  rw [a2, a3]; exact a1

end CriticalFK.P227
#print axioms CriticalFK.P227.caller_ae
