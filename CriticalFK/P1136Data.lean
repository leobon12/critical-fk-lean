import CriticalFK.P1098Interfaces
import CriticalFK.P1136Core
import CriticalFK.P1136Glue

/-! P1136: data of the step record made total on a good event, and the
attached ordinary carrier. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal
namespace CriticalFK.P1136
open P1020 P1098 S10

/-- A carrier read with a smaller record. -/
def Cop (Ω : Type) (_ : MeasurableSpace Ω) : Type := Ω

instance (Ω : Type) (𝒜 : MeasurableSpace Ω) : MeasurableSpace (Cop Ω 𝒜) := 𝒜

variable {D : DiskSample}

/-- A point of the sample read with the completed record. -/
def cop (S : StepRecord D) (ω : D.Ω) : Cop D.Ω (compl S.record D.P) := ω

theorem measurable_cop (S : StepRecord D) : Measurable (cop S) := by
  intro s hs
  exact (compl_le : compl S.record D.P ≤ D.mΩ) s hs

/-- The step data on a good event of the completed record; off the event an
ordinary chart of the whole disk. -/
structure Tot (S : StepRecord D) where
  G0 : Set D.Ω
  sub_G : G0 ⊆ S.G
  meas : MeasurableSet[compl S.record D.P] G0
  null : D.P (S.G \ G0) = 0
  W : Cop D.Ω (compl S.record D.P) → Window
  f : Cop D.Ω (compl S.record D.P) → ℂ → ℂ
  g : Cop D.Ω (compl S.record D.P) → Fld D.U
  hW : Measurable W
  hf : ∀ z, Measurable fun x => f x z
  hg : Measurable g
  sub : ∀ x, W x ≤ D.U
  conf : ∀ x, IsConformalBijection (f x) (points hWin) (points (W x))
  eqW : ∀ x : D.Ω, x ∈ G0 → W (cop S x) = S.W x
  eqf : ∀ x : D.Ω, x ∈ G0 → f (cop S x) = S.chart x
  eqg : ∀ x : D.Ω, x ∈ G0 → g (cop S x) = S.g x
  mean : ∀ ω ∈ G0, Harmonic (points (S.W ω)) (S.v ω) ∧
    ∀ φ : Test D.U, tsupport φ ⊆ points (S.W ω) → S.g ω φ = ∫ z, S.v ω z * φ z
  shift : ∀ ω ∈ G0, ∀ z ∈ H, 0 ≤ S.excess ω z ∧
      S.σ * (S.v ω (S.chart ω z) - D.c) = P25.two 0 (2 * heightGap) z + S.excess ω z
  endpoint : ∀ ω ∈ G0, ∀ N : Set ℂ, IsOpen N → N ⊆ H →
      {z : ℂ | z.im = 0 ∧ 0 < z.re} ⊆ closure N →
      (closure (pt '' (S.chart ω '' N)) ∩ frontier (onSphere D.U)).Nonempty

theorem tot (S : StepRecord D) : Nonempty (Tot S) := by
  obtain ⟨φ₀, hφ₀⟩ := P25.exists_chart D.bounded
  have hae : ∀ᵐ ω ∂D.P, ω ∈ S.G → S.W ω ≤ D.U ∧
      IsConformalBijection (S.chart ω) (points hWin) (points (S.W ω)) ∧
      (Harmonic (points (S.W ω)) (S.v ω) ∧
        ∀ φ : Test D.U, tsupport φ ⊆ points (S.W ω) → S.g ω φ = ∫ z, S.v ω z * φ z) ∧
      (∀ z ∈ H, 0 ≤ S.excess ω z ∧
        S.σ * (S.v ω (S.chart ω z) - D.c) = P25.two 0 (2 * heightGap) z + S.excess ω z) ∧
      ∀ N : Set ℂ, IsOpen N → N ⊆ H → {z : ℂ | z.im = 0 ∧ 0 < z.re} ⊆ closure N →
        (closure (pt '' (S.chart ω '' N)) ∩ frontier (onSphere D.U)).Nonempty := by
    filter_upwards [S.full.sub, S.conformal, S.mean, S.shift, S.endpoint] with ω h1 h2 h3 h4 h5 h
    exact ⟨h1 h, h2 h, h3 h, (h4 h).2, h5 h⟩
  rw [ae_iff] at hae
  set B := {ω | ¬ (ω ∈ S.G → _)} with hB
  let Z := toMeasurable D.P B
  have hZ : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : D.P Z = 0 := (measure_toMeasurable B).trans hae
  have hgood := fun (ω : D.Ω) (h : ω ∈ S.G \ Z) =>
    (not_not.1 fun hn => h.2 (subset_toMeasurable D.P B hn) : ω ∈ S.G → _) h.1
  have hG0 : MeasurableSet[compl S.record D.P] (S.G \ Z) :=
    compl_sdiff S.full.le S.full.success hZ hZ0
  have hle : S.record ≤ compl S.record D.P := le_compl S.full.le
  have hG1 : MeasurableSet {x : Cop D.Ω (compl S.record D.P) | x ∈ S.G \ Z} := hG0
  refine ⟨{
    G0 := S.G \ Z
    sub_G := sdiff_subset
    meas := hG0
    null := measure_mono_null (fun ω h => not_not.1 fun hn => h.2 ⟨h.1, hn⟩) hZ0
    W := fun x => if x ∈ S.G \ Z then S.W x else D.U
    f := fun x => if x ∈ S.G \ Z then S.chart x else φ₀
    g := fun x => if x ∈ S.G \ Z then S.g x else 0
    hW := Measurable.ite hG1 (S.full.om.mono hle le_rfl) measurable_const
    hf := fun z => (measurable_pi_apply z).comp
      (Measurable.ite hG1 (S.measurable_chart.mono hle le_rfl) measurable_const)
    hg := Measurable.ite hG1 (S.full.gm.mono hle le_rfl) measurable_const
    sub := fun x => ?_
    conf := fun x => ?_
    eqW := fun x h => ite_eq_left h
    eqf := fun x h => ite_eq_left h
    eqg := fun x h => ite_eq_left h
    mean := fun ω h => (hgood ω h).2.2.1
    shift := fun ω h => (hgood ω h).2.2.2.1
    endpoint := fun ω h => (hgood ω h).2.2.2.2 }⟩
  · by_cases h : x ∈ S.G \ Z
    · simp only [ite_eq_left h]; exact (hgood x h).1
    · simp only [ite_eq_right h]; exact le_rfl
  · by_cases h : x ∈ S.G \ Z
    · simp only [ite_eq_left h]; exact (hgood x h).2.1
    · simp only [ite_eq_right h]; exact hφ₀

/-- The new record as a map. -/
def rec (S : StepRecord D) (C : OrdinarySide) (z : D.Ω × C.Ω) :
    Cop D.Ω (compl S.record D.P) × (Window × HField) := (cop S z.1, (C.W z.2, C.g z.2))

theorem sq_one {S : StepRecord D} : S.σ ^ 2 = 1 := by
  rcases S.sign with h | h <;> rw [h] <;> norm_num

instance (C : OrdinarySide) : Nonempty C.Ω := nonempty_of_isProbabilityMeasure C.P

theorem two_loc : LocallyIntegrableOn (P25.two 0 (2 * heightGap)) (points hWin) :=
  (P25.continuousOn_two 0 (2 * heightGap)).locallyIntegrableOn hWin.isOpen.measurableSet

/-- The normalized field of the step record. -/
def fld (S : StepRecord D) (T : Tot S) (ω : D.Ω) : HField :=
  nrm D.U (T.conf (cop S ω)) (T.g (cop S ω)) S.σ (P25.two 0 (2 * heightGap)) (D.h ω)

theorem tot_hf (S : StepRecord D) (T : Tot S) : ∀ z ∈ H, Measurable fun x => T.f x z := fun z _ => T.hf z

theorem measurable_pair (S : StepRecord D) : Measurable fun ω : D.Ω => (cop S ω, D.h ω) := (measurable_cop S).prodMk D.measurable_h

theorem measurable_nrm_tot (S : StepRecord D) (T : Tot S) : Measurable fun p : Cop D.Ω (compl S.record D.P) × Fld D.U =>
    nrm D.U (T.conf p.1) (T.g p.1) S.σ (P25.two 0 (2 * heightGap)) p.2 :=
  measurable_nrm T.conf (tot_hf S T) T.hW T.sub T.hg S.σ two_loc

theorem fld_eq (S : StepRecord D) (T : Tot S) : fld S T = (fun p : Cop D.Ω (compl S.record D.P) × Fld D.U =>
    nrm D.U (T.conf p.1) (T.g p.1) S.σ (P25.two 0 (2 * heightGap)) p.2) ∘ fun ω => (cop S ω, D.h ω) := rfl

theorem measurable_fld (S : StepRecord D) (T : Tot S) : Measurable (fld S T) := by
  rw [fld_eq]; exact (measurable_nrm_tot S T).comp (measurable_pair S)

/-- The ordinary carrier given its field, read at the normalized field. -/
def att (C : OrdinarySide) (S : StepRecord D) (T : Tot S) : Kernel D.Ω C.Ω :=
  (condDistrib id C.h C.P).comap (fld S T) (measurable_fld S T)

instance (C : OrdinarySide) (S : StepRecord D) (T : Tot S) : IsMarkovKernel (att C S T) := by
  unfold att; infer_instance

theorem tot_cond (S : StepRecord D) (T : Tot S) (B : Set (Cop D.Ω (compl S.record D.P)))
    (hB : MeasurableSet B) (φ : Test D.U) :
    (∫ ω in cop S ⁻¹' B, cis (D.h ω φ)
        ∂(D.P.restrict T.G0)) =
      ∫ ω in cop S ⁻¹' B,
        charGaussian (T.g (cop S ω) φ) (greenCov (points (T.W (cop S ω))) φ φ) ∂(D.P.restrict T.G0) := by
  rw [Measure.restrict_restrict (measurable_cop S hB)]
  have hE : MeasurableSet[compl S.record D.P]
      (cop S ⁻¹' B ∩ T.G0) :=
    @MeasurableSet.inter _ (compl S.record D.P) _ _ hB T.meas
  rw [compl_cond S.full hE (inter_subset_right.trans T.sub_G) φ]
  refine setIntegral_congr_fun (compl_le _ hE) fun ω hω => ?_
  simp only [T.eqg ω hω.2, T.eqW ω hω.2]

/-- The composition theorem on the good event. -/
theorem attached_restrict (C : OrdinarySide) (S : StepRecord D) (T : Tot S) :
    ∃ M : Cop D.Ω (compl S.record D.P) × (Window × HField) → Fld D.U, Measurable M ∧
      (∀ B, MeasurableSet B → ∀ φ : Test D.U,
        (∫ z in rec S C ⁻¹' B, cis (D.h z.1 φ) ∂((D.P.restrict T.G0) ⊗ₘ att C S T)) =
        ∫ z in rec S C ⁻¹' B, charGaussian (M (rec S C z) φ)
            (greenCov (points (img (T.f (cop S z.1)) (C.W z.2))) φ φ)
          ∂((D.P.restrict T.G0) ⊗ₘ att C S T)) ∧
      (∀ᵐ z ∂((D.P.restrict T.G0) ⊗ₘ att C S T), ∀ ψ : HTest,
        M (rec S C z) (up D.U (T.conf (cop S z.1)) ψ) = T.g (cop S z.1) (up D.U (T.conf (cop S z.1)) ψ) +
          S.σ * (C.g z.2 ψ - ∫ w, P25.two 0 (2 * heightGap) w * ψ w)) ∧
      ∀ p : C.Ω → Prop, (∀ᵐ ω ∂C.P, p ω) →
        ∀ᵐ z ∂((D.P.restrict T.G0) ⊗ₘ att C S T), p z.2 :=
  core (P := D.P.restrict T.G0) (P' := C.P) (h := D.h)
    (r := cop S) (W := T.W) (f := T.f) (g := T.g)
    (σ := S.σ) (m := P25.two 0 (2 * heightGap)) (h' := C.h) (V := C.W) (g' := C.g)
    D.bounded D.measurable_h (measurable_cop S) T.conf (fun z _ => T.hf z) T.hW T.sub T.hg
    sq_one (tot_cond S T) two_loc C.full.hm C.law_h (C.full.om.mono C.full.le le_rfl)
    (C.full.gm.mono C.full.le le_rfl) C.sub
    (fun _ hB φ => C.full.cond _ ((C.full.om.prodMk C.full.gm) hB) φ)
    (measurable_fld S T) (fun _ => rfl)

/-- The ordinary carrier attached to the step record. -/
theorem attached (C : OrdinarySide) (S : StepRecord D) (T : Tot S) :
    ∃ M : Cop D.Ω (compl S.record D.P) × (Window × HField) → Fld D.U, Measurable M ∧
      (∀ B, MeasurableSet B → ∀ φ : Test D.U,
        (∫ z in rec S C ⁻¹' B, cis (D.h z.1 φ)
          ∂((D.P ⊗ₘ att C S T).restrict (Prod.fst ⁻¹' T.G0))) =
        ∫ z in rec S C ⁻¹' B, charGaussian (M (rec S C z) φ)
            (greenCov (points (img (T.f (cop S z.1)) (C.W z.2))) φ φ)
          ∂((D.P ⊗ₘ att C S T).restrict (Prod.fst ⁻¹' T.G0))) ∧
      (∀ᵐ z ∂(D.P ⊗ₘ att C S T), z.1 ∈ T.G0 → ∀ ψ : HTest,
        M (rec S C z) (up D.U (T.conf (cop S z.1)) ψ) = T.g (cop S z.1) (up D.U (T.conf (cop S z.1)) ψ) +
          S.σ * (C.g z.2 ψ - ∫ w, P25.two 0 (2 * heightGap) w * ψ w)) ∧
      ∀ p : C.Ω → Prop, (∀ᵐ ω ∂C.P, p ω) →
        ∀ᵐ z ∂(D.P ⊗ₘ att C S T), z.1 ∈ T.G0 → p z.2 := by
  have hG : MeasurableSet T.G0 := compl_le _ T.meas
  have hG' : MeasurableSet (Prod.fst ⁻¹' T.G0 : Set (D.Ω × C.Ω)) := measurable_fst hG
  obtain ⟨M, hM, h1, h2, h3⟩ := attached_restrict C S T
  rw [compProd_restrict_base D.P (att C S T) hG] at h1 h2 h3
  exact ⟨M, hM, h1, (ae_restrict_iff' hG').1 h2, fun p hp => (ae_restrict_iff' hG').1 (h3 p hp)⟩

end CriticalFK.P1136
