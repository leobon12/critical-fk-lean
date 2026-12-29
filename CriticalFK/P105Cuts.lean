import CriticalFK.P105Norm
import CriticalFK.P100CutPoisson
import CriticalFK.P101DiskLaw
import CriticalFK.P131Finite
import CriticalFK.S05Statements1

/-! P105: the law of the normal form of the cuts, from the Laplace identity of the half-plane statement. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05

open MoT.Anc6 (ofStrip toStrip)

variable {γ : ℝ}

/-- A disk whose measures are read from its field, with a good field and a mark on the circle. -/
def Nice (h : S04.Subcritical γ) (d : S05.D) : Prop := d.1 = S04.diskState γ d.1.1 ∧ FineD h d ∧ ‖d.2‖ = 1

theorem Nice.same {h : S04.Subcritical γ} {d : S05.D} (hd : Nice h d) {F : S05.D → ℝ≥0∞} (hF : RootInvariant γ F) :
    F d = F (nf γ d) := nf_same h hd.1 (fineSet_fine h hd.2.1) hd.2.2 hF

theorem Nice.good {h : S04.Subcritical γ} {d : S05.D} (hd : Nice h d) : P104.GoodD (dbl d) :=
  good_dbl h hd.1 (fineSet_fine h hd.2.1) hd.2.2

theorem meas_Nice (h : S04.Subcritical γ) : MeasurableSet {d : S05.D | Nice h d} := by
  refine MeasurableSet.inter ?_ ((meas_FineD h).inter (measurableSet_eq_fun measurable_snd.norm measurable_const))
  have h1 : Measurable fun d : S05.D => S04.diskState γ d.1.1 := (P91.measurable_diskState h.2.ne).comp measurable_fst.fst
  have e : {d : S05.D | d.1 = S04.diskState γ d.1.1} = {d : S05.D | d.1.2 = (S04.diskState γ d.1.1).2} := by
    ext d
    exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
  show MeasurableSet {d : S05.D | d.1 = S04.diskState γ d.1.1}
  rw [e]
  exact measurableSet_eq_fun measurable_fst.snd h1.snd

/-- Almost every disk of the kernel is nice. -/
theorem K_nice (h : S04.Subcritical γ) {l : ℝ} (hl : 0 < l) : ∀ᵐ d ∂K γ l, Nice h d := by
  have H := P91.diskLaw_good h hl
  have h1 : ∀ᵐ d ∂S04.diskLaw γ l, d = S04.diskState γ d.1 ∧ ofStrip γ d.1 ∈ fineSet h := by
    have hm : MeasurableSet {d : S04.DiskState | d = S04.diskState γ d.1 ∧ ofStrip γ d.1 ∈ fineSet h} := by
      have := (meas_Nice h).preimage (show Measurable fun d : S04.DiskState => ((d, 1) : S05.D) from measurable_id.prodMk measurable_const)
      convert this using 1
      ext d
      simp [Nice, FineD]
    exact (ae_map_iff (P91.measurable_sample h l).aemeasurable hm).2 ((fineSet_ae h l).mono fun ω hω => ⟨rfl, hω⟩)
  have h2 : ∀ᵐ p ∂S04.sampledRootLaw γ l, (p.1 = S04.diskState γ p.1.1 ∧ ofStrip γ p.1.1 ∈ fineSet h) ∧ p.2 ∈ S04.boundaryCircle := by
    rw [P91.sampled_eq]
    refine P91.ae_graph _ ?_ ((h1.and H).mono fun d hd => ?_)
    · have := meas_Nice h
      convert this using 1
      ext d
      exact and_assoc
    · filter_upwards [P91.lengthProbability_circle hd.2] with z hz
      exact ⟨hd.1, hz⟩
  exact h2.mono fun d hd => ⟨hd.1.1, hd.1.2, hd.2⟩

theorem K_one (h : S04.Subcritical γ) {l : ℝ} (hl : 0 < l) : IsProbabilityMeasure (K γ l) :=
  have := P91.diskLaw_prob h l
  P91.sampled_prob hl (P91.diskLaw_good h hl)

/-- The normal form of an atom. -/
def nu (γ : ℝ) (a : CutAtom) : CutAtom := (a.1, a.2.1, a.2.2.1, a.2.2.2.1, nf γ a.2.2.2.2)

theorem meas_nu (h : γ ≠ 2) : Measurable (nu γ) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
    (measurable_snd.snd.snd.fst.prodMk ((meas_nf h).comp measurable_snd.snd.snd.snd))))

/-- A list of nice atoms and the list of the normal forms are not distinguished. -/
theorem same_points (h : S04.Subcritical γ) {r : ℕ → Option CutAtom} (hr : ∀ n a, r n = some a → Nice h a.2.2.2.2) :
    SameCutObservations γ (pointMeasure r) ((pointMeasure r).map (nu γ)) := by
  intro f hf hi
  rw [lintegral_map hf (meas_nu h.2.ne), S04C2B.lintegral_pointMeasure r hf]
  refine Eq.trans ?_ (S04C2B.lintegral_pointMeasure r (hf.comp (meas_nu h.2.ne))).symm
  refine tsum_congr fun n => ?_
  cases hn : r n with
  | none => rfl
  | some a => exact (hr n a hn).same (hi a.1 a.2.1 a.2.2.1 a.2.2.2.1)

/-- The list of the observed cuts. -/
def cutList (e : E) (t : ℝ≥0) (n : ℕ) : Option CutAtom :=
  (e.offspring n).bind fun c => if c.time ≤ t then some (cutAtom c) else none

theorem observed_eq (e : E) (t : ℝ≥0) : observedCuts e t = pointMeasure (cutList e t) := by
  unfold observedCuts pointMeasure cutList
  congr 1
  funext n
  cases e.offspring n with
  | none => rfl
  | some c =>
    simp only [Option.elim_some, Option.bind_some]
    split_ifs <;> rfl

theorem expMinus_eq : expMinus = POIA.nexp := rfl

/-! ### The Poisson side -/

theorem sigmaFinite_cuts (hγ : S05.Subcritical γ) (t : ℝ≥0) : SigmaFinite ((allCutIntensity γ).restrict {a | a.1 ≤ t}) := by
  have h := P101.sub_iff.1 hγ
  have hK : Measurable (K γ) := P101.measurable_K (Or.inl h)
  have := P100.tag_sigmaFinite hγ false
  have := P100.tag_sigmaFinite hγ true
  have hM : ((allCutIntensity γ).restrict {a | a.1 ≤ t}).map P100.forget =
      ((P102.intensity γ).map (P100.tag false) + (P102.intensity γ).map (P100.tag true)).restrict (P100.early t) := by
    rw [← P100.forget_intensity hK fun l hl => K_one h hl, Measure.restrict_map P100.measurable_forget (P100.measurableSet_early t)]
    rfl
  have : SigmaFinite (((allCutIntensity γ).restrict {a | a.1 ≤ t}).map P100.forget) := by rw [hM]; infer_instance
  exact SigmaFinite.of_map _ P100.measurable_forget.aemeasurable this

theorem poisson_eq (hγ : S05.Subcritical γ) (t : ℝ≥0) : haveI := sigmaFinite_cuts hγ t
    poissonCuts γ t = (poissonSeq ((allCutIntensity γ).restrict {a | a.1 ≤ t})).map pointMeasure := by
  have := sigmaFinite_cuts hγ t
  unfold poissonCuts
  exact dite_eq_left (inferInstance : SFinite ((allCutIntensity γ).restrict {a : CutAtom | a.1 ≤ t}))

theorem poisson_prob (hγ : S05.Subcritical γ) (t : ℝ≥0) : IsProbabilityMeasure (poissonCuts γ t) := by
  have := sigmaFinite_cuts hγ t
  rw [poisson_eq hγ t]
  exact (Measure.isProbabilityMeasure_map_iff S04C2B.measurable_pointMeasure.aemeasurable).2 inferInstance

theorem lintegral_family (i p : Bool) {f : CutAtom → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂(markedIntensity γ (K γ) p).map (fun a => ((a.1, i, p, a.2.1, a.2.2) : CutAtom)) =
      ∫⁻ a, f (a.1, i, p, a.2.1, a.2.2) ∂markedIntensity γ (K γ) p :=
  lintegral_map hf (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd))))

theorem ae_bind_of {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {k : X → Measure Y} (hk : AEMeasurable k m)
    {p : Y → Prop} (hp : MeasurableSet {y | p y}) (h : ∀ᵐ x ∂m, ∀ᵐ y ∂k x, p y) : ∀ᵐ y ∂m.bind k, p y := by
  rw [ae_iff]
  show m.bind k {y | p y}ᶜ = 0
  rw [Measure.bind_apply hp.compl hk]
  exact lintegral_eq_zero_of_ae_eq_zero (h.mono fun x hx => ae_iff.1 hx)

theorem marked_nice (h : S04.Subcritical γ) (p : Bool) : ∀ᵐ a ∂markedIntensity γ (K γ) p, Nice h a.2.2 := by
  have hK : Measurable (K γ) := P101.measurable_K (Or.inl h)
  have hm : MeasurableSet {a : ℝ × ℝ × S05.D | Nice h a.2.2} := (meas_Nice h).preimage measurable_snd.snd
  have := P100.posKernel_finite hK fun l hl => K_one h hl
  unfold markedIntensity
  rw [P100.marked_bind hK (fun l hl => K_one h hl) p]
  refine (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun s => ?_)
  refine ae_bind_of (Kernel.measurable _).aemeasurable ((meas_Nice h).preimage measurable_snd) ?_
  filter_upwards [P100.ae_size_pos γ p] with l hl
  have e : P100.posKernel hK l = K γ l := ite_eq_left hl
  have := K_one h hl
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, e]
  exact (ae_map_iff measurable_prodMk_left.aemeasurable ((meas_Nice h).preimage measurable_snd)).2 (K_nice h hl)

theorem all_nice (h : S04.Subcritical γ) : ∀ᵐ a ∂allCutIntensity γ, Nice h a.2.2.2.2 := by
  have hm : MeasurableSet {a : CutAtom | Nice h a.2.2.2.2} := (meas_Nice h).preimage measurable_snd.snd.snd.snd
  rw [ae_iff]
  show allCutIntensity γ {a : CutAtom | Nice h a.2.2.2.2}ᶜ = 0
  unfold allCutIntensity
  simp only [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => ?_
  rw [Measure.map_apply (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd)))) hm.compl]
  exact ae_iff.1 (marked_nice h p)

/-- Almost every configuration of the Poisson side is not distinguished from its normal form. -/
theorem poisson_same (hγ : S05.Subcritical γ) (t : ℝ≥0) :
    ∀ᵐ r ∂haveI := sigmaFinite_cuts hγ t; poissonSeq ((allCutIntensity γ).restrict {a | a.1 ≤ t}),
      SameCutObservations γ (pointMeasure r) ((pointMeasure r).map (nu γ)) := by
  have := sigmaFinite_cuts hγ t
  filter_upwards [S04J0.ae_points _ (ae_restrict_of_ae (s := {a : CutAtom | a.1 ≤ t}) (all_nice (P101.sub_iff.1 hγ)))] with r hr
  exact same_points _ hr

end CriticalFK.P105
