import CriticalFK.P928Steps

/-! A finite-prefix assembly. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P928
open S07 P474

/-- Read the disk and pulled auxiliary field of an indexed child, and its
inherited constant. Use the universal branch reader for the countable child
selection, P474AuxFields for the pullback, and P38.measurable_cellIndexAt with
the explicit S44.revealedLayer at the jointly read completion time.
Invalid marks and absent children use the stated initial fallback. -/
def Gap1 : Prop := UniversalBranchReader →
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X), IsFiniteMeasure μ →
  ∀ (b : X → BranchSeed) (s : X → LaunchState) (k : X → ℕ) (u : X → ℝ),
    AEMeasurable b μ → (∀ x, Shaped (s x)) →
    AEMeasurable (fun x => stateSeed (s x)) μ →
    AEMeasurable k μ → AEMeasurable u μ →
    AEMeasurable (fun x => stateSeed (childStep (b x) (s x) (k x) (u x))) μ

/-- Read the seed at a history-selected post time. On good marks use
P474TameRemaining.remaining_version and P474AuxFields; the completion-time
version holds simultaneously at every time. Treat invalid marks using empty
geometry and retain the explicit none fallback. No inherited-label or ancestor
reader is needed. -/
def Gap2 : Prop := UniversalBranchReader →
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X), IsFiniteMeasure μ →
  ∀ (b : X → BranchSeed) (s : X → LaunchState) (t : X → ℝ≥0) (u : X → ℝ),
    AEMeasurable b μ → (∀ x, Shaped (s x)) →
    AEMeasurable (fun x => stateSeed (s x)) μ →
    AEMeasurable t μ → AEMeasurable u μ →
    AEMeasurable (fun x => stateSeed (postStep (b x) (s x) (t x) (u x))) μ

/-- Jointly read the chart selected by a child index or post time. Use
P474TameComponents.cutRegions/targetRegion and P474TotalCharts.chart_meas_all,
with the simultaneous completion-time version in P474TameInverse. Compose
with the supplied ancestor version using P928.JointVersion.compose, and keep
identity on the absent-record fallback. No field pullback or inherited-label
reader is needed. -/
def Gap3 : Prop := UniversalBranchReader →
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X), IsFiniteMeasure μ →
  ∀ (b : X → BranchSeed) (s : X → LaunchState),
    (∀ x, Shaped (s x)) → Readable μ s →
    (∀ (k : X → ℕ) (u : X → ℝ), AEMeasurable k μ →
      JointVersion μ (fun x => (childStep (b x) (s x) (k x) (u x)).intoAncestor)) ∧
    (∀ (t : X → ℝ≥0) (u : X → ℝ), AEMeasurable t μ →
      JointVersion μ (fun x => (postStep (b x) (s x) (t x) (u x)).intoAncestor))

theorem readable_step (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (hr : UniversalBranchReader)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {b : X → BranchSeed} (hb : AEMeasurable b μ)
    {F : X → LaunchFamily} (hF : ∀ n, Readable μ (fun x => F x n))
    (hS : ∀ x n, Shaped (F x n))
    {r : X → LaunchSite × ℝ} (hR : AEMeasurable r μ) :
    Readable μ (fun x => step (b x).1 (b x).2.1 (b x).2.2 (F x) (r x)) := by
  let r' := hR.mk r
  have hr' : Measurable r' := hR.measurable_mk
  let C := fun x => siteCode (r' x).1
  have hC : Measurable C := measurable_siteCode.comp hr'.fst
  let s := fun x => F x (C x).2.1
  have hs : Readable μ s := Readable.select hF hC.snd.fst.aemeasurable
  have hshape : ∀ x, Shaped (s x) := fun x => hS x _
  have hchild := h3 hr X μ inferInstance b s hshape hs
  have hroot : Readable μ (fun x => S44.initialLaunch
      (freshMarked (b x).1.1 (r' x).2) (b x).2.1 (b x).2.2) :=
    Readable.initial ((measurable_fresh.comp_aemeasurable
      (hb.fst.fst.prodMk hr'.snd.aemeasurable)).prodMk hb.snd)
  have hsame := readable_same hs hr'.snd.aemeasurable
  have hc : Readable μ (fun x => childStep (b x) (s x) (C x).2.2.1 (r' x).2) :=
    ⟨h1 hr X μ inferInstance b s _ _ hb hshape hs.1
      hC.snd.snd.fst.aemeasurable hr'.snd.aemeasurable,
      hchild.1 _ _ hC.snd.snd.fst.aemeasurable⟩
  have hp : Readable μ (fun x => postStep (b x) (s x) (C x).2.2.2 (r' x).2) :=
    ⟨h2 hr X μ inferInstance b s _ _ hb hshape hs.1
      hC.snd.snd.snd.aemeasurable hr'.snd.aemeasurable,
      hchild.2 _ _ hC.snd.snd.snd.aemeasurable⟩
  have hm := Readable.ite (p := fun x => (C x).1 = 0)
    (measurableSet_eq_fun hC.fst measurable_const) hroot
    (Readable.ite (p := fun x => (C x).1 = 1)
      (measurableSet_eq_fun hC.fst measurable_const) hsame
      (Readable.ite (p := fun x => (C x).1 = 2)
        (measurableSet_eq_fun hC.fst measurable_const) hc hp))
  apply hm.congr
  filter_upwards [hR.ae_eq_mk] with x hx
  rw [hx, step_code]

theorem prefix_readable (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (hr : UniversalBranchReader)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {b : X → BranchSeed} (hb : AEMeasurable b μ)
    {U : X → ℕ → ℝ} (hU : AEMeasurable U μ)
    (R : LaunchProtocol) (hR : ∀ n, Measurable (Function.uncurry (R n))) :
    ∀ n k, Readable μ (fun x =>
      launchPrefix (b x).1 (b x).2.1 (b x).2.2 (U x) R n k) := by
  intro n
  induction n with
  | zero => intro k; exact Readable.initial hb
  | succ n ih =>
    intro k
    by_cases hk : k = n
    · subst k
      have hstate : ∀ k, AEMeasurable (fun x =>
          launchPrefix (b x).1 (b x).2.1 (b x).2.2 (U x) R n k) μ :=
        fun k => (ih k).state hr (fun x => prefix_shaped _ _ _ _ _ _ _)
      have hh := (measurable_history n).comp_aemeasurable
        (aemeasurable_pi_iff.2 hstate)
      have hreq := (hR n).comp_aemeasurable (hh.prodMk (hU.eval n))
      simpa only [launchPrefix, Function.update_self, Function.comp_apply,
        Function.uncurry_def] using
        readable_step h1 h2 h3 hr hb ih
          (fun x k => prefix_shaped _ _ _ _ _ _ _) hreq
    · simpa only [launchPrefix, Function.update_of_ne hk] using ih k

/-- The exact requested conclusion, assembled from three independent readers.
The readers remain obligations, including the reported definition repair. -/
theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P474.Gap2 := by
  intro hr z hz c R hR n k
  have := signed_prob hz c
  exact (prefix_readable h1 h2 h3 hr
    ((measurable_fst.fst.prodMk (measurable_const.prodMk measurable_fst.snd)).aemeasurable)
    measurable_snd.aemeasurable R (fun n => (hR n).1) n k).pair

end CriticalFK.P928
