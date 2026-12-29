import CriticalFK.P474Plan

/-! Measurable versions which agree simultaneously at every chart argument. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P928
open S07 P474

/-- Equality here is equality of whole functions on one full-measure event. -/
def JointVersion {X : Type} [MeasurableSpace X] (μ : Measure X)
    (F : X → ℂ → ℂ) : Prop :=
  ∃ G : X → ℂ → ℂ, Measurable (Function.uncurry G) ∧ F =ᵐ[μ] G

namespace JointVersion
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {F G : X → ℂ → ℂ}

theorem of_measurable (h : Measurable (Function.uncurry F)) : JointVersion μ F :=
  ⟨F, h, Filter.EventuallyEq.rfl⟩

theorem aemeasurable (h : JointVersion μ F) : AEMeasurable F μ := by
  obtain ⟨G, hG, he⟩ := h
  refine (measurable_pi_iff.2 fun z => hG.comp
    (measurable_id.prodMk measurable_const)).aemeasurable.congr he.symm

theorem congr (h : JointVersion μ F) (he : F =ᵐ[μ] G) : JointVersion μ G := by
  obtain ⟨H, hH, heH⟩ := h
  exact ⟨H, hH, he.symm.trans heH⟩

theorem identity : JointVersion μ (fun _ : X => id) :=
  of_measurable measurable_snd

theorem compose (hf : JointVersion μ F) (hg : JointVersion μ G) :
    JointVersion μ (fun x => F x ∘ G x) := by
  obtain ⟨F', hF', heF⟩ := hf
  obtain ⟨G', hG', heG⟩ := hg
  refine ⟨fun x => F' x ∘ G' x,
    hF'.comp (measurable_fst.prodMk hG'), ?_⟩
  filter_upwards [heF, heG] with x hx hy
  rw [hx, hy]

theorem select {F : ℕ → X → ℂ → ℂ} (hF : ∀ n, JointVersion μ (F n))
    {k : X → ℕ} (hk : AEMeasurable k μ) :
    JointVersion μ (fun x => F (k x) x) := by
  choose G hG heG using hF
  have hm : Measurable (fun p : ℕ × (X × ℂ) => G p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right hG
  refine ⟨fun x => G (hk.mk k x) x,
    hm.comp ((hk.measurable_mk.comp measurable_fst).prodMk measurable_id), ?_⟩
  filter_upwards [ae_all_iff.2 heG, hk.ae_eq_mk] with x hx hkx
  rw [← hkx]
  exact hx _

/-- Finite measurable choices preserve a version valid at all arguments. -/
theorem ite {p : X → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (hf : JointVersion μ F) (hg : JointVersion μ G) :
    JointVersion μ (fun x => if p x then F x else G x) := by
  classical
  obtain ⟨F', hF', heF⟩ := hf
  obtain ⟨G', hG', heG⟩ := hg
  refine ⟨fun x => if p x then F' x else G' x, ?_, ?_⟩
  · have hm : Measurable (fun q : X × ℂ =>
        if p q.1 then F' q.1 q.2 else G' q.1 q.2) :=
      Measurable.ite (hp.preimage measurable_fst) hF' hG'
    simpa only [Function.uncurry_def, ite_apply] using hm
  · filter_upwards [heF, heG] with x hx hy
    rw [hx, hy]

end JointVersion

/-- Induction invariant for a single launch. -/
def Readable {X : Type} [MeasurableSpace X] (μ : Measure X)
    (s : X → LaunchState) : Prop :=
  AEMeasurable (fun x => stateSeed (s x)) μ ∧
    JointVersion μ (fun x => (s x).intoAncestor)

namespace Readable
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {s t : X → LaunchState}

theorem pair (h : Readable μ s) :
    AEMeasurable (fun x => (stateSeed (s x), (s x).intoAncestor)) μ :=
  h.1.prodMk h.2.aemeasurable

theorem state [IsFiniteMeasure μ] (h : Readable μ s)
    (hr : UniversalBranchReader) (hs : ∀ x, Shaped (s x)) :
    AEMeasurable s μ := state_aemeasurable hr hs h.pair

theorem congr (h : Readable μ s) (he : s =ᵐ[μ] t) : Readable μ t := by
  refine ⟨h.1.congr (he.mono fun _ hx => congrArg stateSeed hx), ?_⟩
  exact h.2.congr (he.mono fun _ hx => congrArg LaunchState.intoAncestor hx)

theorem initial {b : X → BranchSeed} (hb : AEMeasurable b μ) :
    Readable μ (fun x => S44.initialLaunch (b x).1 (b x).2.1 (b x).2.2) :=
  ⟨hb, JointVersion.identity⟩

theorem select {F : ℕ → X → LaunchState} (hF : ∀ n, Readable μ (F n))
    {k : X → ℕ} (hk : AEMeasurable k μ) : Readable μ (fun x => F (k x) x) := by
  have hm : Measurable (fun p : (ℕ → BranchSeed) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact ⟨hm.comp_aemeasurable ((aemeasurable_pi_iff.2 fun n => (hF n).1).prodMk hk),
    JointVersion.select (fun n => (hF n).2) hk⟩

theorem ite {p : X → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (hs : Readable μ s) (ht : Readable μ t) :
    Readable μ (fun x => if p x then s x else t x) := by
  classical
  constructor
  · have hm : Measurable (fun x => if p x then hs.1.mk _ x else ht.1.mk _ x) :=
      Measurable.ite hp hs.1.measurable_mk ht.1.measurable_mk
    apply hm.aemeasurable.congr
    filter_upwards [hs.1.ae_eq_mk, ht.1.ae_eq_mk] with x hx hy
    by_cases h : p x <;> simp [h, hx, hy]
  · simpa only [apply_ite LaunchState.intoAncestor] using hs.2.ite hp ht.2

end Readable
end CriticalFK.P928
