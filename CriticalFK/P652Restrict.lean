import CriticalFK.P652Enlarge
import CriticalFK.P660Law

/-! P652: a fan of the tree space with spare samples is a fan of `T` itself: by `P660.node_law` its nodes are almost surely no spare samples. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P652
open S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Forget the spare samples. -/
def back (ω0 : Ω) : Ω ⊕ (LoopDisk × ℝ) → Ω := Sum.elim id fun _ => ω0

lemma measurable_back (ω0 : Ω) : Measurable (back ω0) := Measurable.sumElim measurable_id measurable_const

def restrictFan (Φ : FanSpace (more T) Z) (ω0 : Ω) : FanSpace T Z where
  law := Φ.law
  node z a := back ω0 (Φ.node z a)
  marks := Φ.marks
  start := Φ.start

theorem restrict_isFan {Φ : FanSpace (more T) Z} (h : IsFan Φ) (hT : IsDiskTree T) (hF : TargetFree T) (ω0 : Ω) :
    IsFan (restrictFan Φ ω0) := by
  have mb := measurable_back ω0
  have h0 : ∀ᵐ z ∂Φ.law, ∀ a, Φ.node z a = Sum.inl (back ω0 (Φ.node z a)) := ae_all_iff.2 fun a => by
    have h1 : ∀ᵐ x ∂(more T).law, x = Sum.inl (back ω0 x) := (embed_inl.ae_map_iff).2 (Eventually.of_forall fun ω => rfl)
    exact ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((P660.node_law h a).ae_le h1)
  have hp : ∀ z, (∀ a, Φ.node z a = Sum.inl (back ω0 (Φ.node z a))) → Φ.path z = (restrictFan Φ ω0).path z := fun z hz =>
    funext fun a => by unfold FanSpace.path; rw [hz a]; rfl
  have hr : ∀ z, (∀ a, Φ.node z a = Sum.inl (back ω0 (Φ.node z a))) → Φ.rim z = (restrictFan Φ ω0).rim z := fun z hz =>
    funext fun a => by unfold FanSpace.rim; rw [hp z hz]; rfl
  have hk : ∀ z, (∀ a, Φ.node z a = Sum.inl (back ω0 (Φ.node z a))) → ∀ a,
      ask T ((restrictFan Φ ω0).node z a) = ask (more T) (Φ.node z a) := fun z hz a => by rw [hz a]; rfl
  obtain ⟨g1, -, g3, g4, g5, g6, g7, g8, g9, κ, hκ, g10⟩ := h
  have hmk : IsMarkovKernel κ := hκ.1
  refine ⟨hT, hF, g3, g4, fun a => mb.comp (g5 a), g6, ?_, ?_, ?_, κ.map (back ω0), ⟨Kernel.IsMarkovKernel.map _ mb, ?_⟩, ?_⟩
  · rw [← g7]
    refine Measure.map_congr ?_
    filter_upwards [h0] with z hz
    have h1 : T.disk ((restrictFan Φ ω0).node z []) = (more T).disk (Φ.node z []) := congrArg Prod.fst (hk z hz [])
    exact Prod.ext h1 rfl
  · filter_upwards [h0, g8] with z hz h1 a i
    have h2 := h1 a i
    have h3 : T.disk ((restrictFan Φ ω0).node z (a ++ [i])) = (more T).disk (Φ.node z (a ++ [i])) := congrArg Prod.fst (hk z hz _)
    rw [h3, h2]
    have h4 : (restrictFan Φ ω0).Fresh z (a ++ [i]) ↔ Φ.Fresh z (a ++ [i]) := by
      unfold FanSpace.Fresh; rw [hr z hz]; rfl
    have h5 : ∀ n, (more T).disk ((more T).shift n (Φ.node z a)) = T.disk (T.shift n ((restrictFan Φ ω0).node z a)) := fun n => by
      rw [hz a]; rfl
    unfold FanSpace.given
    simp only [h4, h5, hp z hz]
    rfl
  · filter_upwards [h0, g9] with z hz h1 a
    have h2 := h1 a
    rw [hr z hz, hp z hz] at h2
    exact h2
  · have mk := measurable_ask hT
    have mk' := measurable_ask g1
    have m1 : Measurable fun ω => (ask (more T) ω, ω) := mk'.prodMk measurable_id
    have hp1 : IsProbabilityMeasure (more T).law := g1.1
    have hp2 : IsProbabilityMeasure ((more T).law.map (ask (more T))) := (Measure.isProbabilityMeasure_map_iff mk'.aemeasurable).2 hp1
    have e := congrArg (Measure.map (Prod.map id (back ω0))) hκ.2
    rw [← Measure.compProd_map mb, more_ask hT, Measure.map_map (measurable_id.prodMap mb) m1] at e
    refine Eq.trans ?_ e
    change _ = (T.law.map Sum.inl).map _
    rw [Measure.map_map ((measurable_id.prodMap mb).comp m1) measurable_inl]
    rfl
  · intro d S A B hS hA hB past
    let A' : Set (({a : List ℕ // a.length < d} → Ω ⊕ (LoopDisk × ℝ)) × LoopDisk × (List ℕ → ℕ → ℝ)) :=
      {p | ((fun a => back ω0 (p.1 a)), p.2) ∈ A}
    have mA : MeasurableSet A' :=
      ((Measurable.of_eval fun a => mb.comp ((measurable_pi_apply a).comp measurable_fst)).prodMk measurable_snd) hA
    have key := g10 d S A' (fun a => back ω0 ⁻¹' B a) hS mA fun a => mb (hB a)
    dsimp only at key
    have eA : ∀ z, (∀ a, Φ.node z a = Sum.inl (back ω0 (Φ.node z a))) →
        (((fun a => Φ.node z a.1 : {a : List ℕ // a.length < d} → _), (more T).disk (Φ.node z []), Φ.marks z) ∈ A' ↔ past z ∈ A) :=
      fun z hz => by
        have h1 : (more T).disk (Φ.node z []) = T.disk ((restrictFan Φ ω0).node z []) := (congrArg Prod.fst (hk z hz [])).symm
        rw [h1]; rfl
    refine Eq.trans (measure_congr ?_) (key.trans ?_)
    · filter_upwards [h0] with z hz
      exact propext (and_congr (eA z hz).symm Iff.rfl)
    · refine (setLIntegral_congr (t := past ⁻¹' A) ?_).trans (lintegral_congr_ae (ae_restrict_of_ae ?_))
      · filter_upwards [h0] with z hz
        exact propext (eA z hz)
      · filter_upwards [h0] with z hz
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [hk z hz a, Kernel.map_apply' _ mb _ (hB a)]

end CriticalFK.P652
#print axioms CriticalFK.P652.restrict_isFan
