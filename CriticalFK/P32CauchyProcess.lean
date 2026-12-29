import CriticalFK.P32SpliceLaw

/-! The concrete processes used for the record exclusions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32
open MoT.Lev

structure CauchyProcess {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  levy : IsLevy X P
  meas : ∀ t, Measurable (X t)
  cadlag : ∀ ω, IsCadlag (path X ω)
  law : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P

namespace CauchyProcess
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

lemma joint (h : CauchyProcess X P) : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2) := by
  have hm : Measurable (fun ω => (⟨path X ω, h.cadlag ω⟩ : CadPath ℝ)) :=
    (Measurable.of_eval h.meas).subtype_mk
  exact measurable_cadEval.comp ((hm.comp measurable_snd).prodMk measurable_fst)

lemma avoids (h : CauchyProcess X P) (a : ℝ) (ha : a ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ≠ a :=
  (F04.Boundary.scalar_avoids_all_times h.levy h.joint h.cadlag h.law ha).mono
    fun ω hω t => (hω.1 t).1

lemma good (h : CauchyProcess X P) : ∀ᵐ ω ∂P, RecordPath.Good (path X ω) :=
  RecordPath.ae_good h.levy h.meas h.law

lemma after (h : CauchyProcess X P) (q : ℝ≥0) :
    CauchyProcess (fun v ω => Splice.after q (path X ω) v) P :=
  ⟨F04.Markov.isLevy_after h.levy q, fun v => (h.meas _).sub (h.meas _),
    fun ω => RecordPath.cadlag_after (h.cadlag ω) q,
    fun t => CauchyRegularity.after_law h.levy h.law q t⟩

lemma fst (h : CauchyProcess X P) :
    CauchyProcess (fun t (p : Ω × Ω) => X t p.1) (P.prod P) := by
  refine ⟨F04.Transfer.levy_pullback h.levy h.meas measurePreserving_fst,
    fun t => (h.meas t).comp measurable_fst, fun p => h.cadlag p.1, ?_⟩
  intro t
  have hi := ProcessLaw.ident_fst (P := P) (Q := P) (h.meas t)
  exact ⟨hi.aemeasurable_fst, hi.map_eq.trans (h.law t).map_eq⟩

lemma back (h : CauchyProcess X P) (q : ℝ≥0) :
    CauchyProcess (fun v (p : Ω × Ω) => Splice.back q (path X p.1) (path X p.2) v) (P.prod P) := by
  refine ⟨Splice.back_levy h.levy h.meas h.cadlag h.law q,
    fun v => (measurable_pi_apply v).comp (Splice.measurable_back h.meas h.cadlag q),
    fun p => Splice.back_cadlag (h.cadlag p.1) (h.cadlag p.2), ?_⟩
  intro t
  have hi := (Splice.back_law h.levy h.meas h.cadlag h.law q).comp (measurable_pi_apply t)
  exact ⟨hi.aemeasurable_fst, hi.map_eq.trans (h.law t).map_eq⟩

lemma coordinate {P : Measure PairPath} (hP : IsCauchyPairLaw P) (side : Bool) :
    CauchyProcess (fun t w => P32.coordinate side w t) P :=
  ⟨CauchyCoordinates.levy_coordinate hP side, CauchyCoordinates.measurable_coordinate side,
    CauchyCoordinates.cadlag_coordinate side, CauchyCoordinates.law_coordinate hP side⟩

end CauchyProcess
#print axioms CauchyProcess.avoids
#print axioms CauchyProcess.back
end CriticalFK.P32
