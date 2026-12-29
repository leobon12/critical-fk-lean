import CriticalFK.P208Campbell
import IGBlueprint.Lib.N22_1AeMapSourceSigma

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- An observed directed component, retaining its residue level. -/
def CountedArc (B : Window) (S : WallSystem) (a : ArcData) : Prop :=
  ∃ W, Occurs S W ∧ ProperArc B W a.arc ∧ a.level = W.level

theorem sameWall_properArc {W V : Wall} (h : SameWall W V)
    (B : Window) (a : Curve) : ProperArc B W a ↔ ProperArc B V a := by
  simp only [ProperArc, S10.DirectedOn, sameWall_sideChart h, h.1]

theorem countedArc_sameSystem {S T : WallSystem} (h : SameSystem S T)
    (B : Window) (a : ArcData) : CountedArc B S a ↔ CountedArc B T a := by
  have forward : ∀ {S T}, SameSystem S T → CountedArc B S a → CountedArc B T a := by
    rintro S T h ⟨W, hW, ha, hl⟩
    obtain ⟨V, hV, hWV⟩ := h.1 W hW
    exact ⟨V, hV, (sameWall_properArc hWV B a.arc).mp ha, hl.trans hWV.2.2⟩
  exact ⟨forward h, forward (sameSystem_symm h)⟩

theorem countedArc_countable {B : Window} {S : WallSystem} {p : Bool}
    (he : ArcEnumerator B (arcEnumeration B)) (hS : ValidSystem p S) :
    {a | CountedArc B S a}.Countable := by
  apply (countable_range (fun n : ℕ × ℕ => arcAt B (selectedWall S n.1) n.2)).mono
  rintro a ⟨W, ⟨i, hi⟩, ha, hl⟩
  obtain ⟨n, hn⟩ := (he.2 W (hS.1 W ⟨i, hi⟩).1).1 a.arc |>.mp ha
  refine ⟨(i, n), ?_⟩
  cases a
  simp_all [arcAt, selectedWall]

/-- Campbell null sets are exactly null expected counts of all proper arcs.
The retained predicate need not itself be Borel. -/
theorem ae_arcCampbell_all_iff (hl : S10.L6_2) (p : Bool)
    (B : Window) (hB : CoordinateBall B) (R : AuxiliaryField × ArcData → Prop) :
    (∀ᵐ x ∂arcCampbell p B, R (x.1.1.1, x.2)) ↔
      ∀ᵐ x ∂preliminaryLaw p, ∀ a, CountedArc B x.2 a → R (x.1, a) := by
  have he := (hl.1 p B hB).1
  have hen := (hl.1 p B hB).2.2.2.2.2.2.1
  rw [ae_arcCampbell_iff he]
  constructor
  · intro h
    have hwall : ∀ᵐ x ∂wallCampbell (preliminaryLaw p),
        ∀ a, ProperArc B x.2 a.arc → a.level = x.2.level → R (x.1.1, a) := by
      filter_upwards [h, hen] with x hx hxen
      intro a ha hlevel
      obtain ⟨n, hn⟩ := (hxen.1 a.arc).mp ha
      have hr := hx n (by simp [hn])
      have heq : arcAt B x.2 n = a := by
        cases a
        simp_all [arcAt]
      simpa only [heq] using hr
    have hall := (ae_wallCampbell_iff _ _).mp hwall
    filter_upwards [hall] with x hx
    rintro a ⟨W, hW, ha, hlevel⟩
    exact hx W hW a ha hlevel
  · intro h
    have hwall : ∀ᵐ x ∂wallCampbell (preliminaryLaw p),
        ∀ a, ProperArc B x.2 a.arc → a.level = x.2.level → R (x.1.1, a) := by
      apply (ae_wallCampbell_iff _ _).mpr
      filter_upwards [h] with x hx
      intro W hW a ha hlevel
      exact hx a ⟨W, hW, ha, hlevel⟩
    filter_upwards [hwall, hen] with x hx hxen
    intro n hn
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hn
    apply hx
    · simpa only [arcAt, ha, Option.getD_some] using (hxen.1 a).mpr ⟨n, ha⟩
    · rfl

/-- Determination identifies the entire counting-Palm null-set test with
the selected physical system, without comparing its auxiliary side points. -/
theorem ae_arcIntensity_iff (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    (p : Bool) (B : Window) (hB : CoordinateBall B)
    (R : AuxiliaryField × ArcData → Prop) :
    (∀ᵐ x ∂auxiliaryLaw.compProd (arcIntensity p B), R x) ↔
      ∀ᵐ J ∂auxiliaryLaw, ∀ a, CountedArc B (walls p J) a → R (J, a) := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.arc_standardBorel
  let := P206.arcSample_standardBorel
  let : Nonempty ArcSample := ⟨(( (reduceField commonPeriod 0, fun _ => none),
    defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
  let : SigmaFinite (arcCampbell p B) := (hl.1 p B hB).2.2.2.2.2.1
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  have hmap : Measurable (fun x : ArcSample => (x.1.1.1, x.2)) :=
    measurable_fst.fst.fst.prodMk measurable_snd
  rw [(hl.1 p B hB).2.1.2]
  constructor
  · intro h
    have hc := (ae_arcCampbell_all_iff hl p B hB R).mp
      (ae_of_ae_map hmap.aemeasurable h)
    have hQ : ∀ᵐ x ∂preliminaryLaw p,
        ∀ a, CountedArc B (walls p x.1) a → R (x.1, a) := by
      filter_upwards [hc, (hh p).1.2.1] with x hx hsame
      intro a ha
      exact hx a ((countedArc_sameSystem hsame B a).mpr ha)
    rw [← (hb p).1.2.1]
    exact Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst hQ
  · intro h
    have hQ : ∀ᵐ x ∂preliminaryLaw p,
        ∀ a, CountedArc B (walls p x.1) a → R (x.1, a) := by
      rw [← (hb p).1.2.1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    apply Lib.N22_1.ae_map_pred_source_sigmaFinite hmap
    apply (ae_arcCampbell_all_iff hl p B hB R).mpr
    filter_upwards [hQ, (hh p).1.2.1] with x hx hsame
    intro a ha
    exact hx a ((countedArc_sameSystem hsame B a).mp ha)

end CriticalFK.P208
