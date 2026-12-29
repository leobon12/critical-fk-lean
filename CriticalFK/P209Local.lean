import CriticalFK.S10StatementsWalls
import CriticalFK.S10StatementsField
import CriticalFK.P209Observable
import CriticalFK.P206Coding

/-! P209: an event which is a function of the walls contained in an open set `U` is,
up to a null set, a function of the field in `U`. Used: `P6_1_local` and the exterior
kernel of `D6_1a`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P209
open S10

/-- The two systems have the same physical walls inside `U`. -/
def SameIn (U : Region) (S T : WallSystem) : Prop :=
  (∀ W, Occurs S W → W.loop.trace ⊆ U → ∃ V, Occurs T V ∧ SameWall W V) ∧
  ∀ V, Occurs T V → V.loop.trace ⊆ U → ∃ W, Occurs S W ∧ SameWall W V

/-- Agreement of all visible portions gives agreement of all contained walls. -/
def LoopsFromPortions : Prop := ∀ (p : Bool) (U : Window) (S T : WallSystem),
  ValidSystem p S → ValidSystem p T → SameLocalWalls (onSphere U) S T → SameIn (onSphere U) S T

theorem observable_of_walls (hd : D6_1a) (hl : P6_1_local) (hp : LoopsFromPortions)
    (U : Window) {G E : Set AuxiliaryField} (hG : ∀ᵐ J ∂auxiliaryLaw, J ∈ G)
    (hval : ∀ J ∈ G, ∀ p, ValidSystem p (walls p J)) (hE : NullMeasurableSet E auxiliaryLaw)
    (hinv : ∀ J ∈ G, ∀ J' ∈ G, (∀ p, SameIn (onSphere U) (walls p J) (walls p J')) →
      (J ∈ E ↔ J' ∈ E)) :
    ∃ E' : Set (LocalAuxiliaryField U), MeasurableSet E' ∧
      E =ᵐ[auxiliaryLaw] localField U ⁻¹' E' := by
  let : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
  obtain ⟨-, -, -, -, -, -, -, hker, -⟩ := hd
  obtain ⟨hr, hK⟩ := hker U
  let : IsMarkovKernel (exteriorKernel U) := hK.1
  let E₀ := toMeasurable auxiliaryLaw E
  have hE₀ : MeasurableSet E₀ := measurableSet_toMeasurable _ _
  have hEE : E₀ =ᵐ[auxiliaryLaw] E := hE.toMeasurable_ae_eq
  obtain ⟨P, J, hP, hJ, -, hJ2⟩ := exists_extensions hr hK.2
  have hq : ∀ n, Measure.QuasiMeasurePreserving (J n) P auxiliaryLaw := fun n =>
    ⟨(hJ n).1, (hJ n).2 ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hsame := hl _ P hP U J ⟨hJ, hJ2⟩
  have hpair : ∀ᵐ ω ∂P, (J 0 ω ∈ E₀ ↔ J 1 ω ∈ E₀) := by
    filter_upwards [hsame, (hq 0).ae hG, (hq 1).ae hG, (hq 0).ae hEE.mem_iff,
      (hq 1).ae hEE.mem_iff] with ω h g0 g1 e0 e1
    rw [e0, e1]
    exact hinv _ g0 _ g1 fun p => hp p U _ _ (hval _ g0 p) (hval _ g1 p) (h 0 1 p)
  obtain ⟨E', hE', heq⟩ := exists_observable (μ := auxiliaryLaw) hr hK.2 hE₀.nullMeasurableSet (by
    have hm : Measurable (fun ω => (localField U (J 0 ω), (J 0 ω, J 1 ω))) :=
      (hr.comp (hJ 0).1).prodMk ((hJ 0).1.prodMk (hJ 1).1)
    rw [← hJ2 0 1 (by norm_num), ae_map_iff hm.aemeasurable]
    · exact hpair
    · have h1 : MeasurableSet {z : LocalAuxiliaryField U × (AuxiliaryField × AuxiliaryField) |
          z.2.1 ∈ E₀} := (measurable_fst.comp measurable_snd) hE₀
      have h2 : MeasurableSet {z : LocalAuxiliaryField U × (AuxiliaryField × AuxiliaryField) |
          z.2.2 ∈ E₀} := (measurable_snd.comp measurable_snd) hE₀
      exact h1.iff h2)
  exact ⟨E', hE', hEE.symm.trans heq⟩

/-- The outside data of an exhaustion, except for the lift: agreement of the walls in the
window complement is enough, on one conull set for all windows. -/
theorem exists_outside_set (hd : D6_1a) (hl : P6_1_local) (hp : LoopsFromPortions)
    {ι : Type} [Countable ι] {U : ι → Window} {G A₀ A : Set AuxiliaryField}
    {L : AuxiliaryField → ℂ} {q : ℕ → AuxiliaryField → ι}
    (hG : ∀ᵐ J ∂auxiliaryLaw, J ∈ G) (hval : ∀ J ∈ G, ∀ p, ValidSystem p (walls p J))
    (hA₀ : NullMeasurableSet A₀ auxiliaryLaw) (hA : NullMeasurableSet A auxiliaryLaw)
    (hL : AEStronglyMeasurable L auxiliaryLaw)
    (hq : ∀ n i, NullMeasurableSet {J | q n J = i} auxiliaryLaw)
    (hinv : ∀ n, ∀ J ∈ G, ∀ J' ∈ G, J ∈ A₀ →
      (∀ p, SameIn (onSphere (U (q n J))) (walls p J) (walls p J')) →
        J' ∈ A₀ ∧ q n J' = q n J ∧ L J' = L J ∧ (J' ∈ A ↔ J ∈ A)) :
    ∃ G' ⊆ G, (∀ᵐ J ∂auxiliaryLaw, J ∈ G') ∧ ∀ n, ∀ J ∈ G', ∀ J' ∈ G', J ∈ A₀ →
      localField (U (q n J)) J = localField (U (q n J)) J' →
        J' ∈ A₀ ∧ q n J' = q n J ∧ L J' = L J ∧ (J' ∈ A ↔ J ∈ A) := by
  let 𝒪 := TopologicalSpace.countableBasis ℂ
  have : Countable 𝒪 := (TopologicalSpace.countable_countableBasis ℂ).to_subtype
  let E : ℕ × ι × 𝒪 → Set AuxiliaryField := fun k =>
    A₀ ∩ {J | q k.1 J = k.2.1} ∩ L ⁻¹' k.2.2.1
  let E1 : ℕ × ι → Set AuxiliaryField := fun k => A₀ ∩ {J | q k.1 J = k.2} ∩ A
  have hLm : ∀ o : 𝒪, NullMeasurableSet (L ⁻¹' o.1) auxiliaryLaw := fun o =>
    hL.aemeasurable.nullMeasurable
      (TopologicalSpace.isOpen_of_mem_countableBasis o.2).measurableSet
  have hinv' : ∀ n i, ∀ J ∈ G, ∀ J' ∈ G,
      (∀ p, SameIn (onSphere (U i)) (walls p J) (walls p J')) → J ∈ A₀ ∩ {J | q n J = i} →
      J' ∈ A₀ ∩ {J | q n J = i} ∧ L J' = L J ∧ (J' ∈ A ↔ J ∈ A) := by
    rintro n i J hJ J' hJ' h ⟨h0, rfl⟩
    obtain ⟨a, b, c, d⟩ := hinv n J hJ J' hJ' h0 h
    exact ⟨⟨a, b⟩, c, d⟩
  have hsymm : ∀ i J J', (∀ p, SameIn (onSphere (U i)) (walls p J) (walls p J')) →
      ∀ p, SameIn (onSphere (U i)) (walls p J') (walls p J) := by
    intro i J J' h p
    refine ⟨fun W hW hU => ?_, fun W hW hU => ?_⟩
    · obtain ⟨V, hV, a, b, c⟩ := (h p).2 W hW hU
      exact ⟨V, hV, a.symm, b.symm, c.symm⟩
    · obtain ⟨V, hV, a, b, c⟩ := (h p).1 W hW hU
      exact ⟨V, hV, a.symm, b.symm, c.symm⟩
  have hE : ∀ k, ∃ E' : Set (LocalAuxiliaryField (U k.2.1)), MeasurableSet E' ∧
      E k =ᵐ[auxiliaryLaw] localField (U k.2.1) ⁻¹' E' := by
    rintro ⟨n, i, o⟩
    refine observable_of_walls hd hl hp (U i) hG hval ((hA₀.inter (hq n i)).inter (hLm o))
      fun J hJ J' hJ' h => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨a, b, -⟩ := hinv' n i J hJ J' hJ' h hx.1
      exact ⟨a, by show L J' ∈ o.1; rw [b]; exact hx.2⟩
    · obtain ⟨a, b, -⟩ := hinv' n i J' hJ' J hJ (hsymm i J J' h) hx.1
      exact ⟨a, by show L J ∈ o.1; rw [b]; exact hx.2⟩
  have hE1 : ∀ k, ∃ E' : Set (LocalAuxiliaryField (U k.2)), MeasurableSet E' ∧
      E1 k =ᵐ[auxiliaryLaw] localField (U k.2) ⁻¹' E' := by
    rintro ⟨n, i⟩
    refine observable_of_walls hd hl hp (U i) hG hval ((hA₀.inter (hq n i)).inter hA)
      fun J hJ J' hJ' h => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨a, -, c⟩ := hinv' n i J hJ J' hJ' h hx.1
      exact ⟨a, c.2 hx.2⟩
    · obtain ⟨a, -, c⟩ := hinv' n i J' hJ' J hJ (hsymm i J J' h) hx.1
      exact ⟨a, c.2 hx.2⟩
  choose E' _ hE'e using hE
  choose E1' _ hE1'e using hE1
  refine ⟨G ∩ ({J | ∀ k, J ∈ E k ↔ J ∈ localField (U k.2.1) ⁻¹' E' k} ∩
    {J | ∀ k, J ∈ E1 k ↔ J ∈ localField (U k.2) ⁻¹' E1' k}), inter_subset_left, ?_, ?_⟩
  · filter_upwards [hG, ae_all_iff.2 fun k => (hE'e k).mem_iff,
      ae_all_iff.2 fun k => (hE1'e k).mem_iff] with J a b c
    exact ⟨a, b, c⟩
  · rintro n J ⟨-, hJ, hJ1⟩ J' ⟨-, hJ', hJ1'⟩ h0 hloc
    have key : ∀ o : 𝒪, L J ∈ o.1 → J' ∈ E (n, q n J, o) := fun o ho => by
      have h1 : J ∈ E (n, q n J, o) := ⟨⟨h0, rfl⟩, ho⟩
      rw [hJ' (n, q n J, o)]
      have h2 := (hJ (n, q n J, o)).1 h1
      show localField (U (q n J)) J' ∈ E' (n, q n J, o)
      rw [← hloc]; exact h2
    have key1 : J ∈ A ↔ J' ∈ E1 (n, q n J) := by
      rw [hJ1' (n, q n J)]
      show _ ↔ localField (U (q n J)) J' ∈ E1' (n, q n J)
      rw [← hloc]
      show _ ↔ J ∈ localField (U (q n J)) ⁻¹' E1' (n, q n J)
      rw [← hJ1 (n, q n J)]
      exact ⟨fun h => ⟨⟨h0, rfl⟩, h⟩, fun h => h.2⟩
    have hb := TopologicalSpace.isBasis_countableBasis ℂ
    obtain ⟨o, ho, hoL, -⟩ := hb.exists_subset_of_mem_open (mem_univ (L J)) isOpen_univ
    have h3 := key ⟨o, ho⟩ hoL
    refine ⟨h3.1.1, h3.1.2, ?_, ⟨fun h => key1.2 ⟨⟨h3.1.1, h3.1.2⟩, h⟩, fun h => (key1.1 h).2⟩⟩
    by_contra hne
    obtain ⟨o₁, h1, hx, hd'⟩ := hb.exists_subset_of_mem_open
      (show L J ∈ ({L J'} : Set ℂ)ᶜ from fun h => hne h.symm) isOpen_compl_singleton
    exact hd' (key ⟨o₁, h1⟩ hx).2 rfl

end CriticalFK.P209
