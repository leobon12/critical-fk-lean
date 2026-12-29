import CriticalFK.P659Seeds
import CriticalFK.P480Tape
import CriticalFK.P480Mass

/-! P952: one unread seed coordinate is an independent fair coin. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P952
open I01 F14

/-- A coordinate is independent of every event which does not read it. -/
theorem fresh_coordinate (q : SeedKey) {F : Set ℝ} (hF : MeasurableSet F) {A : Set Seeds}
    (hA : MeasurableSet A) (hd : ∀ u v : Seeds, (∀ p, p ≠ q → u p=v p) → (u ∈ A ↔ v ∈ A)) :
    seedsLaw ({u | u q ∈ F} ∩ A)=seedLaw F*seedsLaw A := by
  have : IsProbabilityMeasure seedLaw := P659.seed_probability
  let e : Option {p : SeedKey // p ≠ q} → SeedKey := fun o => o.elim q (·.val)
  have he : Function.Injective e := by
    rintro (_ | ⟨a,ha⟩) (_ | ⟨b,hb⟩) h
    · rfl
    · exact (hb h.symm).elim
    · exact (ha h).elim
    · exact congrArg some (Subtype.ext h)
  let g : Seeds → ℝ × ({p : SeedKey // p ≠ q} → ℝ) := fun u => (u q,fun p => u p.val)
  have m1 : Measurable fun (u : Seeds) o => u (e o) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have m2 : Measurable fun u : Option {p : SeedKey // p ≠ q} → ℝ => (u none,fun p => u (some p)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  have hg : Measurable g := m2.comp m1
  have hlaw : seedsLaw.map g=
      seedLaw.prod (Measure.infinitePi fun _ : {p : SeedKey // p ≠ q} => seedLaw) := by
    change seedsLaw.map ((fun u : Option {p : SeedKey // p ≠ q} → ℝ =>
      (u none,fun p => u (some p))) ∘ fun (u : Seeds) o => u (e o))=_
    rw [← Measure.map_map m2 m1,seedsLaw,P348.infinitePi_reindex seedLaw he]
    exact P480.split_none seedLaw
  let j : ({p : SeedKey // p ≠ q} → ℝ) → Seeds := fun w p => if h : p ≠ q then w ⟨p,h⟩ else 0
  have hj : Measurable j := measurable_pi_iff.2 fun p => by
    by_cases h : p ≠ q
    · simp only [j,dite_eq_left h]; exact measurable_pi_apply _
    · simp only [j,dite_eq_right h]; exact measurable_const
  have hpre : ∀ G : Set ℝ, {u : Seeds | u q ∈ G} ∩ A=g ⁻¹' (G ×ˢ (j ⁻¹' A)) := by
    intro G
    ext u
    refine and_congr Iff.rfl (hd _ _ fun p hp => ?_)
    simp only [j,g,dite_eq_left hp]
  have hu : A=g ⁻¹' (univ ×ˢ (j ⁻¹' A)) := by rw [← hpre]; simp
  have h1 : seedsLaw A=(Measure.infinitePi fun _ : {p : SeedKey // p ≠ q} => seedLaw) (j ⁻¹' A) := by
    conv_lhs => rw [hu]
    rw [← Measure.map_apply hg (MeasurableSet.univ.prod (hj hA)),hlaw,Measure.prod_prod,
      measure_univ,one_mul]
  rw [hpre,← Measure.map_apply hg (hF.prod (hj hA)),hlaw,Measure.prod_prod,h1]

def sideOf (r : ℝ) : Side := if P659.coin r then .right else .left

theorem sideOf_measurable : Measurable sideOf :=
  (measurable_of_countable fun b : Bool => if b then Side.right else Side.left).comp P659.coin_measurable

/-- The physical coins and the coins of the tape are both fair. -/
theorem side_fair (S : Set Side) :
    seedLaw {r | sideOf r ∈ S}=(volume : Measure unitInterval) {c | P480.coin c ∈ S} := by
  have h : seedLaw.map sideOf=(volume : Measure unitInterval).map P480.coin := by
    have h0 : seedLaw.map sideOf=
        S48.fairBit.map fun b : Bool => if b then Side.right else Side.left := by
      rw [← P659.coin_law,Measure.map_map (measurable_of_countable _) P659.coin_measurable]
      rfl
    rw [h0]
    apply Measure.ext_of_singleton
    intro s
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Measure.map_apply P480.coin_measurable (measurableSet_singleton _)]
    have h2 : (volume : Measure unitInterval) (P480.coin ⁻¹' {s})=1/2 := by
      have := P480.fit_face s []
      rwa [show P480.fitSet (.face s [])=P480.coin ⁻¹' {s} from by
        ext c; exact eq_comm] at this
    rw [h2]
    cases s <;> simp [S48.fairBit,Set.indicator]
  have h1 : (seedLaw.map sideOf) S=((volume : Measure unitInterval).map P480.coin) S := by rw [h]
  rw [Measure.map_apply sideOf_measurable MeasurableSet.of_discrete,
    Measure.map_apply P480.coin_measurable MeasurableSet.of_discrete] at h1
  exact h1

end CriticalFK.P952
