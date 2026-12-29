import CriticalFK.P644FairMean
import CriticalFK.P644FairMaps
import CriticalFK.P704Colours

/-! P644: a preliminary coupling whose counted walls are fair. The mean of the four images of a preliminary coupling
under the shift of the field by half a period and the reflection of the field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P644.Fair
open S10

abbrev Code := ST3.Loop × Bool × ℤ

theorem measurable_code : Measurable (S10.wallCode : Wall → Code) := by
  have h1 : MeasurableSet {W : Wall | pole ∈ W.left} :=
    P704.component_measurable P209.measurable_loop P209.measurable_leftPoint measurable_const
  have h2 : Measurable fun W : Wall => decide (pole ∈ W.left) := measurable_to_bool (by
    convert h1 using 1
    ext W; simp)
  exact P209.measurable_loop.prodMk (h2.prodMk P209.measurable_level)

/-- The two maps on codes. -/
def aa (c : Code) : Code := (c.1, c.2.1, (c.2.2 + 2) % 4)
def bb (c : Code) : Code := (c.1, !c.2.1, (-c.2.2) % 4)

theorem measurable_aa : Measurable aa :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    ((measurable_of_countable fun l : ℤ => (l + 2) % 4).comp measurable_snd.snd))

theorem measurable_bb : Measurable bb :=
  measurable_fst.prodMk (((measurable_of_countable fun b : Bool => !b).comp measurable_snd.fst).prodMk
    ((measurable_of_countable fun l : ℤ => (-l) % 4).comp measurable_snd.snd))

/-- The law of the codes. -/
def cod (Q : Measure WallSample) : Measure Code := (wallCampbell Q).map fun x => S10.wallCode x.2

theorem measurable_cod : Measurable fun x : PalmSample => S10.wallCode x.2 := measurable_code.comp measurable_snd

theorem cod_half (Q Q' : Measure WallSample) : cod (half Q Q') = half (cod Q) (cod Q') := by
  unfold cod; rw [campbell_half, half_map _ _ measurable_cod]

theorem cod_image (Y : Sym) (Q : Measure WallSample) {f : Code → Code} (hf : Measurable f)
    (h : ∀ᵐ x ∂wallCampbell Q, S10.wallCode (Y.T x.2) = f (S10.wallCode x.2)) : cod (Q.map Y.F) = (cod Q).map f := by
  unfold cod
  rw [Y.campbell, Measure.map_map measurable_cod Y.measurable_G, Measure.map_map hf measurable_cod]
  exact Measure.map_congr h

section
variable (hC : S02.CLE4SphereLaw) {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)

theorem cod_up : cod (Q.map up.F) = (cod Q).map aa := cod_image up Q measurable_aa (ae_of_all _ fun _ => rfl)

include hC hQ in
theorem cod_neg : cod (Q.map neg.F) = (cod Q).map bb := by
  refine cod_image neg Q measurable_bb ?_
  filter_upwards [ae_off_pole hC hQ, P1013.ae_counted_valid hQ] with x h1 h2
  have h3 : pole ∈ x.2.right ↔ pole ∉ x.2.left :=
    ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show decide (pole ∈ (turn x.2).left) = !decide (pole ∈ x.2.left)
  rw [turn_left h2, ← decide_not]
  exact decide_eq_decide.2 h3

include hQ in
theorem ae_level : ∀ᵐ c ∂cod Q, 0 ≤ c.2.2 ∧ c.2.2 < 4 := by
  have hs : MeasurableSet {c : Code | 0 ≤ c.2.2 ∧ c.2.2 < 4} :=
    (measurable_snd.snd : Measurable fun c : Code => c.2.2) (MeasurableSet.of_discrete (s := {l : ℤ | 0 ≤ l ∧ l < 4}))
  exact (ae_map_iff measurable_cod.aemeasurable hs).2
    ((ae_system hQ).mono fun x hx => (hx.1.1 _ hx.2).2.2)

include hQ in
theorem twice_aa : ((cod Q).map aa).map aa = cod Q := by
  rw [Measure.map_map measurable_aa measurable_aa]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [ae_level hQ] with c hc
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show ((c.2.2 + 2) % 4 + 2) % 4 = c.2.2
  omega

include hQ in
theorem twice_bb : ((cod Q).map bb).map bb = cod Q := by
  rw [Measure.map_map measurable_bb measurable_bb]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [ae_level hQ] with c hc
  refine Prod.ext rfl (Prod.ext (Bool.not_not _) ?_)
  show (-((-c.2.2) % 4)) % 4 = c.2.2
  omega

theorem aa_bb (μ : Measure Code) : (μ.map bb).map aa = (μ.map aa).map bb := by
  rw [Measure.map_map measurable_aa measurable_bb, Measure.map_map measurable_bb measurable_aa]
  congr 1
  funext c
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show ((-c.2.2) % 4 + 2) % 4 = (-((c.2.2 + 2) % 4)) % 4
  omega
end

theorem half_comm {X : Type} [MeasurableSpace X] (μ ν : Measure X) : half μ ν = half ν μ := add_comm _ _

/-- One mean over a symmetry. -/
theorem step (hC : S02.CLE4SphereLaw) (Y : Sym) {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) :
    PreliminaryCoupling p (half Q (Q.map Y.F)) := mean hQ (Y.image hC hQ) (Y.loops_image hQ.2.2.2.1)

/-- **A fair coupling.** -/
theorem exists_fair (hC : S02.CLE4SphereLaw) {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) :
    ∃ Q', PreliminaryCoupling p Q' ∧ FairWalls Q' := by
  have h1 := step hC up hQ
  have a1 : (cod (half Q (Q.map up.F))).map aa = cod (half Q (Q.map up.F)) := by
    rw [cod_half, cod_up, half_map _ _ measurable_aa, twice_aa hQ, half_comm]
  set R := half Q (Q.map up.F)
  refine ⟨half R (R.map neg.F), step hC neg h1, measurable_cod.aemeasurable, ?_, ?_⟩
  · show (cod (half R (R.map neg.F))).map aa = cod (half R (R.map neg.F))
    rw [cod_half, cod_neg hC h1, half_map _ _ measurable_aa, aa_bb, a1]
  · show (cod (half R (R.map neg.F))).map bb = cod (half R (R.map neg.F))
    rw [cod_half, cod_neg hC h1, half_map _ _ measurable_bb, twice_bb h1, half_comm]

end CriticalFK.P644.Fair

/-- **P644.** There is a preliminary coupling with fair walls as soon as there is a preliminary coupling. -/
theorem CriticalFK.P644.FairExists_of (hC : CriticalFK.S02.CLE4SphereLaw) : CriticalFK.S10.FairExists :=
  fun _ ⟨_, hQ⟩ => CriticalFK.P644.Fair.exists_fair hC hQ

#print axioms CriticalFK.P644.FairExists_of
