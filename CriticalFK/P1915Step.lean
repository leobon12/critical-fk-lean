import CriticalFK.P1915Kernel
import CriticalFK.P1915Field

/-! P1915: input, two new marks and auxiliary field. The exchange of old and new marks keeps their law (`turn_law`); on the two fields
and the coordinates of the new marks it is the move `redrawn` with `oldMarks` (`turn_view`), and the new marks are drawn from the
normalized area of the real field (`view_law`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 P705 P1874

local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel

abbrev Trio := (SurfaceInput × Duo) × AuxiliaryField

/-- Input, new marks, auxiliary field. -/
def trio [IsMarkovKernel fieldCompanionKernel] (Λ : Measure SurfaceInput) : Measure Trio := withDuo Λ ⊗ₘ DK.comap Prod.fst measurable_fst

/-- Old and new marks change places. -/
def turnDuo (q : SurfaceInput × Duo) : SurfaceInput × Duo := (newInput q,(marksOf q.1 0,marksOf q.1 1))
def place (q : SurfaceInput × Duo) : ℂ × ℂ := coords (marksOf q.1) q.2
def turn (w : Trio) : Trio := (turnDuo w.1,pullm (place w.1) w.2)

/-- The two fields and the coordinates of the new marks. -/
def view (w : Trio) : P567.FieldPair × (ℂ × ℂ) := (fv (w.1.1,w.2),place w.1)

theorem turnDuo_measurable : Measurable turnDuo :=
  newInput_measurable.prodMk (((measurable_pi_apply 0).comp (marksOf_measurable.comp measurable_fst)).prodMk
    ((measurable_pi_apply 1).comp (marksOf_measurable.comp measurable_fst)))
theorem place_measurable : Measurable place := coords_measurable.comp ((marksOf_measurable.comp measurable_fst).prodMk measurable_snd)
attribute [local irreducible] pullm in
theorem turn_measurable : Measurable turn := by
  have h1 : Measurable fun w : Trio => (place w.1,w.2) := (place_measurable.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun w : Trio => pullm (place w.1) w.2 :=
    Measurable.comp (g := fun q : (ℂ × ℂ) × AuxiliaryField => pullm q.1 q.2) (f := fun w : Trio => (place w.1,w.2)) pullm_measurable h1
  exact (turnDuo_measurable.comp measurable_fst).prodMk h2
theorem view_measurable : Measurable view :=
  (fv_measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (place_measurable.comp measurable_fst)

theorem comp_lintegral {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel A B)
    [IsMarkovKernel κ] {F : A × B → ℝ≥0∞} (hF : Measurable F) : ∫⁻ w, F w ∂(μ ⊗ₘ κ) = ∫⁻ a, ∫⁻ b, F (a,b) ∂κ a ∂μ := Measure.lintegral_compProd hF

instance {Λ : Measure SurfaceInput} [IsProbabilityMeasure Λ] : IsProbabilityMeasure (withDuo Λ) := by unfold withDuo; infer_instance

/-- The state of an input in the chart of its marks. -/
def chartState (v : SurfaceInput) : ST2.State := ST2.resampledState (stateOf v) (marksOf v)

theorem fv_eq (v : SurfaceInput) (J : AuxiliaryField) : fv (v,J) = (P1872.realField (chartState v) v.2.1.2,J) := by
  simp [fv, chartState, gaugeTarget, stateOf, marksOf]

section Law
variable [IsMarkovKernel fieldCompanionKernel] {Λ : Measure SurfaceInput} [IsProbabilityMeasure Λ]

instance : IsProbabilityMeasure (trio Λ) := by unfold trio; infer_instance

theorem trio_lintegral {F : Trio → ℝ≥0∞} (hF : Measurable F) : ∫⁻ w, F w ∂trio Λ = ∫⁻ q, ∫⁻ J, F (q,J) ∂DK q.1 ∂withDuo Λ :=
  comp_lintegral (withDuo Λ) (DK.comap Prod.fst measurable_fst) hF

theorem turn_law (hf : I01.FreeMarks Λ) (hfine : ∀ᵐ q ∂withDuo Λ, Fine q) : (trio Λ).map turn = trio Λ := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hG : Measurable fun q : SurfaceInput × Duo => ∫⁻ J, F (q,J) ∂DK q.1 :=
    hF.lintegral_kernel_prod_right' (κ := DK.comap Prod.fst measurable_fst)
  rw [lintegral_map hF turn_measurable, trio_lintegral (F := fun w => F (turn w)) (hF.comp turn_measurable), trio_lintegral hF]
  conv_rhs => rw [← duo_exchange hf]
  refine Eq.trans ?_ (lintegral_map hG turnDuo_measurable).symm
  refine lintegral_congr_ae (hfine.mono fun q hq => ?_)
  have h1 : (DK q.1).map (pullm (place q)) = DK (newInput q) := by rw [DK_apply, DK_apply]; exact hq.moved
  have h2 : Measurable fun J => F (turnDuo q,J) := hF.comp measurable_prodMk_left
  change ∫⁻ J, F (turnDuo q,pullm (place q) J) ∂DK q.1 = ∫⁻ J, F (turnDuo q,J) ∂DK (newInput q)
  rw [← h1, lintegral_map h2 (pullm_meas _)]

theorem view_law (hg : ∀ᵐ v ∂Λ, GoodState (chartState v)) : (trio Λ).map view = (Λ ⊗ₘ DK).map fv ⊗ₘ markKernel := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hG : Measurable fun f => ∫⁻ c, F (f,c) ∂markKernel f := hF.lintegral_kernel_prod_right'
  have hV : Measurable fun w => F (view w) := hF.comp view_measurable
  have hI : Measurable fun q : SurfaceInput × Duo => ∫⁻ J, F (view (q,J)) ∂DK q.1 :=
    hV.lintegral_kernel_prod_right' (κ := DK.comap Prod.fst measurable_fst)
  rw [lintegral_map hF view_measurable, trio_lintegral hV, Measure.lintegral_compProd hF, lintegral_map hG fv_measurable]
  refine Eq.trans ?_ (comp_lintegral Λ DK (hG.comp fv_measurable)).symm
  refine (comp_lintegral Λ (two.comap stateOf stateOf_measurable) hI).trans (lintegral_congr_ae (hg.mono fun v hv => ?_))
  have hs : Measurable fun z : Duo × AuxiliaryField => F (view ((v,z.1),z.2)) := hV.comp (by fun_prop)
  change ∫⁻ p, ∫⁻ J, F (view ((v,p),J)) ∂DK v ∂two (stateOf v) = ∫⁻ J, ∫⁻ c, F (fv (v,J),c) ∂markKernel (fv (v,J)) ∂DK v
  rw [lintegral_lintegral_swap (f := fun p J => F (view ((v,p),J))) hs.aemeasurable]
  refine lintegral_congr fun J => ?_
  have h2 : Measurable fun c => F (fv (v,J),c) := hF.comp measurable_prodMk_left
  have h3 : Measurable (coords (marksOf v)) := coords_measurable.comp measurable_prodMk_left
  have h4 : markKernel (fv (v,J)) = (two (stateOf v)).map (coords (marksOf v)) := by
    rw [markKernel_apply, fv_eq]; exact (coords_law hv v.2.1.2).symm
  rw [h4, lintegral_map h2 h3]
  rfl

end Law

/-- The move on fields and marks. -/
def swapView (s : P567.FieldPair × (ℂ × ℂ)) : P567.FieldPair × (ℂ × ℂ) := (redrawn s.2 s.1,oldMarks s.2)

/-- A measurable version. -/
def swapView' (s : P567.FieldPair × (ℂ × ℂ)) : P567.FieldPair × (ℂ × ℂ) := (P1916.zoomed ((s.2.1,s.2.2 - s.2.1),s.1),oldMarks s.2)

theorem swapView'_measurable : Measurable swapView' := by
  have h : Measurable oldMarks := by unfold oldMarks; fun_prop
  exact (P1916.zoomed_measurable.comp (Measurable.prodMk (by fun_prop) measurable_fst)).prodMk (h.comp measurable_snd)

theorem swapView_eq {s : P567.FieldPair × (ℂ × ℂ)} (h : s.2.1 ≠ s.2.2) : swapView s = swapView' s :=
  Prod.ext (P1916.zoomed_eq (y := (s.2.1,s.2.2 - s.2.1)) (sub_ne_zero.2 h.symm) s.1) rfl

theorem place_ne {q : SurfaceInput × Duo} (h : Fine q) : (place q).1 ≠ (place q).2 := coords_ne h.old h.new

/-- **The exchange of the marks is the move of the fields.** -/
theorem turn_view {q : SurfaceInput × Duo} (h : Fine q) (J : AuxiliaryField) : view (turn (q,J)) = swapView (view (q,J)) := by
  have hc := place_ne h
  have e1 : chartState (newInput q) = ST2.resampledState (chartState q.1) (nm (place q)) := state_new h.old h.new (stateOf q.1)
  refine Prod.ext ?_ (old_new h.old h.new)
  change fv (newInput q,pullm (place q) J) = redrawn (place q) (fv (q.1,J))
  rw [fv_eq, fv_eq, e1, real_new hc _ _ J]
  exact Prod.ext rfl (aux_new hc _ J).symm

/-! ### Moves of the profiles -/

/-- The move, read from the tests in a larger ball. -/
def big (z a : ℂ) (R n : ℕ) (v : PassageProfiles) : PassageProfiles :=
  (fun q => P1917.movedIn z a (Metric.closedBall 0 n) v.1 (supportCoordinate (Metric.closedBall 0 R) q),
    fun q => P1917.movedIn z a (Metric.closedBall 0 n) v.2 (supportCoordinate (Metric.closedBall 0 R) q))

theorem big_measurable (z a : ℂ) (R n : ℕ) : Measurable (big z a R n) :=
  (Measurable.of_eval fun _ => (P1917.movedIn_measurable _ _ _ _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => (P1917.movedIn_measurable _ _ _ _).comp measurable_snd)

theorem big_keep {z a : ℂ} {R n : ℕ} (h : ‖z‖ + ‖a‖ * ((R:ℝ) + 1) + 1 ≤ n) {v : PassageProfiles} (hv : P1917.Mono v.1 ∧ P1917.Mono v.2) :
    moveRead z a (Metric.closedBall 0 R) v = big z a R n (keepRead (Metric.closedBall 0 n) v) := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · exact ((P1917.movedIn_keep z a _ v.1 _).trans (P1917.moved_ball (P705.support_coordinate _ q) h hv.1)).symm
  · exact ((P1917.movedIn_keep z a _ v.2 _).trans (P1917.moved_ball (P705.support_coordinate _ q) h hv.2)).symm

/-- Laws which agree on the tests of every ball agree after a move. -/
theorem move_of_keep {μ ν : Measure PassageProfiles} (hμ : ∀ᵐ v ∂μ, P1917.Mono v.1 ∧ P1917.Mono v.2) (hν : ∀ᵐ v ∂ν, P1917.Mono v.1 ∧ P1917.Mono v.2)
    (h : ∀ n : ℕ, μ.map (keepRead (Metric.closedBall 0 n)) = ν.map (keepRead (Metric.closedBall 0 n))) (z a : ℂ) (R : ℕ) :
    μ.map (moveRead z a (Metric.closedBall 0 R)) = ν.map (moveRead z a (Metric.closedBall 0 R)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (‖z‖ + ‖a‖ * ((R:ℝ) + 1) + 1)
  have key {κ : Measure PassageProfiles} (hκ : ∀ᵐ v ∂κ, P1917.Mono v.1 ∧ P1917.Mono v.2) :
      κ.map (moveRead z a (Metric.closedBall 0 R)) = (κ.map (keepRead (Metric.closedBall 0 n))).map (big z a R n) := by
    rw [Measure.map_map (big_measurable z a R n) (P1917.keep_measurable _)]
    exact Measure.map_congr (hκ.mono fun v hv => big_keep hn hv)
  rw [key hμ, key hν, h n]

end CriticalFK.P1915
#print axioms CriticalFK.P1915.turn_law
#print axioms CriticalFK.P1915.view_law
#print axioms CriticalFK.P1915.turn_view
#print axioms CriticalFK.P1915.move_of_keep
