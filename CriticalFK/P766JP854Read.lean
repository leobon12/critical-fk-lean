import CriticalFK.P470An
import CriticalFK.P155Push

/-! Copy of `P854Read` for the path `jumpReadout` (P766).
P854: an injective Borel readout of the tours with values in a standard space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J.P854
open CriticalFK.P470
open S05 S07 S44 P470

/-! ### A readout with values in a standard space -/

abbrev Rs : Type := MarkedD × (ℕ → ℂ × ℂ × ℝ × ℝ × ℝ≥0) × (ℕ → Option (ℝ≥0 × ℝ≥0))
abbrev dn (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n
def jr (p : CutSample) : Rs :=
  (p.1, fun n => (p.2.full (dn n), p.2.trunk (dn n), p.2.driver (dn n), p.2.force (dn n), p.2.clock (dn n)), p.2.excursion)

theorem sep_rs : Sep Rs := by
  have h1 := P155.marked_standard
  have h2 : StandardBorelSpace (Option (ℝ≥0 × ℝ≥0)) := IGBlueprint.Lib.N79_1Std.option_standard
  have a1 : StandardBorelSpace (ℝ × ℝ≥0) := inferInstance
  have a2 : StandardBorelSpace (ℝ × ℝ × ℝ≥0) := inferInstance
  have a3 : StandardBorelSpace (ℂ × ℝ × ℝ × ℝ≥0) := inferInstance
  have a4 : StandardBorelSpace (ℂ × ℂ × ℝ × ℝ × ℝ≥0) := inferInstance
  have a5 : StandardBorelSpace (ℕ → ℂ × ℂ × ℝ × ℝ × ℝ≥0) := StandardBorelSpace.pi_countable
  have a6 : StandardBorelSpace (ℕ → Option (ℝ≥0 × ℝ≥0)) := StandardBorelSpace.pi_countable
  exact (Sep.of _).prod ((Sep.of _).prod (Sep.of _))

theorem measurable_jr : Measurable jr := by
  have hm : Measurable fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock,
      g.complete, g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
      decide (Continuous g.driver), decide (Continuous g.force)) := comap_measurable _
  have h1 : Measurable fun g : Geometry => g.full := measurable_fst.comp hm
  have h2 : Measurable fun g : Geometry => g.trunk := measurable_snd.fst.comp hm
  have h3 : Measurable fun g : Geometry => g.driver := measurable_snd.snd.fst.comp hm
  have h4 : Measurable fun g : Geometry => g.force := measurable_snd.snd.snd.fst.comp hm
  have h5 : Measurable fun g : Geometry => g.clock := measurable_snd.snd.snd.snd.fst.comp hm
  have h6 : Measurable fun g : Geometry => g.excursion := measurable_snd.snd.snd.snd.snd.snd.fst.comp hm
  refine measurable_fst.prodMk ((measurable_pi_iff.2 fun n => ?_).prodMk (h6.comp measurable_snd))
  exact ((measurable_pi_apply _).comp (h1.comp measurable_snd)).prodMk (((measurable_pi_apply _).comp (h2.comp measurable_snd)).prodMk
    (((measurable_pi_apply _).comp (h3.comp measurable_snd)).prodMk (((measurable_pi_apply _).comp (h4.comp measurable_snd)).prodMk
      ((measurable_pi_apply _).comp (h5.comp measurable_snd)))))

theorem geo_ext {g g' : Geometry} (h1 : g.full = g'.full) (h2 : g.trunk = g'.trunk) (h3 : g.driver = g'.driver) (h4 : g.force = g'.force)
    (h5 : g.clock = g'.clock) (h6 : g.complete = g'.complete) (h7 : g.excursion = g'.excursion) : g = g' := by
  cases g; cases g'; dsimp only at *; subst_vars; rfl

/-- A tour is known from the readout. -/
theorem jr_inj {p p' : CutSample} {h h' : HField} (T : IsTour h p.2) (S : Steady p.2) (T' : IsTour h' p'.2) (S' : Steady p'.2) (e : jr p = jr p') :
    p = p' := by
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have k : ∀ n, _ = _ := fun n => congrFun (congrArg (fun q : Rs => q.2.1) e) n
  have c : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {f f' : ℝ≥0 → X}, Continuous f → Continuous f' → (∀ n, f (dn n) = f' (dn n)) → f = f' :=
    fun hf hf' h => Continuous.ext_on hd hf hf' (by rintro _ ⟨n, rfl⟩; exact h n)
  have h5 := c T.clock.1 T'.clock.1 fun n => congrArg (fun q : ℂ × ℂ × ℝ × ℝ × ℝ≥0 => q.2.2.2.2) (k n)
  refine Prod.ext (congrArg (fun q : Rs => q.1) e) (geo_ext (c S.1 S'.1 fun n => congrArg (fun q : ℂ × ℂ × ℝ × ℝ × ℝ≥0 => q.1) (k n))
    (c S.2.1 S'.2.1 fun n => congrArg (fun q : ℂ × ℂ × ℝ × ℝ × ℝ≥0 => q.2.1) (k n))
    (c S.2.2.1 S'.2.2.1 fun n => congrArg (fun q : ℂ × ℂ × ℝ × ℝ × ℝ≥0 => q.2.2.1) (k n))
    (c S.2.2.2 S'.2.2.2 fun n => congrArg (fun q : ℂ × ℂ × ℝ × ℝ × ℝ≥0 => q.2.2.2.1) (k n)) h5 ?_ (congrArg (fun q : Rs => q.2.2) e))
  funext u
  rw [T.complete, T'.complete, h5]

end CriticalFK.P766.J.P854
