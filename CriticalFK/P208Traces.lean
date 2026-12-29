import CriticalFK.P205Side
import CriticalFK.P205Polar
import CriticalFK.P200Field
import CriticalFK.P208WallIntensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- Conformal transport preserves the total mass of a sufficiently thin sleeve. -/
theorem transportedSleeve_mass {f : SphereMap} {V : Set Sph}
    (hf : Extended f disc V) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, mass (transportedSleeve ⊤ f θ n ψ) = ∫ t, ψ t := by
  filter_upwards [P205.transported hf θ hψ] with n hn
  have h := hn.2 (fun _ => 1)
  have hp := P205.sleeve_polar n hψ (fun _ => 1)
  simp only [mul_one] at hp
  have hi := integral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) P205.prof ψ
  rw [P205.prof_integral, one_mul] at hi
  rw [Measure.volume_eq_prod, hi] at hp
  simpa only [mass, one_mul, mul_one, hp] using h

/-- A common real constant shifts all angular boundary traces by that constant. -/
theorem angularTrace_shift {h : PlaneField} {f : SphereMap} {V : Set Sph}
    {c : ℝ} (hf : Extended f disc V) (hc : AngularTrace h f c) (d : ℝ) :
    AngularTrace (shift h d) f (c + d) := by
  intro θ ψ hψ
  have hm : Tendsto (fun n => mass (transportedSleeve ⊤ f θ n ψ)) atTop
      (𝓝 (∫ t, ψ t)) := tendsto_const_nhds.congr'
        (Filter.EventuallyEq.symm (transportedSleeve_mass hf θ hψ))
  have ht := (hc θ ψ hψ).add (hm.const_mul d)
  simpa only [Lib.N25_2Pin.shift_apply, add_mul] using ht

/-- The common-period quotient supplies an actual level in every retained lift. -/
theorem exists_actualLevel {J : AuxiliaryField} {W : Wall} (hW : W.Valid)
    {h k : PlaneField} (hh : LiftAtWall J W h) (hk : IsRealLift J k) :
    ∃ c, IsActualLevel k W c := by
  have he : reduceField commonPeriod h = reduceField commonPeriod k := hh.1.trans hk.symm
  obtain ⟨j, rfl⟩ := (P200.D6_1a_of.2.2.2.2.1 ⊤ h k).mp he
  refine ⟨integerHeight W.level + (j : ℝ) * commonPeriod, ⟨j, rfl⟩, ?_⟩
  intro s
  have ht := angularTrace_shift (P205.sideChart_spec hW s).1 (hh.2 s)
    ((j : ℝ) * commonPeriod)
  convert ht using 1
  simp only [Wall.datum, sideHeight]
  ring

theorem actualLevel_spec {J : AuxiliaryField} {W : Wall} (hW : W.Valid)
    {h k : PlaneField} (hh : LiftAtWall J W h) (hk : IsRealLift J k) :
    IsActualLevel k W (actualLevel k W) :=
  Classical.epsilon_spec (exists_actualLevel hW hh hk)

/-- The Palm lift certificate holds for every selected physical wall. -/
theorem selected_liftAtWall_of (hb : S10.U6_1b) (hh : S10.U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W →
      LiftAtWall J W (liftAtWall J W) := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hb p).1.2.2.2.2.2.1
  apply (ae_loopIntensity_iff hb hh p
    (fun x => LiftAtWall x.1 x.2 (liftAtWall x.1 x.2)) ?_).mp
  · rw [(hb p).2.2.2.1.2]
    exact Lib.N22_1.ae_map_pred_source_sigmaFinite
      (measurable_fst.fst.prodMk measurable_snd) (hb p).1.2.2.2.2.2.2.1
  · intro J W V h
    simp only [LiftAtWall, sameWall_liftAtWall h, sameWall_sideChart h, sameWall_datum h]

/-- Relative levels of all selected walls are genuine real levels, even at the period cut. -/
theorem selected_actualLevel_of (hb : S10.U6_1b) (hh : S10.U6_1h) (p q : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W V, Occurs (walls p J) W → Occurs (walls q J) V →
      IsActualLevel (liftAtWall J W) V (actualLevel (liftAtWall J W) V) := by
  filter_upwards [selected_liftAtWall_of hb hh p, selected_liftAtWall_of hb hh q,
    (hh q).1.2.2] with J hp hq hv
  intro W V hW hV
  exact actualLevel_spec (hv.1 V hV).1 (hq V hV) (hp W hW).1

end CriticalFK.P208
