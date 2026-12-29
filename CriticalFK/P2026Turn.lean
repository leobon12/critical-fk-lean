import CriticalFK.P644FairMaps
import CriticalFK.P644FairImage2

/-! P2026, part 1: symmetries of the marked walls which EXCHANGE the two parities. This is `P644FairSym` with one clause changed (`parity`); the proofs are those of P644.
The case which is used is `quarter` (`P2026Quarter`): J ↦ J + a quarter of the period, all levels raised by 1. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P2026
open S10 P644 P644.Fair

/-- A map `T` of the walls which goes with the field map `J ↦ e J + c₀`. -/
structure Turn where
  e : ℝ
  c₀ : ℝ
  k : ℤ → ℤ
  T : Wall → Wall
  π : Side → Side
  he : e = 1 ∨ e = -1
  hπ : (∀ s, π s = s) ∨ ∀ s, π s = s.opp
  mT : Measurable T
  loop : ∀ W, (T W).loop = W.loop
  valid : ∀ W, W.Valid → (T W).Valid
  side : ∀ W, W.Valid → ∀ s, (T W).side s = W.side (π s)
  parity : ∀ p W, WallParity p W → WallParity (!p) (T W)
  level : ∀ W, 0 ≤ (T W).level ∧ (T W).level < 4
  datum : ∀ W s, (T W).datum s = e * W.datum (π s) + (c₀ + k W.level * commonPeriod)
  inj : InjOn T {W | W.Valid ∧ 0 ≤ W.level ∧ W.level < 4}

namespace Turn
variable (Y : Turn)

theorem invol (s : Side) : Y.π (Y.π s) = s := by
  rcases Y.hπ with h | h
  · rw [h, h]
  · rw [h, h]; cases s <;> rfl

/-- The constant which is added to the lift at one wall. -/
def c (W : Wall) : ℝ := Y.c₀ + Y.k W.level * commonPeriod

/-- The image of a system. -/
def sys (S : WallSystem) : WallSystem := fun n => (S n).map Y.T

/-- The image of a sample. -/
def F (x : WallSample) : WallSample := (act Y.e Y.c₀ x.1, Y.sys x.2)

/-- The image of a counted sample. -/
def G (x : PalmSample) : PalmSample := (Y.F x.1, Y.T x.2)

theorem measurable_sys : Measurable Y.sys := by
  refine measurable_pi_iff.2 fun n => ?_
  have hm := Lib.N34_2.measurable_option_elim (P203.measurable_someWall.comp Y.mT) (none : Option S10.Wall)
  have he : (fun S : WallSystem => Y.sys S n) =
      (fun o : Option S10.Wall => o.elim none (some ∘ Y.T)) ∘ fun S => S n := by
    funext S
    change (S n).map Y.T = (S n).elim none (some ∘ Y.T)
    cases S n <;> rfl
  rw [he]
  exact hm.comp (measurable_pi_apply n)

theorem measurable_F : Measurable Y.F :=
  ((measurable_act _ _).comp measurable_fst).prodMk (Y.measurable_sys.comp measurable_snd)

theorem measurable_G : Measurable Y.G := (Y.measurable_F.comp measurable_fst).prodMk (Y.mT.comp measurable_snd)

theorem sys_eq {S : WallSystem} {n : ℕ} {W : Wall} : Y.sys S n = some W ↔ ∃ V, S n = some V ∧ Y.T V = W :=
  Option.map_eq_some_iff

theorem occurs_sys {S : WallSystem} {W : Wall} : Occurs (Y.sys S) W ↔ ∃ V, Occurs S V ∧ Y.T V = W := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨V, hV, h⟩ := Y.sys_eq.1 hn
    exact ⟨V, ⟨n, hV⟩, h⟩
  · rintro ⟨V, ⟨n, hV⟩, h⟩
    exact ⟨n, Y.sys_eq.2 ⟨V, hV, h⟩⟩

theorem slots (S : WallSystem) (P : ST3.Loop → Prop) :
    {n | ∃ W, Y.sys S n = some W ∧ P W.loop} = {n | ∃ W, S n = some W ∧ P W.loop} := by
  ext n
  constructor
  · rintro ⟨W, hW, h⟩
    obtain ⟨V, hV, rfl⟩ := Y.sys_eq.1 hW
    exact ⟨V, hV, by rwa [Y.loop] at h⟩
  · rintro ⟨V, hV, h⟩
    exact ⟨_, Y.sys_eq.2 ⟨V, hV, rfl⟩, by rwa [Y.loop]⟩

theorem enumerates {S : WallSystem} : Enumerates (Y.sys S) = Enumerates S := by
  funext Γ
  refine propext (forall_congr' fun L => ?_)
  rw [Y.slots S fun l => l = L.val]

theorem unmarked_sys (S : WallSystem) : unmarked (Y.sys S) = unmarked S := by
  unfold unmarked; rw [Y.enumerates]

theorem validSystem {p : Bool} {S : WallSystem} (h : ValidSystem p S) : ValidSystem (!p) (Y.sys S) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun W hW => ?_, fun n m W V hW hV he => ?_, fun ε hε => ?_, fun W V hW hV hn => ?_⟩
  · obtain ⟨V, hV, rfl⟩ := Y.occurs_sys.1 hW
    exact ⟨Y.valid V (h1 V hV).1, Y.parity p V (h1 V hV).2.1, Y.level V⟩
  · obtain ⟨W', hW', rfl⟩ := Y.sys_eq.1 hW
    obtain ⟨V', hV', rfl⟩ := Y.sys_eq.1 hV
    rw [Y.loop, Y.loop] at he
    exact h2 n m W' V' hW' hV' he
  · rw [Y.slots S fun l => ε ≤ l.diameter]; exact h3 ε hε
  · obtain ⟨W', hW', rfl⟩ := Y.occurs_sys.1 hW
    obtain ⟨V', hV', rfl⟩ := Y.occurs_sys.1 hV
    rw [Y.loop, Y.loop] at hn ⊢
    exact h4 W' V' hW' hV' hn

theorem window {W : Wall} (hW : W.Valid) (s : Side) : sideWindow (Y.T W) s = sideWindow W (Y.π s) := by
  unfold sideWindow; rw [Y.side W hW]

theorem chart {W : Wall} (hW : W.Valid) (s : Side) : sideChart (Y.T W) s = sideChart W (Y.π s) := by
  unfold sideChart; rw [Y.side W hW]

/-- The lift at the image of a wall. -/
theorem lift_spec {J : AuxiliaryField} {W : Wall} (hW : W.Valid) {h : PlaneField} (hh : LiftAtWall J W h) :
    LiftAtWall (act Y.e Y.c₀ J) (Y.T W) (mv Y.e (Y.c W) h) := by
  refine ⟨act_lift Y.he Y.c₀ (Y.k W.level) hh.1, fun s => ?_⟩
  rw [Y.chart hW, Y.datum]
  exact mv_trace (P205.sideChart_spec hW (Y.π s)).1 (hh.2 _) _ _

theorem lift_eq {J : AuxiliaryField} {W : Wall} (hW : W.Valid) (hh : LiftAtWall J W (liftAtWall J W)) :
    liftAtWall (act Y.e Y.c₀ J) (Y.T W) = mv Y.e (Y.c W) (liftAtWall J W) :=
  P206.liftAtWall_eq_of_spec (Y.valid W hW) (Y.lift_spec hW hh)

theorem child_iff {S : WallSystem} (hS : ∀ W, Occurs S W → W.Valid) {W V : Wall} (hW : W.Valid)
    (hV : Occurs S V) (s : Side) :
    DirectChild (Y.sys S) (Y.T W) s (Y.T V) ↔ DirectChild S W (Y.π s) V := by
  have ex : ∀ q : Side → Prop, (∃ t, q (Y.π t)) ↔ ∃ t, q t := fun q =>
    ⟨fun ⟨t, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨Y.π t, by rwa [Y.invol]⟩⟩
  unfold DirectChild
  rw [Y.loop, Y.side W hW]
  refine and_congr (iff_of_true (Y.occurs_sys.2 ⟨V, hV, rfl⟩) hV) (and_congr_right fun _ => not_congr ?_)
  constructor
  · rintro ⟨X', hX', h1, h2, h3⟩
    obtain ⟨X, hX, rfl⟩ := Y.occurs_sys.1 hX'
    simp only [Y.loop, Y.side X (hS X hX)] at h1 h2 h3
    exact ⟨X, hX, h1, h2, (ex fun t => V.loop.trace ⊆ X.side t ∧ X.side t ⊆ W.side (Y.π s)).1 h3⟩
  · rintro ⟨X, hX, h1, h2, h3⟩
    refine ⟨Y.T X, Y.occurs_sys.2 ⟨X, hX, rfl⟩, ?_⟩
    simp only [Y.loop, Y.side X (hS X hX)]
    exact ⟨h1, h2, (ex fun t => V.loop.trace ⊆ X.side t ∧ X.side t ⊆ W.side (Y.π s)).2 h3⟩

/-- The carpets on the two sides are carried along. -/
theorem carpet {S : WallSystem} (hS : ∀ W, Occurs S W → W.Valid) {W : Wall} (hW : W.Valid) (s : Side) :
    sideCarpet (Y.sys S) (Y.T W) s = sideCarpet S W (Y.π s) := by
  unfold sideCarpet
  rw [Y.side W hW]
  congr 1
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨V', hV', t, ht, hz⟩
    obtain ⟨V, hV, rfl⟩ := Y.occurs_sys.1 hV'.1
    rw [Y.side V (hS V hV)] at ht hz
    exact ⟨V, (Y.child_iff hS hW hV s).1 hV', _, ht, hz⟩
  · rintro ⟨V, hV, t, ht, hz⟩
    refine ⟨Y.T V, (Y.child_iff hS hW hV.1 s).2 hV, Y.π t, ?_⟩
    rw [Y.side V (hS V hV.1), Y.invol]
    exact ⟨ht, hz⟩

theorem isSome_sys (S : WallSystem) (n : ℕ) : (Y.sys S n).isSome = (S n).isSome := Option.isSome_map

/-- The counting measure of the image. -/
theorem campbell (Q : Measure WallSample) : wallCampbell (Q.map Y.F) = (wallCampbell Q).map Y.G := by
  have hm := Y.measurable_F
  have hs : ∀ n, MeasurableSet {x : WallSample | (x.2 n).isSome} := fun n =>
    measurable_snd (P203.measurableSet_wallSlot n)
  have hq : ∀ n, Measurable fun x : WallSample => ((x, selectedWall x.2 n) : PalmSample) :=
    fun n => measurable_id.prodMk ((P203.measurable_selectedWall n).comp measurable_snd)
  unfold wallCampbell
  rw [Measure.map_sum Y.measurable_G.aemeasurable]
  congr 1
  funext n
  rw [Measure.restrict_map hm (hs n), Measure.map_map (hq n) hm, Measure.map_map Y.measurable_G (hq n)]
  have e : Y.F ⁻¹' {x : WallSample | (x.2 n).isSome} = {x : WallSample | (x.2 n).isSome} := by
    ext x
    show (Y.sys x.2 n).isSome ↔ (x.2 n).isSome
    rw [Y.isSome_sys]
  rw [e]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (hs n)] with x hx
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 hx
  refine Prod.ext rfl ?_
  show selectedWall (Y.sys x.2) n = Y.T (selectedWall x.2 n)
  simp [sys, selectedWall, hV]

end Turn
end CriticalFK.P2026
