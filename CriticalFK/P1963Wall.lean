import CriticalFK.P1963Read
import CriticalFK.P1963Kern
import CriticalFK.P1170
import CriticalFK.P1964Walls

/-! P1963, part 7: **the two centred fields of a wall** (`cen`), and their law at a fixed good wall (`cen_law`): independent, free, a function of the loop. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open LQGMetric (ZBAdmissible)
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 P1942
open ST3 (Loop)

/-- Fields on all finite unions of rational balls. -/
abbrev Parts := ∀ F : Finset (ℕ × ℕ), Fld (P202.fb F)

/-- The parts of a field on the side `sideDomain l.1 l.2`, without its constant d. -/
def parts (l : Loop × Bool) {U : Window} (d : ℝ) (T : Fld U) : Parts := fun F =>
  if l ∈ Adm F then shift (restrictField (P202.fb F) T) (-d) else 0

/-- The law of these parts, for the free field. -/
def partLaw (l : Loop × Bool) : Measure Parts := (gffLaw (sideWin l.1 l.2) fun _ => 0).map (parts l 0)

/-- The side c of a wall: `true` is the side of infinity. -/
def sideOf (W : S10.Wall) (c : Bool) : Side := if decide (pole ∈ W.left) = c then .left else .right

theorem parts_measurable (l : Loop × Bool) (U : Window) (d : ℝ) (hU : ∀ F, l ∈ Adm F → P202.fb F ≤ U) : Measurable (parts l d : Fld U → Parts) := by
  refine measurable_pi_iff.2 fun F => ?_
  unfold parts
  split_ifs with h
  · exact Lib.N25_2.measurable_shiftMap.comp ((Lib.N2_3R.measurable_restrictField (hU F h)).prodMk measurable_const)
  · exact measurable_const

theorem sideOf_opp (W : S10.Wall) : sideOf W true = (sideOf W false).opp := by
  unfold sideOf; cases decide (pole ∈ W.left) <;> rfl

theorem side_sideOf {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (c : Bool) : W.side (sideOf W c) = sideDomain W.loop c := by
  have key : W.side (sideOf W true) = sideDomain W.loop true := by
    have hs : pole ∈ W.side (sideOf W true) := by
      by_cases h : pole ∈ W.left
      · rw [show sideOf W true = .left by simp [sideOf, h]]; exact h
      · rw [show sideOf W true = .right by simp [sideOf, h]]; exact ⟨hp, h⟩
    generalize sideOf W true = s at hs ⊢
    have T := P209.sides hW s
    show W.side s = connectedComponentIn W.loop.traceᶜ pole
    exact (T.compA hs).symm
  cases c
  · have T := P209.sides hW (sideOf W false)
    rw [← sideOf_opp, key] at T
    show W.side _ = (W.loop.trace ∪ connectedComponentIn W.loop.traceᶜ pole)ᶜ
    rw [compl_union]
    ext z
    have h1 : z ∈ W.side (sideOf W false) ∪ sideDomain W.loop true ↔ z ∈ W.loop.traceᶜ := by rw [T.union]
    have h2 : z ∈ W.side (sideOf W false) → z ∉ sideDomain W.loop true := fun a b => T.disj.le_bot ⟨a, b⟩
    change z ∈ _ ↔ z ∈ W.loop.traceᶜ ∧ z ∉ sideDomain W.loop true
    rw [← h1]
    constructor
    · exact fun h => ⟨.inl h, h2 h⟩
    · rintro ⟨h | h, k⟩
      exacts [h, absurd h k]
  · exact key

theorem window_sideOf {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (c : Bool) : sideWindow W (sideOf W c) = sideWin W.loop c := by
  unfold sideWindow sideWin; rw [side_sideOf hW hp]

/-- The two centred fields at a wall. -/
def cen (W : S10.Wall) (h : PlaneField) : Bool → Parts := fun c => parts (W.loop,c) (W.datum (sideOf W c)) h

theorem adm_le {L : Loop} (h : L.IsSimple) (hp : pole ∉ L.trace) {c : Bool} {F : Finset (ℕ × ℕ)} (hF : (L,c) ∈ Adm F) : P202.fb F ≤ sideWin L c :=
  (P202.fb_sub_kb F).trans ((adm_iff h hp c).1 hF)

theorem parts_restrict {l : Loop × Bool} {U : Window} (hU : ∀ F, l ∈ Adm F → P202.fb F ≤ U) (d : ℝ) (h : PlaneField) :
    parts l d (restrictField U h) = parts l d h := by
  funext F; unfold parts
  split_ifs with hF
  · rw [P02.restrictField_restrict (hU F hF) le_top]
  · rfl

theorem parts_shift {l : Loop × Bool} {U : Window} (hU : ∀ F, l ∈ Adm F → P202.fb F ≤ U) (a d : ℝ) (T : Fld U) : parts l (a + d) (shift T d) = parts l a T := by
  funext F; unfold parts
  split_ifs with hF
  · rw [P54.restrict_shift (hU F hF)]
    refine DFunLike.ext _ _ fun φ => ?_
    rw [P02.shift_apply, P02.shift_apply, P02.shift_apply]; ring
  · rfl

theorem side_admissible {L : Loop} (h : L.IsSimple) (hp : pole ∉ L.trace) (c : Bool) : ZBAdmissible (sideWin L c) := by
  rw [← window_wallOf]
  exact P202.admissible_of_dirichlet (P202.side_dirichlet (wallOf_valid h hp) hp (sd c))

/-- With any constant the centred parts have the same law. -/
theorem part_law {L : Loop} (h : L.IsSimple) (hp : pole ∉ L.trace) (c : Bool) (d : ℝ) :
    (gffLaw (sideWin L c) fun _ => d).map (parts (L,c) d) = partLaw (L,c) := by
  have hU : ∀ F, (L,c) ∈ Adm F → P202.fb F ≤ sideWin L c := fun F hF => adm_le h hp hF
  have m : Measurable fun k : Fld (sideWin L c) => shift k d := Lib.N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  have e : (gffLaw (sideWin L c) fun _ => d) = (gffLaw (sideWin L c) fun _ => 0).map fun k => shift k d := by
    ext s hs
    rw [Measure.map_apply m hs]
    exact P205.gffLaw_const (side_admissible h hp c) d hs
  rw [e, Measure.map_map (parts_measurable _ _ _ hU) m]
  unfold partLaw
  congr 1; funext T
  have := parts_shift hU 0 d T
  rwa [zero_add] at this

theorem partLaw_prob {L : Loop} (h : L.IsSimple) (hp : pole ∉ L.trace) (c : Bool) : IsProbabilityMeasure (partLaw (L,c)) := by
  have := P202.isProbability_gff (side_admissible h hp c) 0
  exact (Measure.isProbabilityMeasure_map_iff (parts_measurable _ _ _ fun F hF => adm_le h hp hF).aemeasurable).2 inferInstance

theorem cen_measurable_at (W : S10.Wall) : Measurable (cen W) :=
  measurable_pi_iff.2 fun _ => parts_measurable _ ⊤ _ fun _ _ => le_top

/-- **The two centred fields at a good wall.** -/
theorem cen_law {W : S10.Wall} {M : Measure PlaneField} (h : P1170.GoodWall W M) : M.map (cen W) = Measure.pi fun c => partLaw (W.loop,c) := by
  obtain ⟨hW, hp, hM⟩ := h
  have hP (s : Side) : IsProbabilityMeasure (gffLaw (sideWindow W s) (fun _ => W.datum s)) :=
    P202.isProbability_gff (P202.admissible_of_dirichlet (P202.side_dirichlet hW hp s)) _
  have i := fun c => partLaw_prob hW.1 hp c
  refine pi_bool (cen_measurable_at W) ?_
  have hj := P1127.map_sides (hP _) (hP _) hM (sideOf W false)
  rw [← sideOf_opp] at hj
  have hU : ∀ c F, (W.loop,c) ∈ Adm F → P202.fb F ≤ sideWindow W (sideOf W c) := fun c F hF => by rw [window_sideOf hW hp]; exact adm_le hW.1 hp hF
  have mp : ∀ c, Measurable (parts (W.loop,c) (W.datum (sideOf W c)) : Fld (sideWindow W (sideOf W c)) → Parts) := fun c => parts_measurable _ _ _ (hU c)
  have hl : ∀ c, (gffLaw (sideWindow W (sideOf W c)) fun _ => W.datum (sideOf W c)).map (parts (W.loop,c) (W.datum (sideOf W c))) = partLaw (W.loop,c) := by
    intro c
    generalize W.datum (sideOf W c) = d
    rw [window_sideOf hW hp]
    exact part_law hW.1 hp c d
  have hj2 := congrArg (Measure.map (Prod.map (parts (W.loop,false) (W.datum (sideOf W false))) (parts (W.loop,true) (W.datum (sideOf W true))))) hj
  have := hP (sideOf W false)
  have := hP (sideOf W true)
  rw [← Measure.map_prod_map _ _ (mp false) (mp true), hl, hl,
    Measure.map_map ((mp false).prodMap (mp true)) ((P1170.measurable_side W _).prodMk (P1170.measurable_side W _))] at hj2
  rw [← hj2]
  congr 1; funext k
  exact Prod.ext (parts_restrict (hU false) _ k).symm (parts_restrict (hU true) _ k).symm

end CriticalFK.P1963
