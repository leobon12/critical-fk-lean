import CriticalFK.P1246Plan
import CriticalFK.P209Half
import CriticalFK.P209SideMeas
import CriticalFK.P781Sets

/-! P1321: a measurable version of `P1225.Annulus`. For valid walls, the closure of a side of `A` lies in a
side of `B` iff the loops are disjoint and no rational point is in the side of `A` and in the opposite side
of `B`. A closed set lies in a side of a direct child iff it lies in a side of any wall inside
(`P209.exists_child`), so the failure event is a countable combination of such conditions. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1321
open S10 P801 P1018 P1065

/-- The countable form of `closure (A.side t) ⊆ B.side r`. -/
def In (A : Wall) (t : Side) (B : Wall) (r : Side) : Prop :=
  Disjoint A.loop.trace B.loop.trace ∧ ¬ P209.Meet (A.side t) (B.side r.opp)

theorem in_sub {A B : Wall} {t r : Side} (hA : A.Valid) (hB : B.Valid) :
    ¬ P209.Meet (A.side t) (B.side r.opp) ↔ A.side t ⊆ B.side r := by
  rw [P209.not_meet (P209.sides hA t).openA (P209.sides hB r).openB,
    P209.sub_iff hB (P209.sides hA t).openA]

theorem in_iff {A B : Wall} {t r : Side} (hA : A.Valid) (hB : B.Valid) :
    In A t B r ↔ closure (A.side t) ⊆ B.side r := by
  have a := P209.sides hA t
  have b := P209.sides hB r
  unfold In
  rw [in_sub hA hB, a.closureA]
  constructor
  · rintro ⟨h1, h2⟩
    refine union_subset h2 fun x hx => ?_
    have h3 : x ∈ closure (B.side r) := closure_mono h2 (a.clA hx)
    rw [b.closureA] at h3
    exact h3.resolve_right fun h => h1.le_bot ⟨hx, h⟩
  · intro h
    exact ⟨(b.disjA.mono_left (subset_union_right.trans h)), subset_union_left.trans h⟩

theorem isOpen_disjoint : IsOpen {p : ST3.Loop × ST3.Loop | Disjoint p.1.trace p.2.trace} := by
  have h1 : IsClosed {x : (ST3.Loop × ST3.Loop) × ST3.Sphere | x.2 ∈ x.1.1.trace ∧ x.2 ∈ x.1.2.trace} :=
    (P781.isClosed_trace.preimage
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
    (P781.isClosed_trace.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have h2 := (isClosedMap_fst_of_compactSpace _ h1).isOpen_compl
  convert h2 using 1
  ext p
  simp only [mem_compl_iff, mem_image, mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right,
    not_exists, disjoint_left, not_and]

section
variable {Ω : Type} [MeasurableSpace Ω] {A B : Ω → Wall}

theorem measurableSet_in (hA : Measurable A) (hB : Measurable B) (t r : Side) :
    MeasurableSet {ω | In (A ω) t (B ω) r} := by
  let := P12.loop_secondCountable
  refine MeasurableSet.inter ?_ (MeasurableSet.compl ?_)
  · exact ((P209.measurable_loop.comp hA).prodMk (P209.measurable_loop.comp hB))
      isOpen_disjoint.measurableSet
  · have e : {ω | P209.Meet ((A ω).side t) ((B ω).side r.opp)} =
        ⋃ n, A ⁻¹' {W | pt (S10.rationalPoint n) ∈ W.side t} ∩
          B ⁻¹' {W | pt (S10.rationalPoint n) ∈ W.side r.opp} := by
      ext ω
      simp only [mem_iUnion]
      exact Iff.rfl
    change MeasurableSet {ω | P209.Meet ((A ω).side t) ((B ω).side r.opp)}
    rw [e]
    exact MeasurableSet.iUnion fun n =>
      (hA (P209.measurableSet_side _ t)).inter (hB (P209.measurableSet_side _ r.opp))

end

/-- The countable form of `P1225.Annulus`. -/
def Ann (S : WallSystem) (W : Wall) (s : Side) (V : Wall) (r : Side) (g : ℝ) : Prop :=
  In V r W s → 2 * heightGap ≤ |g| →
    ∃ n u, (S n).isSome ∧ In (selectedWall S n) u W s ∧ In V r (selectedWall S n) u

theorem ann_iff {S : WallSystem} (hS : ValidSystem false S) {W V : Wall} (hW : Occurs S W)
    (hV : V.Valid) {s r : Side} {g : ℝ} : Ann S W s V r.opp g ↔ P1225.Annulus ⟨S, W, s, V, r, g⟩ := by
  have hWv := (hS.1 W hW).1
  unfold Ann P1225.Annulus
  rw [in_iff hV hWv]
  refine imp_congr_right fun _ => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, u, h1, h2, h3⟩
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 h1
    have e : selectedWall S n = X := by simp [selectedWall, hX]
    rw [e] at h2 h3
    have hXv := (hS.1 X ⟨n, hX⟩).1
    have hne : X.loop ≠ W.loop := fun h => by
      obtain ⟨x, hx⟩ := (P202.trace_connected hXv).nonempty
      exact h2.1.le_bot ⟨hx, h ▸ hx⟩
    obtain ⟨Y, v, hY, hYc, hs⟩ := P209.exists_child hS hW (V := X) (u := u)
      ⟨⟨n, hX⟩, hne, (in_sub hXv hWv).1 h2.2⟩
    exact ⟨Y, v, hYc, hY.2.2, ((in_iff hV hXv).1 h3).trans hs⟩
  · rintro ⟨X, u, h1, h2, h3⟩
    obtain ⟨n, hn⟩ := h1.1
    change S n = some X at hn
    have hXv := (hS.1 X h1.1).1
    have e : selectedWall S n = X := by simp [selectedWall, hn]
    have hi := P209.inn_of_child hS hW h1 h2
    exact ⟨n, u, by simp [hn], e ▸ ⟨hS.2.2.2 X W h1.1 hW hi.2.1, (in_sub hXv hWv).2 h2⟩,
      e ▸ (in_iff hV hXv).2 h3⟩

theorem Gap6_of : CriticalFK.P1246.Gap6 := by
  intro d P hB ho hs hv
  have hw : Measurable d.wall := hB.measurable_wall.mono (hB.base_le.trans hB.full_child.le) le_rfl
  have hX : ∀ n, Measurable fun ω => selectedWall (d.system ω) n := fun n =>
    (P208.measurable_selectedWall n).comp hB.measurable_system
  have hg : Measurable d.gap :=
    (((P202.measurable_datum d.oside).comp ho).add
      ((P1209.shifts_real hs).mul_const commonPeriod)).sub ((P202.measurable_datum d.side).comp hw)
  refine ⟨{ω | Ann (d.system ω) (d.wall ω) d.side (d.other ω) d.oside.opp (d.gap ω)}, ?_, ?_⟩
  · have h1 : ∀ n, MeasurableSet {ω | (d.system ω n).isSome} := fun n =>
      ((measurable_pi_apply n).comp hB.measurable_system) P204.measurableSet_isSome
    have e : {ω | Ann (d.system ω) (d.wall ω) d.side (d.other ω) d.oside.opp (d.gap ω)} =
        {ω | In (d.other ω) d.oside.opp (d.wall ω) d.side}ᶜ ∪
          ({ω | 2 * heightGap ≤ |d.gap ω|}ᶜ ∪ ⋃ (n : ℕ) (u : Side), {ω | (d.system ω n).isSome} ∩
            ({ω | In (selectedWall (d.system ω) n) u (d.wall ω) d.side} ∩
              {ω | In (d.other ω) d.oside.opp (selectedWall (d.system ω) n) u})) := by
      ext ω
      simp only [Ann, mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff, imp_iff_not_or]
    rw [e]
    have : Countable Side := Function.Injective.countable (f := fun s : Side => decide (s = .left))
      (by intro a b; cases a <;> cases b <;> simp)
    refine (measurableSet_in ho hw _ _).compl.union
      ((measurableSet_le measurable_const (continuous_abs.measurable.comp hg)).compl.union
        (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun u => (h1 n).inter
          ((measurableSet_in (hX n) hw _ _).inter (measurableSet_in ho (hX n) _ _))))
  · filter_upwards [hB.valid, hv] with ω a b hG
    exact ann_iff a.1 a.2 (b hG)

#print axioms Gap6_of

end CriticalFK.P1321
