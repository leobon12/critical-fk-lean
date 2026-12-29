import CriticalFK.P801Defs
import CriticalFK.P1150Reduce
import IGBlueprint.Lib.N25_2Pin

/-! The integer shift of an aligned pair is read from the fields outside any
test window compactly contained in the overlap. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1150
open S10 P801

/-- The event that the two fields differ by `j` periods on the overlap. -/
def shiftSet (U V O : Window) (j : ℤ) : Set (Fld U × Fld V) :=
  {p | restrictField O p.2 = P38.fieldHeightEquiv O ((j : ℝ) * commonPeriod) (restrictField O p.1)}

theorem diff_nonempty {O D : Window} (hO : Bornology.IsBounded (points O))
    (hne : (points O).Nonempty) (hD : closure (points D) ⊆ points O) :
    (points O \ closure (points D)).Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hn
  have he : points O = closure (points D) := hn.antisymm hD
  have hc : IsClopen (points O) := ⟨he ▸ isClosed_closure, O.isOpen⟩
  rcases isClopen_iff.1 hc with h | h
  · exact hne.ne_empty h
  · exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ hO)

theorem eq_meas {Ω : Type} (m : MeasurableSpace Ω) {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | f ω = g ω + a} :=
  measurableSet_eq_fun hf (hg.add_const a)

theorem shift_read {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U V O : Window}
    (hOU : O ≤ U) (hOV : O ≤ V) (hO : Bornology.IsBounded (points O)) (hne : (points O).Nonempty)
    {h : Ω → Fld U} {k : Ω → Fld V} {G : Set Ω}
    (hal : ∀ᵐ ω ∂P, ω ∈ G → Nonempty (AlignedRealLift U V O (h ω) (k ω))) (j : ℤ)
    (D : Window) (hD : closure (points D) ⊆ points O) :
    ∃ B : Set Ω, MeasurableSet[ext h k D] B ∧
      (G ∩ {ω | (h ω, k ω) ∈ shiftSet U V O j} : Set Ω) =ᵐ[P] (G ∩ B : Set Ω) := by
  let R : Window := ⟨points O \ closure (points D), O.isOpen.sdiff isClosed_closure⟩
  obtain ⟨φ, hφ⟩ := Lib.N25_2Pin.exists_mass_one (V := R) (diff_nonempty hO hne hD)
  have hφ' : ∫ z, φ z = 1 := hφ
  have hRO : points R ⊆ points O := sdiff_subset
  have hdis : Disjoint (tsupport φ) (points D) := by
    refine Set.disjoint_left.2 fun z hz hzD => ?_
    exact (φ.tsupport_subset hz).2 (subset_closure hzD)
  let φO : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hRO⟩
  let φU : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, (φ.tsupport_subset.trans hRO).trans hOU⟩
  let φV : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, (φ.tsupport_subset.trans hRO).trans hOV⟩
  have hU : ∀ f : Fld U, restrictField O f φO = f φU := fun f =>
    Lib.N27_4.restrictField_apply_of_coe hOU f φO φU fun _ => rfl
  have hV : ∀ f : Fld V, restrictField O f φO = f φV := fun f =>
    Lib.N27_4.restrictField_apply_of_coe hOV f φO φV fun _ => rfl
  have hval : ∀ (i : ℤ) (f : Fld U) (l : Fld V), (f, l) ∈ shiftSet U V O i →
      l φV = f φU + (i : ℝ) * commonPeriod := by
    intro i f l hs
    have h1 := congrArg (fun T : Fld O => T φO) (show restrictField O l = _ from hs)
    simp only [P38.fieldHeightEquiv_apply, hU, hV] at h1
    rw [show ∫ z, φO z = 1 from hφ', mul_one] at h1
    exact h1
  have m1 : Measurable[ext h k D] fun ω => h ω φU :=
    (exterior_read U D h φU hdis).mono le_sup_left le_rfl
  have m2 : Measurable[ext h k D] fun ω => k ω φV :=
    (exterior_read V D k φV hdis).mono le_sup_right le_rfl
  have hper : commonPeriod ≠ 0 := by
    have := P201.gap_pos
    unfold commonPeriod
    positivity
  refine ⟨{ω | k ω φV = h ω φU + (j : ℝ) * commonPeriod},
    eq_meas (ext h k D) m2 m1 _, ?_⟩
  filter_upwards [hal] with ω hω
  refine propext (and_congr_right fun hG => ⟨fun hs => hval j _ _ hs, fun hs => ?_⟩)
  obtain ⟨a⟩ := hω hG
  have h1 := hval a.shift _ _ a.eq
  have h2 : (a.shift : ℝ) = j := by
    have h3 : k ω φV = h ω φU + (j : ℝ) * commonPeriod := hs
    have h4 : (a.shift : ℝ) * commonPeriod = (j : ℝ) * commonPeriod := by linarith
    exact mul_right_cancel₀ hper h4
  change restrictField O (k ω) = _
  rw [a.eq, h2]

end CriticalFK.P1150
