import CriticalFK.P1877Fields
import CriticalFK.P1877Defs
import CriticalFK.P1870Mul

/-! P1877: the pairings with finitely many recipes (`Pairings`). The pairing with a placed recipe is a function of the field read in the
ring of the shell (conformal invariance; constants have pairing 0), the same function for all shells; one random variable is tight. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

/-- The shift of a recipe as a test in the ring. -/
def ringTest (r : S18.Recipe) (h : RecipeOK r) : Test shellWindow :=
  ⟨r.shift, recipe_smooth h, h.2.2.1.sub (h.2.2.2.1.mul_left (f := fun _ => r.height)), fun w hw => by
    have h1 := h.2.2.2.2.2 hw
    have h2 := disjoint_left.1 h.2.2.2.2.1 hw
    rw [mem_ball_zero_iff] at h1
    rw [mem_closedBall_zero_iff, not_le] at h2
    exact ⟨h2, h1.trans (by norm_num [shellGeometry])⟩⟩

/-- The pairing with a placed recipe is read in the ring. -/
theorem pairing_read (r : S18.Recipe) (h : RecipeOK r) {s : S15.Shell} (hs : 0 < s.radius) (τ : ℝ) (F : FieldPair)
    (hc : HasCompactSupport (r.placed s)) :
    pairing (r.placed s) F.1 = (S15.zoomPair shellWindow s.center s.radius τ F.1 F.2).1 (dirTest (ringTest r h)) := by
  have hne : (s.radius : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let g : Test ⊤ := ⟨r.placed s, P569.placed_smooth h s, hc, fun _ _ => trivial⟩
  let A : ℂ → ℂ := fun w => s.center + s.radius * w
  let G : ℂ → ℂ := fun y => (y - s.center) / s.radius
  have hAG : ∀ y, A (G y) = y := fun y => by simp only [A, G]; field_simp; ring
  have hGA : ∀ w, G (A w) = w := fun w => by simp only [A, G]; field_simp; ring
  have dA : ∀ w, deriv A w = s.radius := fun w => by simp [A]
  have dG : ∀ y, deriv G y = (s.radius : ℂ)⁻¹ := fun y => by simp [G, deriv_div_const]
  have key : ∀ y, dirTest g y = (s.radius⁻¹)^2 * dirTest (ringTest r h) (G y) := fun y => by
    rw [MoT.S03J1.dirTest_neg, MoT.S03J1.dirTest_neg]
    have h1 := Lib.N24_3.negLap_comp_local (U := univ) (V := univ) isOpen_univ isOpen_univ (f := r.shift) (G := G)
      ((recipe_smooth h).of_le (by simp)).contDiffOn (by fun_prop) (mapsTo_univ _ _) (mem_univ y)
    rw [dG, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le] at h1
    exact h1
  have hp : Lib.N21_2Fin.IsPush A shellWindow (dirTest (ringTest r h)) (dirTest g) := by
    refine ⟨fun y hy => ?_, fun w _ => ?_⟩
    · rw [key, image_eq_zero_of_notMem_tsupport (fun h' => hy ⟨G y, (dirTest (ringTest r h)).tsupport_subset h', hAG y⟩), mul_zero]
    · rw [key, hGA, dA, Complex.norm_real, Real.norm_of_nonneg hs.le]; field_simp
  change F.1 (dirTest g) = shift (MoT.S03F1.comp shellWindow A F.1) _ (dirTest (ringTest r h))
  rw [P02.shift_apply, MoT.S03J1.int_dir, mul_zero, add_zero]
  exact (MoT.S06P3.comp_eval (P519.zoom_conf shellWindow s.center hs) hp F.1).symm

/-- **`Pairings`.** -/
theorem Pairings_of {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) : Pairings x := by
  intro n r hr η hη
  have hfin : IsFiniteMeasure (fieldLaw x) := by
    rcases law_cases hx with h | h
    · rw [h]; infer_instance
    · infer_instance
  let X : Fin n → S15.LocalPair shellWindow → ℝ := fun α P => P.1 (dirTest (ringTest (r α) (hr α)))
  have hX : ∀ α, Measurable (X α) := fun α => (Lib.N25_2.measurable_eval _).comp measurable_fst
  let R : ℕ → Set (S15.LocalPair shellWindow) := fun k => {P | ∀ α, X α P ≤ k}
  have hR : ∀ k, MeasurableSet (R k) := fun k => by
    simp only [R, ofPred_forall]
    exact .iInter fun α => measurableSet_le (hX α) measurable_const
  let Q : FieldPair → S15.LocalPair shellWindow := fun F => S15.zoomPair shellWindow 10 1 0 F.1 F.2
  have hQ : Measurable Q := P519.zoomPair_measurable shellWindow 10 one_pos 0
  have hlim := tendsto_measure_iInter_atTop (μ := fieldLaw x) (s := fun k => Q ⁻¹' (R k)ᶜ)
    (fun k => (hQ (hR k).compl).nullMeasurableSet) (fun k l hkl F hF h => hF fun α => (h α).trans (by exact_mod_cast hkl))
    ⟨0, measure_ne_top _ _⟩
  have h0 : ⋂ k, Q ⁻¹' (R k)ᶜ = ∅ := by
    refine eq_empty_of_forall_notMem fun F hF => ?_
    have : ∃ k : ℕ, ∀ α, X α (Q F) ≤ k := by
      obtain ⟨B, hB⟩ := (Set.finite_range fun α => X α (Q F)).bddAbove
      obtain ⟨k, hk⟩ := exists_nat_ge B
      exact ⟨k, fun α => (hB ⟨α, rfl⟩).trans hk⟩
    obtain ⟨k, hk⟩ := this
    exact mem_iInter.1 hF k hk
  rw [h0, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  refine ⟨R k, k, hR k, hk.le, fun c hc => Eventually.of_forall fun F hF α => ?_⟩
  rw [pairing_read (r α) (hr α) (P1450.radius_pos c) ((actualShell c).label * Real.log 2) F (placed_support (hr α) hc).1]
  exact hF α

end CriticalFK.P1877
