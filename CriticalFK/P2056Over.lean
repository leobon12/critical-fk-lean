import CriticalFK.P2056Mate
import CriticalFK.P2036Law

/-! P2056, part 2: **the moved exploration w and the second one, r', have the same signed field, central wall, root point and callers** (`base_over`), and one real field on U (`real_eq`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2056
open S10 S11
open K13 (Met caller quantum Data)
open P1853 (baseOf)
open P1832 (Tour)
open P1864 (signs)
open P1991 (Known MovedBase)
open P1998 (MovedEnds MovedFields)
open P1993 (Moved)
open P1552 (Full Visits)

theorem base_of {z a : ℂ} {V O : Window} {n : ℕ} {D D' : Data} (E : MovedEnds z a V O n D D') : MovedBase z a D D' := by
  refine ⟨E.field,?_⟩
  have h := E.root
  by_cases hi : z = 0 ∧ a = 1
  · rw [ite_eq_left hi] at h
    obtain ⟨rfl,rfl⟩ := hi
    rw [h, (P1998.ends_one.1 E).field, P701.affine_id, preimage_id]
  · rwa [ite_eq_right hi] at h

/-- The callers of a field are known at their own number. -/
def Own (J : AuxiliaryField) : Prop := ∃ L, P223.GoodJ J ∧ P223.LiftGood L J

theorem own_wall {D : Data} (h : Own D.1.1.1) {n : ℕ} (hn : Met D.1 n) : ∃ W, comparisonWalls D.1.1.1 (callerIndex n).1 = some W ∧ WallParity false W := by
  obtain ⟨L,h1,h2⟩ := h
  have hB : P223.GoodB L (K13.alone D.1).1 := ⟨fun _ => h1,fun _ => h2⟩
  obtain ⟨c1,c2,-,-⟩ := (P223.cand_iff (d := K13.depth) hB (0,n)).1 hn.1.1
  obtain ⟨W,hW⟩ := Option.ne_none_iff_exists'.1 c1
  have e : P223.cwall ((K13.alone D.1).1.scalar 0) (callerIndex n).1 = W := by simp only [P223.cwall, selectedWall]; rw [hW]; rfl
  rw [e] at c2
  exact ⟨W,hW,c2⟩

/-- **One base.** -/
theorem base_over {z a : ℂ} {V O : Window} {n : ℕ} {t : ℝ} {r r' w : Full} {A : Visits} (h' : Known (r'.1.1,r'.2)) (o : Own r'.2.1.1.1)
    (E : MovedEnds z a V O n r.2 r'.2) (M : Moved t z a r w) (T : P1552.Tour w A) : P1853.Over (r'.1.1,r'.2) (w.1.1,w.2) := by
  have hs : r'.2.1.1.1 = w.2.1.1.1 := E.field.trans M.signed.symm
  refine ⟨hs,?_⟩
  by_cases hi : z = 0 ∧ a = 1
  · have h1 := E.root; have h2 := M.root
    rw [ite_eq_left hi] at h1 h2
    exact h1.trans h2.symm
  · have h1 := E.root; have h2 := M.root
    rw [ite_eq_right hi] at h1 h2
    obtain ⟨R,a1,a2,-⟩ := h'.shown.central
    obtain ⟨b1,-,b3,-⟩ := T.1.roots true
    obtain ⟨S,c1,c2⟩ := own_wall (hs ▸ o) b1
    rw [b3] at c1
    have a1' : comparisonWalls r'.2.1.1.1 r'.2.1.1.2.2.1 = some R := a1
    have c1' : comparisonWalls w.2.1.1.1 w.2.1.1.2.2.1 = some S := c1
    have e : R.loop.trace = S.loop.trace := by
      have e1 : wallTrace (comparisonWalls r'.2.1.1.1) r'.2.1.1.2.2.1 = R.loop.trace := by unfold wallTrace; rw [a1']
      have e2 : wallTrace (comparisonWalls w.2.1.1.1) w.2.1.1.2.2.1 = S.loop.trace := by unfold wallTrace; rw [c1']
      rw [← e1, ← e2]; exact h1.trans h2.symm
    exact P1853.slot_unique (J := r'.2.1.1.1) h'.seen.nice a1' a2 (by rw [hs]; exact c1') c2 e

theorem restrict_add_regular {U : Window} {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ v ∈ (U : Set ℂ), f v = g v) (X : PlaneField) :
    restrictField U (X + regular ⊤ f) = restrictField U (X + regular ⊤ g) := by
  apply Lib.N25_2.fld_ext
  intro φ
  rw [Lib.N2_3R.restrictField_apply le_top, Lib.N2_3R.restrictField_apply le_top]
  change X _ + regular ⊤ f _ = X _ + regular ⊤ g _
  rw [Lib.N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _), Lib.N25_2.regular_apply (hg.locallyIntegrable.locallyIntegrableOn _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ (U : Set ℂ)
  · simp only [h v hv]
  · have h1 : (Lib.N2_3R.incl U ⊤ φ) v = φ v := by simp [Lib.N2_3R.incl, TestFunction.monoCLM_apply]
    have h0 : φ v = 0 := image_eq_zero_of_notMem_tsupport fun hh => hv (φ.tsupport_subset hh)
    rw [Lib.N2_3R.asTest_eq le_top]
    simp only [h1, h0, mul_zero]

/-- **One real field on U.** -/
theorem real_eq {z a : ℂ} {U : Window} {S : Finset ℂ} {ρ : ℝ} {t : ℝ} {r r' w : Full} (h : Known (r.1.1,r.2)) (h' : Known (r'.1.1,r'.2))
    (hS : ∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) (F : MovedFields t z a U S ρ (P1622.fieldsAt r,P1622.fieldsAt r')) (M : Moved t z a r w) :
    restrictField U r'.2.1.1.2.1 = restrictField U w.2.1.1.2.1 := by
  obtain ⟨-,f,⟨f1,-,f3⟩,f4⟩ := F
  have e1 : r.2.1.1.2.1 = (P1622.fieldsAt r).1 := h.shown.real
  have e2 : r'.2.1.1.2.1 = (P1622.fieldsAt r').1 := h'.shown.real
  rw [M.real, e2, show (P1622.fieldsAt r').1 = _ from rfl]
  refine (f4 U hS).trans ?_
  rw [e1]
  exact restrict_add_regular f1.continuous continuous_const f3 _

end CriticalFK.P2056
#print axioms CriticalFK.P2056.base_over
#print axioms CriticalFK.P2056.real_eq
