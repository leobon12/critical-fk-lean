import CriticalFK.S49Statements1
import CriticalFK.S49Statements2
import CriticalFK.S49Statements4
import CriticalFK.S08StatementsPalm

/-! S49, glue: the cut of the critical sphere along a loop, `S08.P5_9`, from the packets of part E. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped ENNReal
namespace CriticalFK.S49

/-- The loops of the two-ended sphere with the product law and its constant. -/
theorem pair_of (h1 : E3_transfer) (h2 : E3_product) (h3 : E4_constant) :
    ∃ J, SphereCut J ∧ InsideFree J ∧ PairLaw (1 / Real.pi ^ 2) J := by
  obtain ⟨J, hJ, hf⟩ := h1
  obtain ⟨C, hC, hp⟩ := h2 J hJ hf
  exact ⟨J, hJ, hf, h3 J C hJ hC hp ▸ hp⟩

/-- By uniqueness every law of a cut of the sphere has the product law and a free inside. -/
theorem pair_every (h1 : E3_transfer) (h2 : E3_product) (h3 : E4_constant) (hu : Cut_unique) (hs : SFinite twoEnded) :
    ∀ J, SphereCut J → InsideFree J ∧ PairLaw (1 / Real.pi ^ 2) J := by
  intro J hJ
  obtain ⟨J', hJ', hf, hp⟩ := pair_of h1 h2 h3
  have : J = J' := hu deletedPlane pole (Or.inr ⟨rfl, rfl⟩) twoEnded whole around J J' hs inferInstance hJ hJ'
  exact this ▸ ⟨hf, hp⟩

/-- **`S08.CriticalCutIdentity`** from the packets. -/
theorem cut_identity (h1 : E3_transfer) (h2 : E3_product) (h3 : E4_constant) (h4 : E5_cut) (h5 : E5_identity) : S08.CriticalCutIdentity := by
  obtain ⟨J, hJ, -, hp⟩ := pair_of h1 h2 h3
  exact h5 (h4 ⟨J, hJ, hp⟩)

/-- **`S08.P5_9`** from the packets. -/
theorem P5_9_of (h1 : E3_transfer) (h2 : E3_product) (h3 : E4_constant) (h4 : E5_cut) (h5 : E5_identity) (h6 : E5_scaled) (h7 : E5_class) :
    S08.P5_9 :=
  have h := cut_identity h1 h2 h3 h4 h5
  ⟨h, h6 h, h7⟩

end CriticalFK.S49
