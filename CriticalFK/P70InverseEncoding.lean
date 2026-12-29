import CriticalFK.P70Normalization

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

variable {n m : ℕ+} (T : Decorated m) (h : IsColoredSphere T)
  (hc : Fintype.card (Face T.1.val) = 2 * (n : ℕ))

theorem sphereRawDarts_crossed (x : RawSide n) :
    (sphereRawDarts T h hc x).1 ∈ T.2 ↔ ∃ t, x = .inl t := by
  cases x with
  | inr d => simp only [sphereRawDarts_base, (sphereBase_spec T h _).2, Sum.inr.injEq,
      Sum.inr_ne_inl, exists_false]
  | inl x =>
    rcases x with ⟨d, b⟩
    cases b
    · simp [sphereRawDarts_blue, (sphereBlue_spec T h _).2.1]
    · simp [sphereRawDarts_red, (sphereRed_spec T h _).2.1]

theorem sphereRoot_blue : root m = sphereBlue T h (faceOf T.1 (root m)) := by
  apply sphereBlue_unique T h _ _ rfl
  · apply ((sphereColor_spec T h).1.2 (root m)).mpr
    rw [(sphereColor_spec T h).2.1, (sphereColor_spec T h).2.2]
    decide
  · exact (sphereColor_spec T h).2.1

theorem sphereRawDarts_root : sphereRawDarts T h hc (.inl (root n, false)) = root m := by
  rw [sphereRawDarts_blue, sphereDartLabel_root, ← sphereRoot_blue]

def inverseEncoding : OccurrenceEncoding (inverseDecorated T h hc) T :=
  (inverseRawEncoding T h hc).toOccurrence ((inverseRawEncoding T h hc).planar hc)
    (fun a => by
      have he := sphereRawDarts_crossed T h hc ((sphereRawDarts T h hc).symm a)
      rw [Equiv.apply_symm_apply] at he
      exact he)
    (by
      change (sphereRawDarts T h hc).symm (root m) = .inl (root n, false)
      exact (sphereRawDarts T h hc).symm_apply_eq.mpr (sphereRawDarts_root T h hc).symm)

#print axioms inverseEncoding
end CriticalFK.P70
