import CriticalFK.P266Geometry

/-! P547: a filled copy of the ST1 obligation used inside the no-gap statement. -/

noncomputable section
namespace CriticalFK.P547
open ST1

/-- The exact unbundled existence-and-uniqueness statement behind
`ST4.uniformization`, proved from the completed finite geometry. -/
theorem normalizedUniformization_exists_unique {n : ℕ+}
    (M : PlanarMap n) (x : MarkTriple M.val) :
    ∃! φ : FlagSphere M.val → Sphere, IsNormalized M.val x φ := by
  obtain ⟨f, hf⟩ := P266.exists_normed M
  exact ⟨P266.normed f x, (hf x).1, (hf x).2⟩

/-- A total choice with no theorem about the existence of a uniformization
inside its definition. The fallback is ruled out by the theorem above. -/
def uniformization {n : ℕ+} (M : PlanarMap n) (x : MarkTriple M.val) :
    FlagSphere M.val → Sphere := by
  classical
  exact if h : ∃ φ : FlagSphere M.val → Sphere, IsNormalized M.val x φ
    then h.choose else fun _ => sphereInfinity

theorem uniformization_spec {n : ℕ+} (M : PlanarMap n) (x : MarkTriple M.val) :
    IsNormalized M.val x (uniformization M x) := by
  classical
  unfold uniformization
  rw [dite_eq_left (normalizedUniformization_exists_unique M x).exists]
  exact (normalizedUniformization_exists_unique M x).exists.choose_spec

/-- The proposed total definition gives the same normalized embedding as
the completed ST4 model. -/
theorem uniformization_eq_ST4 {n : ℕ+} (M : PlanarMap n)
    (x : MarkTriple M.val) : uniformization M x = ST4.uniformization M x := by
  exact (normalizedUniformization_exists_unique M x).unique
    (uniformization_spec M x)
    (ST4.uniformization_spec_of P266.uniformizationExists M x)

end CriticalFK.P547
