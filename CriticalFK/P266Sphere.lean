import CriticalFK.P266Glue
import CriticalFK.P266Flags

noncomputable section
open Set Topology
namespace CriticalFK.P266
open ST1
variable {n : ℕ+}

/-- The flag surface of a planar map is a sphere. -/
theorem flagSphere_sphere (M : PlanarMap n) : Nonempty (FlagSphere M.val ≃ₜ ST1.Sphere) := by
  have h1 : (pairing M.val).vertices.ncard = 2 * (n : ℕ) + 2 := by
    rw [vertices_eq, ncard_image_of_injective _ (flagIso M.val).injective, conePoints_ncard]
    have := M.2.2; omega
  have hn := n.pos
  obtain ⟨S⟩ := sphere_of_euler (P := pairing M.val) (by rw [cnt_eq]; omega) (pairing_linked M.val M.2.1)
    (by rw [h1, cnt_eq]; ring)
  exact ⟨(flagIso M.val).trans S⟩

#print axioms flagSphere_sphere
end CriticalFK.P266
