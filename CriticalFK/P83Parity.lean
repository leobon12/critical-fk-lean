import CriticalFK.S03StatementsVolume

/-! Triangle incidence counting: the volume of a disk has the parity of its perimeter. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P83
open CriticalFK.S03

lemma sum_faceDegree {e : ℕ+} (M : ST1.PlanarMap e) :
    ∑ φ : ST1.Face M.val, faceDegree M φ = 2*(e:ℕ) := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ST1.Dart e)))
    (t := (Finset.univ : Finset (ST1.Face M.val))) (f := faceOf M) (fun _ _ => by simp)
  have hc : Fintype.card (ST1.Dart e) = 2*(e:ℕ) := by
    simp [ST1.Dart, mul_comm]
  rw [Finset.card_univ, hc] at h
  exact h.symm

lemma disk_parity {p : ℕ} (D : Disk p) : ∃ k : ℕ, p + 3*diskVolume D = 2*k := by
  rcases D with ⟨_, hp⟩ | ⟨e, T, hT⟩
  · exact ⟨0, by simp [diskVolume, hp]⟩
  · refine ⟨e, ?_⟩
    have key : ∀ M : ST1.Decorated e, IsDisk p M →
        p + 3*(Fintype.card (ST1.Face M.1.val) - 1) = 2*(e:ℕ) := by
      intro M hM
      obtain ⟨-, h1, -, h3, -⟩ := hM
      have h := sum_faceDegree M.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (faceOf M.1 (ST1.root e))), h1,
        Finset.sum_congr rfl (fun φ hφ => (h3 φ (Finset.ne_of_mem_erase hφ)).1),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        smul_eq_mul, mul_comm] at h
      rw [← h, mul_comm 3]
    exact key _ hT

theorem volume_parity_of : S03.volume_parity := by
  intro p j hj
  have hm : Measurable (fun D : Disk p => (diskVolume D : ℤ)) := measurable_of_countable _
  have he : (fun D : Disk p => (diskVolume D : ℤ)) ⁻¹' {j} = ∅ := by
    ext D
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    obtain ⟨k, hk⟩ := disk_parity D
    omega
  rw [volumeMass, volumeLaw, Measure.map_apply hm (measurableSet_singleton j), he]
  simp

end CriticalFK.P83
