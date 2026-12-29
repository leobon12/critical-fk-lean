import CriticalFK.P54MulReference
import CriticalFK.P51Geometry
import Mathlib.Topology.Compactness.Lindelof

/-! Separated location patches for the one-sample normalization. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P54
open S01

theorem positiveDistance_of_compact_closed {A B : Set ℂ}
    (hA : IsCompact A) (hB : IsClosed B) (hAB : Disjoint A B) :
    positiveDistance A B := by
  obtain ⟨r, hr, hh⟩ := Metric.exists_pos_forall_lt_edist hA hB hAB
  refine ⟨r, by exact_mod_cast hr, fun x hx y hy => ?_⟩
  have := (hh x hx y hy).le
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at this
  exact (ENNReal.ofReal_le_ofReal_iff (dist_nonneg)).mp this

theorem exists_mul_patch {V : Window}
    (hV : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points sampledPlaneWindow)
    {a : ℂ} (ha : a ≠ 0) :
    ∃ B D O : Window, a ∈ points B ∧
      SeparatedPatches (fun _ : Fin 1 => closure (points B))
        (fun _ => D) (fun _ : Fin 1 => O) ∧
      ∀ x ∈ closure (points B), x ≠ 0 ∧
        MapsTo (fun z => x * z) (points V) (points O) := by
  have hK : IsCompact ((fun z : ℂ => a * z) '' closure (points V)) :=
    hV.image (continuous_const.mul continuous_id)
  have haway : (fun z : ℂ => a * z) '' closure (points V) ⊆ ({0, a} : Set ℂ)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    have hzW := hVW hz
    have hzW : z ∉ ({0, 1} : Set ℂ) := interior_subset hzW
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff] at hzW ⊢
    rcases not_or.mp hzW with ⟨hz0, hz1⟩
    exact not_or.mpr ⟨mul_ne_zero ha hz0, fun h => hz1 (mul_left_cancel₀ ha (by simpa using h))⟩
  obtain ⟨O, hO, hKO, hOaway, hOc⟩ :=
    exists_open_between_and_isCompact_closure hK (by
      have h : IsClosed ({0, a} : Set ℂ) := (Set.toFinite _).isClosed
      exact h.isOpen_compl) haway
  have htube : ({a} : Set ℂ) ×ˢ closure (points V) ⊆
      {p : ℂ × ℂ | p.1 * p.2 ∈ O} := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hx : x = a := hx
    subst x
    exact hKO ⟨z, hz, rfl⟩
  obtain ⟨N, T, hN, _, haN, hVT, hNT⟩ := generalized_tube_lemma
    isCompact_singleton hV (hO.preimage (continuous_fst.mul continuous_snd)) htube
  have haO : a ∉ closure O := by
    intro h
    exact hOaway h (by simp)
  have haD : ({a} : Set ℂ) ⊆ N ∩ (({0} : Set ℂ)ᶜ ∩ (closure O)ᶜ) := by
    intro x hx
    have hx : x = a := hx
    subst x
    exact ⟨haN (mem_singleton a), ha, haO⟩
  obtain ⟨D, hD, haD, hDsub, hDc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton (hN.inter (isClosed_singleton.isOpen_compl.inter isClosed_closure.isOpen_compl)) haD
  obtain ⟨B, hB, haB, hBD, hBc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hD haD
  refine ⟨⟨B, hB⟩, ⟨D, hD⟩, ⟨O, hO⟩, haB (mem_singleton a), ?_, ?_⟩
  · refine ⟨fun _ => ⟨hBc, hBD, hDc, ?_, ?_⟩, ?_, fun _ => ⟨hOc, ?_⟩, fun _ _ => ?_⟩
    · exact fun x hx => (P50.mem_deleted x).mpr ((hDsub hx).2.1)
    · exact positiveDistance_of_compact_closed hBc hD.isClosed_compl hBD.disjoint_compl_right
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
    · intro x hx
      apply (P50.mem_deleted x).mpr
      exact fun hx0 => hOaway hx (by simp [hx0])
    · exact positiveDistance_of_compact_closed hDc isClosed_closure
        (disjoint_left.mpr fun x hx hxO => (hDsub hx).2.2 hxO)
  · intro x hx
    have hxD := hDsub (subset_closure (hBD hx))
    refine ⟨hxD.2.1, ?_⟩
    intro z hz
    exact hNT (show (x, z) ∈ N ×ˢ T from ⟨hxD.1, hVT (subset_closure hz)⟩)

theorem countable_mul_patches {V : Window}
    (hV : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points sampledPlaneWindow) :
    ∃ B D O : ℕ → Window,
      points deletedPlane ⊆ ⋃ n, points (B n) ∧
      (∀ n, SeparatedPatches (fun _ : Fin 1 => closure (points (B n)))
        (fun _ => D n) (fun _ : Fin 1 => O n)) ∧
      ∀ n x, x ∈ closure (points (B n)) → x ≠ 0 ∧
        MapsTo (fun z => x * z) (points V) (points (O n)) := by
  have hex (a : points deletedPlane) := exists_mul_patch hV hVW ((P50.mem_deleted a).mp a.2)
  choose B D O ha hsep hm using hex
  haveI : Nonempty (points deletedPlane) := ⟨⟨1, (P50.mem_deleted 1).mpr one_ne_zero⟩⟩
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof (points deletedPlane)).indexed_countable_subcover
    (fun a => points (B a)) (fun a => (B a).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, ha ⟨x, hx⟩⟩)
  exact ⟨fun n => B (f n), fun n => D (f n), fun n => O (f n), hf,
    fun n => hsep (f n), fun n => hm (f n)⟩

end CriticalFK.P54
