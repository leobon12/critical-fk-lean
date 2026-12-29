import CriticalFK.P471LoopBirth
import CriticalFK.S44Bridge

/-! Compactly contained regions and their boundaries under the two parent charts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471

theorem image_region {U V C : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hd : DifferentiableOn ℂ f U)
    (hb : BijOn f U V) (hC : IsOpen C) (hk : IsCompact (closure C))
    (hsub : closure C ⊆ U) :
    IsOpen (f '' C) ∧ IsCompact (closure (f '' C)) ∧
      closure (f '' C) = f '' closure C ∧ frontier (f '' C) = f '' frontier C := by
  obtain ⟨hi, -, hif, hfi⟩ := P110.inv_facts hU hd hb
  have he : f '' C = V ∩ Function.invFunOn f U ⁻¹' C := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hb.mapsTo (hsub (subset_closure hx)), by
        change Function.invFunOn f U (f x) ∈ C
        rwa [hif _ (hsub (subset_closure hx))]⟩
    · rintro ⟨hz, hx⟩
      exact ⟨_, hx, hfi z hz⟩
  have ho : IsOpen (f '' C) := he ▸ hi.continuousOn.isOpen_inter_preimage hV hC
  have hc := hd.continuousOn.mono hsub
  have hk' := hk.image_of_continuousOn hc
  have hcl : closure (f '' C) = f '' closure C :=
    (closure_minimal (image_mono subset_closure) hk'.isClosed).antisymm hc.image_closure
  refine ⟨ho, hcl ▸ hk', hcl, ?_⟩
  rw [frontier, frontier, hC.interior_eq, ho.interior_eq, hcl]
  simpa only [inter_eq_right.mpr subset_closure] using
    ((hb.injOn.mono hsub).image_sdiff (t := C)).symm

theorem toHalf_eq (z : ℂ) : S44.toHalf z = 2 * S04.uncayley z := by
  unfold S44.toHalf S04.uncayley
  ring

theorem toHalf_bij : BijOn S44.toHalf IGBlueprint.D IGBlueprint.H := by
  have hmul : BijOn (fun z : ℂ => 2 * z) IGBlueprint.H IGBlueprint.H := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      change 0 < (2 * z).im
      simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hz
    · intro z _ w _ he
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he
    · intro z hz
      refine ⟨z / 2, ?_, by field_simp⟩
      change 0 < (z / 2).im
      simpa using div_pos hz (by norm_num : (0 : ℝ) < 2)
  exact (hmul.comp P114.unc_bij).congr (fun z _ => (toHalf_eq z).symm)

theorem toHalf_diff : DifferentiableOn ℂ S44.toHalf IGBlueprint.D := by
  intro z hz
  have hz1 : z ≠ 1 := by
    intro e
    have := mem_ball_zero_iff.1 hz
    simpa [e] using this
  exact (((P114.unc_diff hz1).const_mul 2).congr_of_eventuallyEq
    (Eventually.of_forall toHalf_eq)).differentiableWithinAt

theorem filling_facts {h : HField} {n : ℕ}
    (hn : S10.CellIndex dWin (S44.loopLayer h) n)
    (hsub : closure (points (S10.cell dWin (S44.loopLayer h) n)) ⊆ IGBlueprint.D) :
    IsOpen (S44.filling h n) ∧ IsPreconnected (S44.filling h n) ∧
      (S44.filling h n).Nonempty ∧ IsCompact (closure (S44.filling h n)) ∧
      closure (S44.filling h n) ⊆ IGBlueprint.H ∧
      closure (S44.filling h n) = S44.toHalf '' closure (points (S10.cell dWin (S44.loopLayer h) n)) := by
  have hk : IsCompact (closure (points (S10.cell dWin (S44.loopLayer h) n))) :=
    (isBounded_ball.subset (subset_closure.trans hsub)).isCompact_closure
  obtain ⟨ho, hk', he, -⟩ := image_region isOpen_ball QuantumZipper.isOpen_H
    toHalf_diff toHalf_bij (S10.cell _ _ _).isOpen hk hsub
  change closure (S44.filling h n) =
    S44.toHalf '' closure (points (S10.cell dWin (S44.loopLayer h) n)) at he
  refine ⟨ho, (P211.cell_preconn _ _ _).image _
    (toHalf_diff.continuousOn.mono (subset_closure.trans hsub)),
    ⟨_, mem_image_of_mem _ (P211.cell_nonempty hn)⟩, hk', ?_, he⟩
  rw [he]
  exact image_subset_iff.2 fun z hz => toHalf_bij.mapsTo (hsub hz)

theorem rings_disjoint {h : HField}
    (hsub : ∀ n, S10.CellIndex dWin (S44.loopLayer h) n →
      closure (points (S10.cell dWin (S44.loopLayer h) n)) ⊆ IGBlueprint.D)
    (hdis : ∀ n m, S10.CellIndex dWin (S44.loopLayer h) n →
      S10.CellIndex dWin (S44.loopLayer h) m → n ≠ m →
      Disjoint (closure (points (S10.cell dWin (S44.loopLayer h) n)))
        (closure (points (S10.cell dWin (S44.loopLayer h) m))))
    {n m : ℕ} (hn : S44.Met h n) (hm : S44.Met h m) (hne : n ≠ m) :
    Disjoint (S44.ring h n) (S44.ring h m) := by
  have hn' := (filling_facts hn.1 (hsub n hn.1)).2.2.2.2.2
  have hm' := (filling_facts hm.1 (hsub m hm.1)).2.2.2.2.2
  refine (Disjoint.mono frontier_subset_closure frontier_subset_closure ?_)
  rw [hn', hm']
  refine disjoint_left.2 ?_
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have e := toHalf_bij.injOn (hsub m hm.1 hy) (hsub n hn.1 hx) he
  exact disjoint_left.1 (hdis n m hn.1 hm.1 hne) hx (e ▸ hy)

#print axioms filling_facts
end CriticalFK.P471
