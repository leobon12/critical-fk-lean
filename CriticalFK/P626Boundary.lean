import CriticalFK.P468BoundaryLaw
import CriticalFK.P291Bulk
import CriticalFK.P467Base

/-! P626: genuine boundary limits for every disk of an exploration round.
The full event is invariant under field-dependent normalizations. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P626
open P468 S41 S44

theorem fullBoundary1_shift {h : HField} (H : CriticalBoundaryFull1 h) (c : ℝ) :
    CriticalBoundaryFull1 (IGBlueprint.shift h c) := by
  have hc := P291.cg_add (MoT.S34J1.flat isOpen_univ) H.1
    (w := fun _ => c) continuousOn_const
  refine ⟨hc.1, fun x => ?_⟩
  change S04.boundaryCritical hWin univ (h + regular hWin (fun _ => c)) {x} = 0
  rw [hc.2]
  exact withDensity_absolutelyContinuous _ _ (H.2 x)

theorem fullBoundary_shift {h : HField} (H : CriticalBoundaryFull2 h) (c : ℝ) :
    CriticalBoundaryFull2 (IGBlueprint.shift h c) := by
  refine ⟨fullBoundary1_shift H.1 c, ?_⟩
  change CriticalBoundaryFull1 (chg 2 hWin
    (QuantumZipper.CA.realMobius 0 (-1) 1 0) (IGBlueprint.shift h c))
  rw [S08J.chg_shift (MoT.S34J1.conf_mob (by norm_num))]
  exact fullBoundary1_shift H.2 c

theorem fullBoundary_shift_iff (c : ℝ) (h : HField) :
    CriticalBoundaryFull2 (IGBlueprint.shift h c) ↔ CriticalBoundaryFull2 h := by
  refine ⟨fun H => ?_, fun H => fullBoundary_shift H c⟩
  have hh := fullBoundary_shift H (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at hh

theorem fullBoundary_dil {h : HField} (H : CriticalBoundaryFull2 h)
    {a : ℝ} (ha : 0 < a) :
    CriticalBoundaryFull2 (chg 2 hWin (mulChart a) h) := by
  have hd : 0 < a * 1 - 0 * 0 := by simpa using ha
  have hm : QuantumZipper.CA.realMobius a 0 0 1 = mulChart a := by
    funext z
    simp [QuantumZipper.CA.realMobius, mulChart]
  simpa only [hm] using critical_boundary_full_chart H hd

theorem fullBoundary_dil_iff (a : ℝ) (ha : 0 < a) (h : HField) :
    CriticalBoundaryFull2 (chg 2 hWin (mulChart a) h) ↔ CriticalBoundaryFull2 h := by
  refine ⟨fun H => ?_, fun H => fullBoundary_dil H ha⟩
  have hh := fullBoundary_dil H (inv_pos.2 ha)
  rwa [P291.dil_inv ha] at hh

theorem fullBoundary_shape :
    ∀ᵐ ω ∂noise, CriticalBoundaryFull2 (beadShape 2 2 ω) := by
  have hh := ae_of_ae_map (P88.measurable_halfSample 2 1).aemeasurable
    (critical_disk_full_boundary (s := 1) zero_lt_one)
  change ∀ᵐ ω ∂S04.shapeLaw 2, CriticalBoundaryFull2 (P88.halfSample 2 1 ω) at hh
  rw [S04.shapeLaw, if_pos rfl] at hh
  filter_upwards [hh, P281.disk_shift P149.local_chaos, P291.ae_shift 2] with ω hω hd hs
  change CriticalBoundaryFull2 (MoT.Anc6.ofStrip 2 (S04.diskField 2 1 ω)) at hω
  rw [hd 1 zero_lt_one, hs] at hω
  exact (fullBoundary_shift_iff _ _).1 hω

/-- A Borel full event, stable under every dilation and constant addition. -/
theorem fullBoundary_set : ∃ G : Set HField, MeasurableSet G ∧
    (∀ h ∈ G, CriticalBoundaryFull2 h) ∧ (∀ᵐ h ∂D2, h ∈ G) ∧
    (∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) ∧
    ∀ c h, IGBlueprint.shift h c ∈ G ↔ h ∈ G :=
  P291.exists_bead fullBoundary_dil_iff fullBoundary_shift_iff 2 fullBoundary_shape

theorem fullBoundary_D2 : ∀ᵐ h ∂D2, CriticalBoundaryFull2 h := by
  obtain ⟨G, _, hG, hg, _, _⟩ := fullBoundary_set
  exact hg.mono hG

theorem fullBoundary_normalized :
    ∀ᵐ h ∂D2.map P467.nrm, CriticalBoundaryFull2 h := by
  have hh : ∀ᵐ h ∂D2, CriticalBoundaryFull2 (P467.nrm h) := by
    filter_upwards [fullBoundary_D2, P467.ae_G2] with h hfull hg
    rw [P467.nrm_eq hg]
    exact fullBoundary_dil hfull (P467.md_pos hg)
  exact MoT.S34J1.ae_map' P467.measurable_nrm hh

/-- All disk cells have a full critical boundary limit, including the two
marked prime ends. This uses no measurability of the good-boundary predicate. -/
theorem cells_fullBoundary (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) :
    ∀ᵐ x ∂duoLaw, ∀ s σ v, cell s x σ = some v → CriticalBoundaryFull2 v.duo.1 := by
  have hcell (s : Side) (σ : List ℕ) (hσ : σ ≠ []) :
      ∀ᵐ x ∂duoLaw, ∀ v, cell s x σ = some v → CriticalBoundaryFull2 v.duo.1 := by
    have hj : P467.Act (σ.length + 1) (s, false, σ) := by
      simp only [P467.Act, Bool.false_eq_true, if_false]
      exact ⟨hσ, Nat.lt_succ_self _⟩
    have hb : ∀ᵐ y ∂P467.LB (s, false, σ), CriticalBoundaryFull2 y.1 :=
      (Measure.quasiMeasurePreserving_fst (ν := (P467.St (s, false, σ)).law)).ae
        fullBoundary_normalized
    have ht := (P467.levs c1 c2 (n := σ.length + 1) (Nat.succ_ne_zero _)).transfer hj hb
    filter_upwards [ht, P467.tree_ok c1 c2] with x hx hg v hv
    apply hx v.duo
    have hm := P467.cell_mc hg s hσ
    rw [hv] at hm
    simp only [P467.RR, P467.mv0, Bool.false_eq_true, if_false, ← hm,
      Option.map_some, P467.nd]
  refine (ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ?_)
  by_cases hσ : σ = []
  · subst σ
    exact ae_of_all _ fun x v hv => by simp [cell] at hv
  · exact hcell s σ hσ

end CriticalFK.P626

#print axioms CriticalFK.P626.fullBoundary_D2
#print axioms CriticalFK.P626.cells_fullBoundary
