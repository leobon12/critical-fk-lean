import CriticalFK.S18StatementsGeometryRepair
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth plateau neighborhoods and finite nets centered in a dense set. -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace CriticalFK.P376

/-- Compactly supported smooth separation, with a neighborhood of exact constancy. -/
lemma exists_plateau_neighborhood {K U : Set ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, f z = 1 := by
  obtain ⟨W, hW, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hf0, hf1, hfr⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
      𝓘(ℝ, ℂ) hW.isClosed_compl hK.isClosed
      (disjoint_left.2 fun z hz hzK => hz (hKW hzK))
  have hs : tsupport f ⊆ closure W := closure_mono fun z hz => by
    by_contra hzW
    exact hz (hf0.self_of_nhdsSet z hzW)
  exact ⟨f, f.contMDiff.contDiff,
    hWc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hWU,
    hfr, eventually_nhdsSet_iff_exists.mp hf1⟩

/-- U9.4c: the core may intersect a marker, while its cutoff avoids the wall. -/
theorem U9_4c_plateaux_of : CriticalFK.S18.U9_4c_plateaux := by
  intro outer chamber wall marker core ambient b H ho hc hw hm hk ha hsub
    hoc hwm hcore _ _
  have hC : chamber ⊆ ambient \ (outer ∪ (wall ∪ marker)) := by
    intro z hz
    refine ⟨hsub (by aesop), ?_⟩
    rintro (hzo | hzwm)
    · exact disjoint_left.1 hoc hzo hz
    · exact disjoint_left.1 hwm hzwm (Or.inr hz)
  have hW : wall ∪ marker ⊆ ambient \ (outer ∪ chamber) := by
    intro z hz
    exact ⟨hsub (by aesop), disjoint_left.1 hwm hz⟩
  have hK : core ⊆ ambient \ (outer ∪ chamber ∪ wall) := by
    intro z hz
    exact ⟨hsub (Or.inr hz), disjoint_left.1 hcore hz⟩
  obtain ⟨f, hf, hfc, hfs, _, V, hV, hcV, hfV⟩ :=
    exists_plateau_neighborhood hc
      (ha.sdiff (ho.union (hw.union hm)).isClosed) hC
  obtain ⟨p, hp, hpc, hps, _, W, hWopen, hwmW, hpW⟩ :=
    exists_plateau_neighborhood (hw.union hm)
      (ha.sdiff (ho.union hc).isClosed) hW
  obtain ⟨χ, hχ, hχc, hχs, hχrange, hχone⟩ :=
    exists_plateau_neighborhood hk
      (ha.sdiff ((ho.union hc).union hw).isClosed) hK
  let g : ℂ → ℝ := fun z => b * f z + H * p z
  have hgs : tsupport g ⊆ tsupport f ∪ tsupport p := by
    refine closure_minimal (fun z hz => ?_)
      ((isClosed_tsupport f).union (isClosed_tsupport p))
    by_contra hn
    have hnf : z ∉ tsupport f := fun hz => hn (Or.inl hz)
    have hnp : z ∉ tsupport p := fun hz => hn (Or.inr hz)
    exact hz (by simp [g, image_eq_zero_of_notMem_tsupport hnf,
      image_eq_zero_of_notMem_tsupport hnp])
  refine ⟨g, χ, (contDiff_const.mul hf).add (contDiff_const.mul hp), hχ,
    (hfc.union hpc).of_isClosed_subset (isClosed_tsupport _) hgs, hχc,
    ?_, ?_, hχs, hχrange, ?_, ?_, hχone⟩
  · intro z hz
    rcases hgs hz with hz | hz
    · exact (hfs hz).1
    · exact (hps hz).1
  · refine disjoint_left.2 fun z hz hzo => ?_
    rcases hgs hz with hz | hz
    · exact (hfs hz).2 (Or.inl hzo)
    · exact (hps hz).2 (Or.inl hzo)
  · refine ⟨V ∩ (tsupport p)ᶜ, hV.inter (isClosed_tsupport p).isOpen_compl,
      fun z hz => ⟨hcV hz, fun hzp => (hps hzp).2 (Or.inr hz)⟩, ?_⟩
    intro z hz
    simp [g, hfV z hz.1, image_eq_zero_of_notMem_tsupport hz.2]
  · refine ⟨W ∩ (tsupport f)ᶜ, hWopen.inter (isClosed_tsupport f).isOpen_compl,
      fun z hz => ⟨hwmW hz, fun hzf => (hfs hzf).2 (Or.inr hz)⟩, ?_⟩
    intro z hz
    simp [g, hpW z hz.1, image_eq_zero_of_notMem_tsupport hz.2]

/-- U9.4d: balls centered in the positivity set cover its closure. -/
theorem U9_4d_positive_centers_of : CriticalFK.S18.U9_4d_positive_centers := by
  classical
  intro X _ positive encounters hcompact hclosure ε hε
  obtain ⟨centers, hcover⟩ := hcompact.elim_finite_subcover
    (fun z : positive => Metric.ball (z : X) ε) (fun _ => Metric.isOpen_ball)
    (fun x hx => by
      obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (hclosure hx) ε hε
      exact mem_iUnion.2 ⟨⟨z, hz⟩, hxz⟩)
  refine ⟨centers.image Subtype.val, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hz
    exact w.property
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcover hx)
    exact ⟨z, Finset.mem_image.2 ⟨z, hz, rfl⟩, hxz⟩

end CriticalFK.P376
