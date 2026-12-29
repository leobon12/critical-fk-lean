import CriticalFK.P203SignedLabels
import CriticalFK.P38DiskLaw
import CriticalFK.P38ConformalIndices

/-! Valid signed disk systems, with actual slot multiplicities. Geometry
comes from the S43 free-field nesting, and labels from its two-valued cells. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

theorem nodeWall_valid {U : Window} (hU : Bornology.IsBounded (points U))
    {c : ℝ} {h : Fld U} (s : List ℕ) (hn : s ≠ []) (hs : ActiveNode U c h s)
    (hj : (nestingLoopReader U c h s).IsSimple)
    (ht : (nestingLoopReader U c h s).trace =
      frontier (onSphere (nodeState U c h s).1)) :
    (nodeWall U c h s).Valid := by
  refine ⟨by rw [nodeWall_loop U c h s hn]; exact hj, ?_⟩
  rw [nodeWall_loop U c h s hn, ht]
  cases s with
  | nil => exact (hn rfl).elim
  | cons i s =>
    change (if (nodeState U c h s).2 < (nodeState U c h (i :: s)).2
      then pole else pt (rationalPoint i)) ∉ _
    split_ifs with hi
    · rw [frontier_onSphere_of_bounded (node_domain_bounded hU c h (i :: s))]
      rintro ⟨z, _, hz⟩
      exact OnePoint.coe_ne_infty z hz
    · have hz : pt (rationalPoint i) ∈ onSphere (nodeState U c h (i :: s)).1 :=
        mem_image_of_mem _ (rationalPoint_mem_cell hs.2)
      exact fun hb => (disjoint_frontier_iff_isOpen.2
        (P202.isOpen_onSphere _)).le_bot ⟨hb, hz⟩

theorem nodeWall_loop_injective {U : Window} {c : ℝ} {h : Fld U}
    (hg : NestingGeometry U c h)
    (hj : ∀ s : ActiveIndex U c h,
      (nestingLoopReader U c h s).trace = frontier (onSphere (nodeState U c h s).1)) :
    Function.Injective (fun s : ActiveIndex U c h => (nodeWall U c h s).loop) := by
  intro s t he
  by_contra hst
  have hd := hg.2 hst
  dsimp only at hd he
  rw [← hj s, ← hj t, ← nodeWall_loop U c h s s.property.1,
    ← nodeWall_loop U c h t t.property.1, he] at hd
  have hn : ((nodeWall U c h t).loop.trace).Nonempty := Set.range_nonempty _
  exact hn.ne_empty (disjoint_self.mp hd)

theorem signedDiskSystem_valid {U : Window} (hU : Bornology.IsBounded (points U))
    (p : Bool) {h : Fld U}
    (hh : ∀ s, ActiveNode U (integerHeight (if p then 1 else 0)) h s →
      RootLabelSteps (nodeState U (integerHeight (if p then 1 else 0)) h s).1
        (nodeState U (integerHeight (if p then 1 else 0)) h s).2
        (restrictField (nodeState U (integerHeight (if p then 1 else 0)) h s).1 h))
    (hg : NestingGeometry U (integerHeight (if p then 1 else 0)) h)
    (hj : ∀ s : ActiveIndex U (integerHeight (if p then 1 else 0)) h,
      (nestingLoopReader U (integerHeight (if p then 1 else 0)) h s).IsSimple ∧
      (nestingLoopReader U (integerHeight (if p then 1 else 0)) h s).trace =
        frontier (onSphere (nodeState U (integerHeight (if p then 1 else 0)) h s).1)) :
    ValidSystem p (signedDiskSystem U (integerHeight (if p then 1 else 0)) h) := by
  let c := integerHeight (if p then 1 else 0)
  change ValidSystem p (signedDiskSystem U c h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨s, hn, ha, rfl⟩ := (occurs_signedDiskSystem U c h W).1 hW
    refine ⟨nodeWall_valid hU s hn ha (hj ⟨s, hn, ha⟩).1 (hj ⟨s, hn, ha⟩).2,
      ?_, nodeWall_level_bounds U c h s hn⟩
    change (nodeWall U c h s).level % 2 = _
    rw [nodeWall_parity hh s hn ha]
    cases p <;> norm_num
  · intro n m W V hn hm he
    obtain ⟨s, hsn, hs, ha, rfl⟩ := (signedDiskSystem_slot U c h n W).1 hn
    obtain ⟨t, htm, ht, hb, rfl⟩ := (signedDiskSystem_slot U c h m V).1 hm
    have hst := nodeWall_loop_injective hg (fun s => (hj s).2)
      (a₁ := ⟨s, hs, ha⟩) (a₂ := ⟨t, ht, hb⟩) he
    exact hsn.symm.trans ((congrArg Encodable.encode (congrArg Subtype.val hst)).trans htm)
  · intro ε hε
    have hf := (hg.1 (ε / 2) (by positivity)).image
      (fun s : ActiveIndex U c h => Encodable.encode s.val)
    apply hf.subset
    rintro n ⟨W, hn, hd⟩
    obtain ⟨s, he, hs, ha, rfl⟩ := (signedDiskSystem_slot U c h n W).1 hn
    refine ⟨⟨s, hs, ha⟩, ?_, he⟩
    have ht := (hj ⟨s, hs, ha⟩).2
    rw [nodeWall_loop U c h s hs, ST3.Loop.diameter, ht] at hd
    change ε / 2 < _
    linarith
  · intro W V hW hV hne
    obtain ⟨s, hs, ha, rfl⟩ := (occurs_signedDiskSystem U c h W).1 hW
    obtain ⟨t, ht, hb, rfl⟩ := (occurs_signedDiskSystem U c h V).1 hV
    have hst : (⟨s, hs, ha⟩ : ActiveIndex U c h) ≠ ⟨t, ht, hb⟩ := by
      intro he
      exact hne (congrArg (fun q : ActiveIndex U c h => (nodeWall U c h q).loop) he)
    rw [nodeWall_loop U c h s hs, nodeWall_loop U c h t ht,
      (hj ⟨s, hs, ha⟩).2, (hj ⟨t, ht, hb⟩).2]
    exact hg.2 hst

theorem ae_signedDiskSystem_valid (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (p : Bool) :
    ∀ᵐ h ∂gffLaw U (fun _ => integerHeight (if p then 1 else 0)),
      ValidSystem p (signedDiskSystem U (integerHeight (if p then 1 else 0)) h) := by
  filter_upwards [ae_node_labelSteps hF.1 hU (integerHeight (if p then 1 else 0)),
    s43_ae_nestingGeometry hF hU (integerHeight (if p then 1 else 0)),
    s43_ae_node_jordanTrace hF hU (integerHeight (if p then 1 else 0))]
    with h hh hg hj
  exact signedDiskSystem_valid hU.2 p hh hg (fun s => (hj s).reader_spec)

end CriticalFK.P203
