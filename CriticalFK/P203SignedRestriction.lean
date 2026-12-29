import CriticalFK.P203SignedCounting
import CriticalFK.P203SignedAgreement
import CriticalFK.P38CellReadout

/-! Signed counting in a cell interior is exactly the fresh signed readout.
This is independent of the global enumeration and excludes the parent wall. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

theorem sum_dirac_restrict {ι X : Type*} [MeasurableSpace X]
    (f : ι → X) {E : Set X} (hE : MeasurableSet E) :
    (Measure.sum fun i => Measure.dirac (f i)).restrict E =
      Measure.sum (fun i : {i // f i ∈ E} => Measure.dirac (f i)) := by
  rw [Measure.restrict_sum _ hE]
  simp_rw [restrict_dirac' hE]
  exact sum_ite_measure (fun i => f i ∈ E) (fun i => Measure.dirac (f i))

theorem localWallCounting_cell {U : Window} {c : ℝ} {k : Fld U}
    (hc : ChildClosureInside U c k)
    (hs : ∀ s i j, ActiveNode U c k (i :: s) → ActiveNode U c k (j :: s) → i ≠ j →
      Disjoint (frontier (onSphere (nodeState U c k (i :: s)).1))
        (frontier (onSphere (nodeState U c k (j :: s)).1)))
    (hj : ∀ s : ActiveIndex U c k,
      (nestingLoopReader U c k s).trace = frontier (onSphere (nodeState U c k s).1))
    (t : List ℕ) (ht : ActiveNode U c k t) :
    localWallCounting (onSphere (nodeState U c k t).1) (signedDiskSystem U c k) =
      wallCounting (signedSubtreeSystem U c k t) := by
  let T := nestingDomainTree U c k hc hs
  let V := (nodeState U c k t).1
  let d := (nodeState U c k t).2
  let j := restrictField V k
  let A := ActiveIndex V d j
  let B := {s : ActiveIndex U c k // (nodeWall U c k s).loop.trace ⊆ onSphere V}
  let app (s : A) : ActiveIndex U c k :=
    ⟨s.val ++ t, by
      refine ⟨fun hn => s.property.1 ((List.append_eq_nil_iff.1 hn).1), ?_⟩
      exact (activeNode_append U c k s.val t).2 ⟨ht, s.property.2⟩⟩
  have htrace (s : ActiveIndex U c k) :
      (nodeWall U c k s).loop.trace = frontier (T.domain s) := by
    rw [nodeWall_loop U c k s s.property.1, hj s]
    rfl
  let F : A → B := fun s => ⟨app s, by
    rw [htrace]
    exact frontier_subset_closure.trans
      (T.closure_proper_suffix s.property.1 t (app s).property.2)⟩
  have hF : Function.Bijective F := by
    constructor
    · intro s s' he
      apply Subtype.ext
      exact List.append_cancel_right (congrArg (fun b : B => b.val.val) he)
    · intro s
      have hin : frontier (T.domain s.val) ⊆ T.domain t := by
        rw [← htrace]
        exact s.property
      have hn : (frontier (T.domain s.val)).Nonempty := by
        rw [← htrace]
        exact range_nonempty _
      obtain ⟨r, hrn, hre⟩ :=
        (T.frontier_subset_domain_iff s.val t s.val.property.2 ht hn).1 hin
      have hra : ActiveNode V d j r :=
        ((activeNode_append U c k r t).1 (hre ▸ s.val.property.2)).2
      exact ⟨⟨r, hrn, hra⟩, Subtype.ext (Subtype.ext hre.symm)⟩
  rw [localWallCounting, wallCounting_signedDiskSystem,
    sum_dirac_restrict _ (measurableSet_wallTrace_subset_open (sphereWindow_isOpen _)),
    signedSubtreeSystem_eq U c k t ht, wallCounting_signedDiskSystem]
  change (Measure.sum fun s : B => Measure.dirac (nodeWall U c k s.val)) =
    Measure.sum (fun s : A => Measure.dirac (nodeWall V d j s))
  rw [← Measure.sum_comp_equiv (Equiv.ofBijective F hF)]
  apply congrArg Measure.sum
  funext s
  change Measure.dirac (nodeWall U c k (s.val ++ t)) = _
  rw [nodeWall_append U c k s.property.1]

theorem ae_localWallCounting_cell (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ t, ActiveNode U c k t →
      localWallCounting (onSphere (nodeState U c k t).1) (signedDiskSystem U c k) =
        wallCounting (signedSubtreeSystem U c k t) := by
  filter_upwards [ae_childClosureInside hF.1 hU c,
    s43_ae_sibling_boundaries hF hU c,
    s43_ae_node_jordanTrace hF hU c] with k hc hs hj t ht
  exact localWallCounting_cell hc
    (fun s i j hi hj hij => (hs s hi.1).2 i j hi hj hij)
    (fun s => (hj s).reader_spec.2) t ht

theorem localWallCounting_eq_of_common_domain
    {U V N W : Window} {c b : ℝ} {k : Fld U} {l : Fld V}
    (hk : SignedCellReading U c k) (hl : SignedCellReading V b l)
    (hkc : ∀ s, ActiveNode U c k s →
      localWallCounting (onSphere (nodeState U c k s).1) (signedDiskSystem U c k) =
        wallCounting (signedSubtreeSystem U c k s))
    (hlc : ∀ t, ActiveNode V b l t →
      localWallCounting (onSphere (nodeState V b l t).1) (signedDiskSystem V b l) =
        wallCounting (signedSubtreeSystem V b l t))
    (hNU : N ≤ U) (hNV : N ≤ V) (hWN : W ≤ N) (hW : S43.BoundedDisk W)
    {s t : List ℕ} (hs : ActiveNode U c k s) (ht : ActiveNode V b l t)
    (hWs : (nodeState U c k s).1 = W) (hWt : (nodeState V b l t).1 = W)
    (he : reduceField commonPeriod (restrictField N k) =
      reduceField commonPeriod (restrictField N l))
    {O : Set ST3.Sphere} (hO : O ⊆ onSphere W) :
    localWallCounting O (signedDiskSystem U c k) =
      localWallCounting O (signedDiskSystem V b l) := by
  apply localWallCounting_eq_on_smaller hO
  have h₁ := hkc s hs
  have h₂ := hlc t ht
  rw [hWs] at h₁
  rw [hWt] at h₂
  rw [h₁, h₂, hk.agree_of_common_domain hl hNU hNV hWN hW hs ht hWs hWt he]

end CriticalFK.P203
