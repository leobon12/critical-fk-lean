import CriticalFK.P2029Sign
import CriticalFK.P2056Det
import CriticalFK.P2027Pair

/-! P2029, part 4: **`P1899.ExploredAlike` gives `P1998.MovedEnds`.** If the rims of the first m callers of the shell miss the images of the balls, the root point, the ends of these callers and those of every caller well
inside the disk of radius 4 are the same. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2029
open S10 S11 P1759 P1018 P1895
open P1897 (bk Fit)
open P1868 (Full)
open IGBlueprint.Lib.N21_2Fin (CodeIx)
open P1602 (shellShift shellSphere rootView MovedCaller)
open P1899 (BaseAlike ExploredAlike size ratio balls disk)
open P701 (affineSphere)
open P1998 (MovedEnds MovedFields seen)
open P2056 (Own Second)
open P1991 (Known)
open K13 (Met caller)
open P598 (Inside)

variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {c : S15.GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full}

/-- The rim of caller k misses the images of the balls. -/
def Clear (c : S15.GridCode) (S : Finset ℂ) (ρ : ℝ) (k : ℕ) (r : Full) : Prop :=
  Disjoint (frontier (callerRegion (K13.alone r.2.1) 0 k)) (shellSphere c '' balls S ρ)

theorem frontier_aff {z a : ℂ} (ha : a ≠ 0) (R : Set Sph) : frontier (affineSphere z a ⁻¹' R) = affineSphere z a ⁻¹' frontier R := by
  rw [P1990.aff_eq ha]; exact ((P38.affineSphere a z ha).preimage_frontier R).symm

/-- The fields. -/
theorem fields_of (U : Window) (H : BaseAlike c i S ρ r r') : MovedFields (ratio i) (shellShift c) (size c) U S ρ (P1622.fieldsAt r,P1622.fieldsAt r') := by
  obtain ⟨h1,h2⟩ := H.fields
  refine ⟨h1,fun _ => -Real.log (ratio i),I01.weylChange_const U _,fun W hW => ?_⟩
  refine (h2 W hW).trans (congrArg _ ?_)
  show shift _ (_ + -Real.log (ratio i)) = shift (shift _ (_ + 0)) (-Real.log (ratio i))
  rw [P205.shift_shift, add_zero]; rfl

theorem same_caller {c : S15.GridCode} (h : shellShift c = 0 ∧ size c = 1) (C : UnroutedCaller) : MovedCaller c C C := by
  refine ⟨?_,rfl,rfl⟩
  have e : (fun w => shellShift c + size c * w) = id := by funext w; rw [h.1, h.2]; simp
  show _ = (fun w => shellShift c + size c * w) '' _
  rw [e, image_id]

/-- An internal caller has its closed region in the window. -/
theorem internal_closure {D : K13.Data} {k : ℕ} {Y : Window} (hY : IsCompact (closure (points Y))) (hc : ValidQuantumChart K13.depth (K13.alone D.1).1 0 k) (h : InternalCaller (caller D.1 k) (points Y)) :
    closure (callerRegion (K13.alone D.1) 0 k) ⊆ onSphere Y := by
  have hK : IsCompact (closure (points (caller D.1 k).node.domain)) := hY.of_isClosed_subset isClosed_closure (h.trans subset_closure)
  have h1 : callerRegion (K13.alone D.1) 0 k ⊆ closure (onSphere (caller D.1 k).node.domain) := by
    rw [← P231.closed_image (P1864.fits_of hc)]; exact image_mono fun v hv => P223.D_cB hv
  exact (closure_minimal h1 isClosed_closure).trans ((closure_minimal (image_mono subset_closure) (hK.image OnePoint.continuous_coe).isClosed).trans (image_mono h))

/-- **All ends which the comparison uses.** -/
theorem ends_of {V O : Window} {m : ℕ} (hε : Scales ε) (f : Fit ε (K13.frameOf r)) (f' : Fit ε (K13.frameOf r'))
    (s : P1992.Sound (r.1.1,r.2)) (s' : P1992.Sound (r'.1.1,r'.2)) (h : Known (r.1.1,r.2)) (h' : Second (shellShift c) (size c) (r'.1.1,r'.2))
    (R : K13.IsRoot r.2.1 true (K13.rootCaller r.2.1 true)) (R' : K13.IsRoot r'.2.1 true (K13.rootCaller r'.2.1 true))
    (hOc : IsCompact (closure (points O))) (hO : Disjoint (onSphere O) (balls S ρ))
    (hr : ∀ k < m, Met r.2.1 k → Clear c S ρ k r) (h0 : K13.rootCaller r.2.1 true < m)
    (hb : ∀ k, Met r.2.1 k → CrossingCaller (caller r.2.1 k) (points (seen (shellShift c) (size c) V)) (points (seen (shellShift c) (size c) O)) → k < m)
    (E : ExploredAlike c i S ρ r r') : MovedEnds (shellShift c) (size c) V O m r.2 r'.2 := by
  have ha : size c ≠ 0 := P1897.rad_ne c
  have hs := signed_eq hε f f' s s' rfl rfl R R' E.base
  have g1 : P1855.centreOf (r.1.1,r.2) = (rootView r.1).2.trace := P1551.centre_loop h.shown
  have g2 : P1855.centreOf (r'.1.1,r'.2) = (rootView r'.1).2.trace := P1551.centre_loop h'.known.shown
  have g3 : shellSphere c '' (rootView r'.1).2.trace = (rootView r.1).2.trace := E.base.root.2.2
  have inj : Function.Injective (shellSphere c) := P1990.aff_injective ha
  have tr : P1855.centreOf (r'.1.1,r'.2) = affineSphere (shellShift c) (size c) ⁻¹' P1855.centreOf (r.1.1,r.2) := by
    rw [g1, g2, ← g3]; exact (preimage_image_eq _ inj).symm
  have slot : shellShift c = 0 ∧ size c = 1 → r'.2.1.1.1 = r.2.1.1.1 ∧ r'.2.1.1.2.2.1 = r.2.1.1.2.2.1 := fun hi => by
    have e1 : r'.2.1.1.1 = r.2.1.1.1 := by
      have h2 : r'.2.1.1.1 = (I01.zoomFields (shellShift c) (size c) 0 (r.2.1.1.2.1,r.2.1.1.1)).2 := hs
      rw [h2, hi.1, hi.2, P701.zoom_id]
    refine ⟨e1,?_⟩
    obtain ⟨w,w1,w2⟩ := P1551.centred h.shown
    obtain ⟨w',w1',w2'⟩ := P1551.centred h'.known.shown
    refine P1853.slot_unique (J := r'.2.1.1.1) h'.known.seen.nice w1' w2' (by rw [e1]; exact w1) w2 ?_
    have t1 : P1855.centreOf (r.1.1,r.2) = w.loop.trace := by unfold P1855.centreOf wallTrace; rw [w1]
    have t2 : P1855.centreOf (r'.1.1,r'.2) = w'.loop.trace := by unfold P1855.centreOf wallTrace; rw [w1']
    rw [← t1, ← t2, tr, hi.1, hi.2, P701.affine_id, preimage_id]
  -- partners are moved callers
  have mv : ∀ k k', Met r.2.1 k → P1998.Partner (shellShift c) (size c) r.2 r'.2 k k' → Met r'.2.1 k' ∧ MovedCaller c (caller r.2.1 k) (caller r'.2.1 k') ∧
      callerRegion (K13.alone r'.2.1) 0 k' = affineSphere (shellShift c) (size c) ⁻¹' callerRegion (K13.alone r.2.1) 0 k := fun k k' hk hp => by
    have key : Met r'.2.1 k' ∧ MovedCaller c (caller r.2.1 k) (caller r'.2.1 k') := by
      unfold P1998.Partner at hp
      by_cases hi : shellShift c = 0 ∧ size c = 1
      · rw [ite_eq_left hi] at hp
        subst hp
        have ov : P1853.Over (r.1.1,r.2) (r'.1.1,r'.2) := ⟨(slot hi).1.symm,(slot hi).2.symm⟩
        have ec : caller r'.2.1 k' = caller r.2.1 k' := (P1853.caller_over ov k').symm
        exact ⟨(P1853.met_over ov k').1 hk,by rw [ec]; exact same_caller hi _⟩
      · rw [ite_eq_right hi] at hp
        obtain ⟨b,n1,n2⟩ := hp
        obtain ⟨m1,-,-⟩ := P1897.match_of hε f f' c i ⟨E.base.root,E.base.walls⟩
        obtain ⟨l,l1,l2⟩ := m1 k hk.1
        have hl : Met r'.2.1 l := ⟨l1,fun h1 => hk.2 (l2.2.1.trans h1)⟩
        have e1 := P2027.moved_domain l2
        have fl := P1864.fits_of (h'.known.shown.charts l hl)
        have e2 := P2056.region_moved ha (P1864.fits_of (h.shown.charts k hk)) (e1 ▸ fl)
        have hk' : Met r'.2.1 k' := n2.1.1
        have e3 := P1864.domain_eq (h'.known.shown.charts k' hk') (h'.known.shown.charts l hl) (n2.1.2.2.trans e2.symm)
        have e4 : (caller r'.2.1 k').kind = (caller r'.2.1 l).kind := by
          have a1 := n1.1.2.1; have a2 := n2.1.2.1
          have a3 : (caller r.2.1 k).kind = (caller r'.2.1 l).kind := l2.2.1
          have a4 := hk'.2; have a5 := hl.2
          rw [a3] at a1
          revert a1 a2 a4 a5
          generalize (caller r'.2.1 k').kind = u
          generalize (caller r'.2.1 l).kind = v
          revert u v; cases b <;> decide
        have : k' = l := P1896.slot_unique (d := K13.depth) (b := (K13.alone r'.2.1).1) (s := 0) h'.known.facts.fair (P1991.centred_of h'.known) hk'.1 hl.1 e3 e4
        exact this ▸ ⟨hl,l2⟩
    have fk := P1864.fits_of (h'.known.shown.charts k' key.1)
    exact ⟨key.1,key.2,P2056.region_moved ha (P1864.fits_of (h.shown.charts k hk)) (P2027.moved_domain key.2 ▸ fk)⟩
  have low : ∀ k < m, ∀ k', Met r.2.1 k → P1998.Partner (shellShift c) (size c) r.2 r'.2 k k' →
      affineSphere (shellShift c) (size c) (sourcePoint (K13.alone r'.2.1) 0 k') = sourcePoint (K13.alone r.2.1) 0 k ∧
      ∀ i, affineSphere (shellShift c) (size c) (targetPoint (K13.alone r'.2.1) 0 k' i) = targetPoint (K13.alone r.2.1) 0 k i := fun k hkm k' hk hp => by
    obtain ⟨a1,a2,a3⟩ := mv k k' hk hp
    refine E.far k k' hk a1 a2 ?_
    show Disjoint (frontier (callerRegion (K13.alone r'.2.1) 0 k')) _
    rw [a3, frontier_aff ha]
    exact disjoint_left.2 fun u hu hb => disjoint_left.1 (hr k hkm hk) hu ⟨u,hb,rfl⟩
  refine ⟨hs,?_,E.spot ?_,fun k hkm k' hk hp => ⟨(low k hkm k' hk hp).1,fun i _ => (low k hkm k' hk hp).2 i⟩,fun k k' hk hp hin => ?_,fun k k' hk hp hc => ?_⟩
  · split_ifs with hi
    · exact (slot hi).2
    · exact tr
  · -- the central loop is the rim of the blue root caller
    obtain ⟨W,t,x1,-,x3,x4,-,-⟩ := P1992.root_full s.fine.seen R (P1551.centred s.fine.shown)
    have hcl := hr _ h0 R.1
    have x3' : callerRegion (K13.alone r.2.1) 0 (K13.rootCaller r.2.1 true) = W.side t := x3
    unfold Clear at hcl
    rw [x3', (P209.sides (P202.valid_of (h.seen.nice.valid false) x1) t).frontierA, x4, g1, ← g3] at hcl
    exact disjoint_left.2 fun u hu hb => disjoint_left.1 hcl ⟨u,hu,rfl⟩ ⟨u,hb,rfl⟩
  · obtain ⟨a1,a2,a3⟩ := mv k k' hk hp
    refine E.far k k' hk a1 a2 (hO.mono_left ?_)
    show frontier (callerRegion (K13.alone r'.2.1) 0 k') ⊆ _
    rw [a3, frontier_aff ha]
    exact fun u hu => (P1990.aff_mem ha O u).1 (internal_closure (P1990.inside_seen ha (O := ⊤) ⟨hOc,fun _ _ => trivial⟩).1 (h.shown.charts k hk) hin (frontier_subset_closure hu))
  · have := low k (hb k hk hc) k' hk hp
    exact ⟨fun _ => this.1,P2056.local_moved ha this.2⟩

end CriticalFK.P2029
#print axioms CriticalFK.P2029.ends_of
