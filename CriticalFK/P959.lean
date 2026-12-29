import CriticalFK.P959Mass
import CriticalFK.P481Cap
import CriticalFK.P651Finite
import CriticalFK.P800Plan

/-! P959: `P800.Gap1`: on one fixed disk the route driven by the physical loop signs has
the law of the exploration with fresh coins. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P959
open I01 S03 S08 S48 P656 P659 F14

/-- Lists of detached fillings as a padded sequence. -/
def padSeq (q : List Step × List Filling) : List Step × P800.Fillings := (q.1,P480.seqOf q.2)

theorem detachedEx_eq {b : SideLengths} {E : Filling} (h : E.1 = b.perimeter)
    (u : ℕ → unitInterval) : P800.detachedEx b (E,u) = padSeq (exOut b E u) := by
  have hl := (P480.ex_full (b := b) (x := (E,u)) h).length
  refine Prod.ext rfl ?_
  funext i
  change P800.pad (P480.ex b (E,u)).1.length (P480.seqOf (P480.ex b (E,u)).2) i =
    P480.seqOf (P480.ex b (E,u)).2.dropLast i
  unfold P800.pad P480.seqOf
  rw [List.getElem?_dropLast,hl,Nat.add_sub_cancel]
  split_ifs <;> rfl

theorem frame_lengths (l : List ℕ) (s t : ℕ) :
    (frameAt l s t).lengths = P800.canonicalSplit l.length s t := by
  simp only [P800.canonicalSplit,frameAt,SlotFrame.lengths,List.length_reverse,List.length_drop,
    List.length_take,List.length_rotate,List.length_range]

theorem exOut_measurable (b : SideLengths) (E : Filling) : Measurable (exOut b E) :=
  (measurable_of_countable (fun q : List Step × List Filling => (q.1,q.2.dropLast))).comp
    ((P480.ex_measurable b).comp measurable_prodMk_left)

theorem PhysicalRouteLaw_of : P800.PhysicalRouteLaw := by
  intro k hk D s t hs ht hst
  obtain ⟨J,hJ,hE⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨k,D⟩ (by change 0 < k; omega)).1
  have hi : Function.Injective J.interior.dart :=
    J.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  have hlen : J.interior.boundary.length = k := boundary_length J.interior
  let z : PeelState (ST1.representative J.sample.1) :=
    ⟨J.interior,frameAt J.interior.boundary s t⟩
  have hv : z.Valid := ⟨hi,frameAt_valid _ (boundary_nodup _ hi) (hlen.symm ▸ hs) (hlen.symm ▸ ht) hst,
    _,frameAt_reverse _ (hlen.symm ▸ hs) (hlen.symm ▸ ht) hst⟩
  have hz : Located z.disk := cap_located (D := ⟨k,D⟩) hE
  obtain ⟨r,hr⟩ := P651.reroot_spec D s
  let E : Filling := P800.rerootF ⟨k,D⟩ s
  have hr' : Rooted z E r := by
    refine ⟨⟨s,hr⟩,?_⟩
    have h1 := atRoot_boundary (E := E) (r := r) J.interior hr
    change (atRoot J.interior E r).boundary[0]? = some (frameAt J.interior.boundary s t).active
    rw [h1,List.getElem?_rotate (by omega),Nat.zero_add,Nat.mod_eq_of_lt (by omega),
      frameAt_active _ (by omega),List.getElem?_eq_getElem (by omega)]
    rfl
  let b := P800.canonicalSplit k s t
  have hb : z.frame.lengths = b := by
    have h := frame_lengths J.interior.boundary s t
    rw [hlen] at h
    exact h
  have hp : E.1 = b.perimeter := by
    rw [← hb]
    exact hr'.per.trans (valid_perimeter hv)
  let N := 6 * (J.index+1) + 1
  have hcard : Fintype.card (DiskDart z.disk.filling.2) < N := by
    have hc := Fintype.card_le_of_injective z.disk.dart hi
    rw [P70.tutteSide_card (ST1.representative J.sample.1)] at hc
    exact Nat.lt_succ_of_le hc
  let T : (ℕ → Bool) → List Step × List Filling := fun σ => traceOut J.sample N z (seedsOf σ)
  let g : Seeds → ℕ → Bool := fun u i => loopSign u i
  have hT : Measurable T := measurable_to_countable' fun q => traceOut_measurable N z q
  have hg : Measurable g := measurable_pi_iff.2 fun i => P659.loopSign_measurable i
  have hG : Measurable padSeq := measurable_of_countable _
  have hL : P800.routeReadout ⟨k,D⟩ s t = padSeq ∘ T ∘ g := by
    funext u
    rw [P800.routeReadout_congr ⟨k,D⟩ s t u (seedsOf (g u))
      (fun i => (loopSign_seedsOf (g u) i).symm)]
    simp only [P800.routeReadout,hJ]
    rfl
  have hR : (fun u => P800.detachedEx b (E,u)) = padSeq ∘ exOut b E :=
    funext fun u => detachedEx_eq hp u
  have hlaw : signLaw.map T = P480.seqLaw.map (exOut b E) := by
    apply Measure.ext_of_singleton
    rintro ⟨w,l⟩
    rw [Measure.map_apply hT (measurableSet_singleton _),
      Measure.map_apply (exOut_measurable b E) (measurableSet_singleton _)]
    have h1 := trace_mass w l N z E r hv hz hcard hr'
    rw [hb] at h1
    exact h1.trans (exOut_mass hp w l).symm
  change seedsLaw.map (P800.routeReadout ⟨k,D⟩ s t) =
    P480.seqLaw.map (fun u => P800.detachedEx b (E,u))
  rw [hL,hR,← Measure.map_map hG (hT.comp hg),← Measure.map_map hT hg,signs_law,hlaw,
    Measure.map_map hG (exOut_measurable b E)]

/-- The piece `Gap1` of the plan of P800. -/
theorem Gap1_of : CriticalFK.P800.Gap1 := PhysicalRouteLaw_of

end CriticalFK.P959

#print axioms CriticalFK.P959.Gap1_of
