import CriticalFK.P1761Cores
import CriticalFK.P1824Sample

/-! P1473: at almost every sample the limit cell of a positive node is the closure of an open set (a side of a loop), for surfaces of
both kinds. The proof is the one of `P1761.core_side`; the source of the node is not used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1473
open I01 S03 S08 ST3 P84 P1587 P1761
open P1822 (Node limitCell)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- `P1761.sound_ae` for both kinds. -/
theorem sound_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) {κ : SurfaceKind} (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, Sound x ω := by
  have hk := P1621.kind_of_surface hx
  obtain ⟨m1, m2, m3, m4⟩ := P1824.mesh_ae hx
  obtain ⟨-, hlab, m5⟩ := P1159.labels_ring hx
  filter_upwards [P1692.base_ae hk h1 h3, m1, m2, m3, m4, m5, hk.basic.2.2.2.2.2.2, hlab,
    P1824.sphere_marked hx (P192.marked_of_sample (P192.goodSphere_ae hC h9)), P1824.sphere_marked hx P192.marked_is_loop] with
    ω hb hm hc hr hsp he hw hl hg hmk
  have H : Fine x.primary ω := ⟨hb.1, hb.2, fun ε hε => hc.2 ε hε, he.1, he.2.1, hr⟩
  refine ⟨H, fun j => (P659.weight_support (hw j)).1, P1824.fill_of H (fun ε hε => ?_) hc.1, fun a => (hl a).2.2.2, hsp, hg.1, hmk,
    H.limit_subset hc.1⟩
  obtain ⟨A, hA⟩ := hm ε hε
  obtain ⟨n, hn⟩ := (A.finite_toSet.image (Encodable.encode (α := S12.Address))).bddAbove
  refine ⟨n+1, fun e he => ?_⟩
  have hnA : e ∉ A := fun h => by have := hn (mem_image_of_mem _ h); omega
  exact hA e ⟨hnA, P1160.present_all H.good e⟩

/-- The core of a positive node is the closure of an open set. -/
theorem core_open (H : Sound x ω) {a : S12.Address} (ha : Node (x.primary.limit ω).tree a) :
    ∃ U : Set ST1.Sphere, IsOpen U ∧ rawCore (surfaceInput x ω) a = closure U := by
  obtain ⟨h1, h2, v, hv, hv2⟩ := ha
  obtain ⟨-, -, -, ⟨η, hη1, hη2'⟩, -⟩ := H.spatial
  have hη2 := fun ε (hε : ε > 0) => (hη2' ε hε).mono fun j ⟨A', B', e, h3, h4, _⟩ =>
    (⟨A', B', e, fun i => (h3 i).1, h4⟩ : ∃ (A : Set (S09.SourceLoop (x.finiteMarked j ω).1))
      (B : Set (Occurrence (x.sphere ω).1.1.2)) (e : A ≃ B),
      (∀ i : A, dLoop (loopOf (η j i.val)) (occurrenceLoop (e i).val) < ε) ∧ ∀ i, i ∉ A → (loopOf (η j i)).diameter ≤ ε)
  obtain ⟨i, -, B, -⟩ := ring_barrier H hη1 hη2 h1 h2 hv hv2 fun j => (markedLoop (x.primary.finite j ω)).loop
  have hKc : IsClosed (rawCore (surfaceInput x ω) a) := isClosed_iInter fun _ => isClosed_closure
  have hmass := core_mass H.fine H.spatial H.upper (fun a => isClosed_iInter fun _ => isClosed_closure) a
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  rcases loop_limits (y := (x.sphere ω).1) (η := η) hη2 i V hV with h | ⟨o, ho⟩
  · refine absurd h (barrier_big B hV fun hsub => hmass.ne' ?_)
    rcases hsub.eq_empty_or_singleton with e | ⟨z, e⟩
    · rw [e]; exact measure_empty
    · rw [e]; exact H.sphere.no_atoms z
  · obtain ⟨⟨hs, hi⟩, h0⟩ := H.sphere.loops o
    obtain ⟨b, hb⟩ := barrier_side B hV hs hi ho hKc (fun hsub => hmass.ne' (measure_mono_null hsub h0))
      (fun y hy => far_of_upper (H.upper a) hy) (fun y ε hε => by
        filter_upwards [H.fine.full a] with j ⟨c, hc, _⟩
        obtain ⟨q, rfl⟩ := (x.primary.placement ω j).surjective y
        obtain ⟨t, ht⟩ := flags_cover _ q
        refine ⟨_, ?_, by rwa [dist_self]⟩
        by_cases h : range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t) ⊆ c.disk.cell
        · left
          show _ ∈ finitePrimaryCell x.primary ω j a
          unfold finitePrimaryCell; rw [hc]
          exact mem_image_of_mem _ (h ht)
        · right
          exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ⟨c, hc, h⟩, ht⟩))
    exact ⟨_, P495.sideDomain_open hs hi b, hb⟩

/-- The limit of the finite cells is the core. -/
theorem limit_core (H : Sound x ω) (a : S12.Address) : limitCell x ω a = rawCore (surfaceInput x ω) a := by
  refine (H.upper a).antisymm fun z hz => mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, ⟨w, hw, hd⟩, hj⟩ := ((H.fill a z hz ε hε).and (eventually_ge_atTop k)).exists
  exact ⟨w, mem_iUnion₂.2 ⟨j, hj, hw⟩, hd⟩

theorem cell_side (H : Sound x ω) : ∀ a, Node (x.primary.limit ω).tree a →
    ∃ U : Set ST1.Sphere, IsOpen U ∧ limitCell x ω a = closure U := fun a ha => by
  rw [limit_core H a]; exact core_open H ha

end CriticalFK.P1473
#print axioms CriticalFK.P1473.sound_ae
#print axioms CriticalFK.P1473.cell_side
