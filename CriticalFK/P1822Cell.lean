import CriticalFK.P1822Kids
import CriticalFK.P1471

/-! P1822: `CellFromNodes` (B). In the formula `P1471.cell_limit` over all late callers one may take the positive ones only: every caller has a positive
child, and the cells of late callers are small. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1822
open I01

section one
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The limit of the finite cells lies in the closed limit cell. -/
theorem limitCell_sub (F : P1471.Spot x.primary ω) (e : S12.Address) : limitCell x ω e ⊆ closure ((x.primary.limit ω).cell e) := by
  intro z hz
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (F.near e (ε/2) (half_pos hε))
  obtain ⟨y,hy,hzy⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz N) (ε/2) (half_pos hε)
  obtain ⟨j,hj,hy⟩ := mem_iUnion₂.1 hy
  obtain ⟨w,hw,hyw⟩ := hN j hj y hy
  exact ⟨w,hw,by linarith [dist_triangle z y w]⟩

theorem child_below (e : S12.Address) (n : ℕ) : P598.below' e [n] = P873.child e n := by
  rw [← P1587.below_child,P1587.below_nil]

theorem limitCell_child (e : S12.Address) (n : ℕ) : limitCell x ω (P873.child e n) ⊆ limitCell x ω e := by
  refine iInter_mono fun k => closure_mono (iUnion₂_mono fun j _ => ?_)
  rw [← child_below]
  exact P1587.cell_below x.primary ω j e [n]

theorem limitCell_nonempty (F : P1471.Spot x.primary ω) (e : S12.Address) : (limitCell x ω e).Nonempty := by
  have hne : ∀ᶠ j in atTop, (finitePrimaryCell x.primary ω j e).Nonempty := by
    filter_upwards [F.fine.full e] with j ⟨d,hd,_⟩
    obtain ⟨r,hr⟩ := P1374.cell_nonempty d.disk
    exact ⟨x.primary.placement ω j r,by unfold finitePrimaryCell; rw [hd]; exact mem_image_of_mem _ hr⟩
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun k => ?_) (fun k => ?_)
    isClosed_closure.isCompact fun _ => isClosed_closure
  · exact closure_mono (biUnion_subset_biUnion_left fun j hj => (Nat.le_succ k).trans hj)
  · obtain ⟨j,⟨y,hy⟩,hj⟩ := (hne.and (eventually_ge_atTop k)).exists
    exact ⟨y,subset_closure (mem_iUnion₂.2 ⟨j,hj,hy⟩)⟩

theorem child_dropLast (e : S12.Address) (n : ℕ) : (P873.child e n).dropLast = e := by
  unfold P873.child
  split_ifs with h
  · simp [h]
  · simp

theorem child_ne (e : S12.Address) (n : ℕ) : P873.child e n ≠ [] ∧ P873.child e n ≠ [0] := by
  unfold P873.child
  split_ifs with h
  · simp
  · refine ⟨by simp,fun h' => h ?_⟩
    have := congrArg List.dropLast h'
    simpa using this

/-- A child of a late caller is late. -/
theorem late_child (F : P1471.Spot x.primary ω) {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {a : S12.Address} {m : MosaicMarks}
    {e : S12.Address} (h : Late x c b i a (ω,m) e) (n : ℕ) : Late x c b i a (ω,m) (P873.child e n) := by
  have hu : P1159.Under e (P873.child e n) := by rw [← child_below]; exact P1471.below_len
  filter_upwards [h,F.fine.full (P873.child e n)] with j ⟨d,d',h1,h2,h3⟩ ⟨g,h4,_⟩
  exact ⟨d,g,h1,h4,(P1159.sub_of_under h4 h2 hu).trans_ssubset h3⟩

/-- **(B) at one sample.** -/
theorem cell_nodes (F : P1471.Spot x.primary ω) (hK : ∀ a, ∃ n w, (x.primary.limit ω).tree (P873.child a n) = .inr w ∧ w.2.1 = true)
    {c : FiniteChartCode} {m : MosaicMarks} (hR : P1471.Rope c x.primary.scale (fun j => x.primary.finite j ω) (x.primary.limit ω).tree m)
    (b : Fin c.blocks) (i : ℕ) (a : S12.Address) :
    (spatialUpperLimit fun j => x.primary.placement ω j '' refinedCell c b (x.primary.finite j ω) (x.primary.scale j) m (.inl (i,a))) =
      ⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit ω).tree e ∧ Late x c b i a (ω,m) e}, limitCell x ω e) := by
  rw [P1471.cell_limit F hR b i a]
  refine subset_antisymm (fun z hz => mem_iInter.2 fun n => Metric.mem_closure_iff.2 fun ε hε => ?_) ?_
  · obtain ⟨A,hA⟩ := F.mesh (ε/4) (by positivity)
    -- numbers which are late enough: outside of A, and all children have a number ≥ n
    have hfin : ((A : Set S12.Address) ∪ List.dropLast '' {e : S12.Address | Encodable.encode e < n}).Finite :=
      A.finite_toSet.union (((finite_lt_nat n).preimage Encodable.encode_injective.injOn).image _)
    obtain ⟨M,hM⟩ := (hfin.image Encodable.encode).bddAbove
    obtain ⟨w,hw,hzw⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz (M+1)) (ε/4) (by positivity)
    obtain ⟨e,⟨he,hs⟩,hwe⟩ := mem_iUnion₂.1 hw
    have hout : e ∉ (A : Set S12.Address) ∪ List.dropLast '' {e : S12.Address | Encodable.encode e < n} := fun h => by
      have := hM (mem_image_of_mem _ h)
      omega
    obtain ⟨k,u,hu,hpos⟩ := hK e
    obtain ⟨y,hy⟩ := limitCell_nonempty F (P873.child e k)
    have hn : n ≤ Encodable.encode (P873.child e k) := by
      by_contra h
      exact hout (.inr ⟨_,not_le.1 h,child_dropLast e k⟩)
    refine ⟨y,mem_iUnion₂.2 ⟨_,⟨hn,⟨(child_ne e k).1,(child_ne e k).2,u,hu,hpos⟩,late_child F hs k⟩,hy⟩,?_⟩
    obtain ⟨w',hw',h1⟩ := Metric.mem_closure_iff.1 hwe (ε/4) (by positivity)
    obtain ⟨y',hy',h2⟩ := Metric.mem_closure_iff.1 (limitCell_sub F e (limitCell_child e k hy)) (ε/4) (by positivity)
    have h3 := hA e (fun h => hout (.inl h)) (P1160.present_all F.fine.good e) w' hw' y' hy'
    rw [dist_comm] at h2
    linarith [dist_triangle4 z w w' y',dist_triangle z y' y]
  · refine iInter_mono fun n => closure_mono (iUnion₂_subset fun e he => ?_)
    exact (limitCell_sub F e).trans (subset_biUnion_of_mem (u := fun e => closure ((x.primary.limit ω).cell e))
      (show e ∈ {e | n ≤ Encodable.encode e ∧ P1471.Late c b i a x.primary ω m e} from ⟨he.1,he.2.2⟩))

end one

/-- **(B)** -/
theorem cellFromNodes (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CellFromNodes := by
  intro κ Ω _ x T F L hx c hc b i a
  have hp := P599.marked_of_surface κ x hx.1
  obtain ⟨ν,B,-,-,hB,dx⟩ := P1471.trees h1 h3 κ
  obtain ⟨-,-,hP,mf,-⟩ := (P1471.kind_of hp).basic
  have := P599.Cut.markLaw_sfinite
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (mf j)))
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [P1471.knots_ae h1 h3 hp c (dx Ω x.primary hp).2 bound,
    Measure.quasiMeasurePreserving_fst.ae ((P1471.spot_ae h1 h3 hp).and (positive_kid h1 h3 (P1471.kind_of hp)))] with z a1 a2 hz
  exact cell_nodes a2.1 a2.2 (P1471.Knots.rope hB hP (a1 hz)) b i a

end CriticalFK.P1822
#print axioms CriticalFK.P1822.cellFromNodes
