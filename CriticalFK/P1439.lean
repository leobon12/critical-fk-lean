import CriticalFK.P525Plan
import CriticalFK.P1439Sphere
import CriticalFK.P1439Cycle
import CriticalFK.P1439Inside
import CriticalFK.P1439Drawing

/-! P1439: a finite primal barrier in a small spherical ball contains a simple primal circuit,
with connected inside in the same ball and with no more edges (`P525.Gap6`). -/
noncomputable section
open Set Topology unitInterval
open scoped Classical
namespace CriticalFK.P1439
open ST1

theorem image_circuit {n : ℕ} (s : S19.FiniteSample n) (T : Sphere ≃ₜ Sphere)
    (E : Set (Low s T)) (w : List (S19.FiniteDart n))
    (h1 : ∀ a ∈ E, ∃ b ∈ w, b.1 = a.1.1) (h2 : ∀ b ∈ w, ∃ a ∈ E, a.1 = b) :
    (OnePoint.some : ℂ → Sphere) '' (net s T).tr E = T '' S19.circuitTrace s w := by
  rw [net_trace]
  unfold S19.circuitTrace
  rw [image_iUnion₂]
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨b, hb, he⟩ := h1 a ha
    refine ⟨b, hb, ?_⟩
    rcases same_edge he with h | h
    · rwa [← h]
    · rw [← trace_eq, h, arc_flip, trace_eq] at hx; exact hx
  · rintro ⟨b, hb, hx⟩
    obtain ⟨a, ha, rfl⟩ := h2 b hb
    exact ⟨a, ha, hx⟩

/-- The certificate for a cycle of the net. -/
theorem circuit_of_arc {n : ℕ} (s : S19.FiniteSample n) (T : Sphere ≃ₜ Sphere)
    {a : Low s T} {l : List (Low s T)}
    (h : (net s T).Arc ((net s T).e a 1) ((net s T).e a 0) l)
    (hk : ∀ b ∈ l, (net s T).k b ≠ (net s T).k a) :
    S19.IsSimplePrimalCircuit s ((a :: l).map Subtype.val) := by
  have hinj : ∀ L : List (Low s T), (L.map fun b => (net s T).e b 0).Nodup →
      ((L.map Subtype.val).map (S19.origin s)).Nodup := by
    intro L hL
    rw [List.Nodup, List.pairwise_map, List.pairwise_map]
    rw [List.Nodup, List.pairwise_map] at hL
    exact hL.imp fun {b c} h h' => h ((net_zero s T b c).2 h')
  refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
  · apply hinj
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact h.last b hb he
  · intro i hi
    have hlen : ((a :: l).map Subtype.val).length = l.length + 1 := by simp
    rw [hlen] at hi ⊢
    have hget : ∀ j < l.length + 1, ((a :: l).map Subtype.val).getD j (root (S19.size n)) =
        ((a :: l).getD j a).1 := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj),
        List.getElem_map]
    rw [hget i hi, hget _ (Nat.mod_lt _ (Nat.succ_pos _)), ← net_one]
    have hlast : (net s T).e ((a :: l).getD i a) 1 =
        if i < l.length then (net s T).e (l.getD i a) 0 else (net s T).e a 0 := by
      cases i with
      | zero =>
        rcases h.head with ⟨rfl, hu⟩ | ⟨b, l', rfl, hu⟩
        · simpa using hu
        · simpa using hu
      | succ i => simpa using h.next a i (by omega)
    rw [hlast]
    by_cases hil : i < l.length
    · rw [ite_eq_left hil, Nat.mod_eq_of_lt (by omega)]; simp
    · have : i = l.length := by omega
      subst this
      rw [ite_eq_right hil, Nat.mod_self]; simp
  · rw [List.map_map, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, h.names⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact hk b hb he

theorem Gap6_of : CriticalFK.P525.Gap6 := by
  intro n s w z r R hr hrR hR1 hB
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hR : 0 < R := hr.trans hrR
  obtain ⟨T, hT⟩ := exists_turn z
  have hball : ∀ {q : ℝ}, 0 < q → q < Real.pi → ∀ y, rho z y < q ↔
      T y ∈ (OnePoint.some : ℂ → Sphere) '' Metric.ball 0 (Real.tan (q / 2)) := fun h h' y => by
    rw [hT y]; exact ball_zero h h' (T y)
  have hbR := hball hR (by linarith)
  have hbr := hball hr (by linarith)
  have tR := tan_pos' hR (by linarith)
  have tr := tan_pos' hr (by linarith)
  obtain ⟨hB1, hB2, hB3⟩ := hB
  -- the edges of the barrier stay away from the pole
  have hlow : ∀ b ∈ w, ∀ t, arc s T b t ≠ OnePoint.infty := by
    intro b hb t ht
    have h1 : arc s T b t ∈ T '' S19.edgeTrace s b := trace_eq s T b ▸ mem_range_self t
    obtain ⟨y, hy, he⟩ := h1
    obtain ⟨u, -, hu⟩ := (hbR y).1 (hB1 (mem_iUnion₂.2 ⟨b, hb, hy⟩))
    exact OnePoint.coe_ne_infty u (hu.trans (he.trans ht))
  let N := net s T
  let F : Finset (Edge (S19.size n)) := (w.map Prod.fst).toFinset
  have hF : ∀ i, i ∈ F ↔ ∃ b ∈ w, b.1 = i := by simp [F]
  have himg : (OnePoint.some : ℂ → Sphere) '' N.tr {b | N.k b ∈ F} = T '' S19.circuitTrace s w :=
    image_circuit s T _ w (fun a ha => (hF _).1 ha)
      (fun b hb => ⟨⟨b, hlow b hb⟩, (hF _).2 ⟨b, hb, rfl⟩, rfl⟩)
  have hin : ∀ u ∈ N.tr {b | N.k b ∈ F}, ∃ y ∈ S19.circuitTrace s w, T y = OnePoint.some u :=
    fun u hu => himg.subset (mem_image_of_mem _ hu)
  have hK1 : N.tr {b | N.k b ∈ F} ⊆ Metric.ball 0 (Real.tan (R / 2)) := by
    intro u hu
    obtain ⟨y, hy, he⟩ := hin u hu
    have := (hbR y).1 (hB1 hy)
    rwa [he, OnePoint.coe_injective.mem_set_image] at this
  have hK2 : Disjoint (Metric.ball 0 (Real.tan (r / 2))) (N.tr {b | N.k b ∈ F}) := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨y, hy, he⟩ := hin u hu'
    exact disjoint_left.1 hB2 ((hbr y).2 (he ▸ mem_image_of_mem _ hu)) hy
  have hlog := no_log_of_barrier (N.compact {b | N.k b ∈ F}) tR hK1 (by
    intro p hp0 hp1
    let q : C(I, Sphere) := ⟨fun t => T.symm (OnePoint.some (p t)),
      T.symm.continuous.comp (OnePoint.continuous_coe.comp p.continuous)⟩
    have hq : ∀ t, T (q t) = OnePoint.some (p t) := fun t => T.apply_symm_apply _
    obtain ⟨t, ht⟩ := hB3 q ((hbr _).2 (by
        rw [hq, hp0]; exact mem_image_of_mem _ (Metric.mem_ball_self tr)))
      (fun h => hp1 (by
        have := (hbR _).1 h
        rwa [hq, OnePoint.coe_injective.mem_set_image] at this))
    refine ⟨t, ?_⟩
    have : T (q t) ∈ T '' S19.circuitTrace s w := mem_image_of_mem _ ht
    rwa [← himg, hq, OnePoint.coe_injective.mem_set_image] at this)
  -- a simple cycle of these edges, and its inside
  obtain ⟨a, l, h1, h2, h3, h4⟩ := N.exists_cycle F (fun a ha t h => disjoint_left.1 hK2
    (Metric.mem_ball_self tr) (N.mem_tr.2 ⟨a, ha, t, h⟩)) hlog
  have hsub : N.tr {b | b ∈ a :: l} ⊆ N.tr {b | N.k b ∈ F} := N.tr_mono h3
  obtain ⟨c, hc, hi, hcr⟩ := N.cycle_curve h1 h2
  obtain ⟨O, hO, hOc, hOf, hO1, hO2⟩ := exists_inside c hc hi (hcr ▸ h4) tr tR
    (hcr ▸ hK2.mono_right hsub) (hcr ▸ hsub.trans hK1)
  have himg' : (OnePoint.some : ℂ → Sphere) '' N.tr {b | b ∈ a :: l} =
      T '' S19.circuitTrace s ((a :: l).map Subtype.val) :=
    image_circuit s T _ _ (fun b hb => ⟨b.1, List.mem_map_of_mem hb, rfl⟩)
      (fun b hb => by obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb; exact ⟨d, hd, rfl⟩)
  have he := OnePoint.isOpenEmbedding_coe (X := ℂ)
  have hOo : IsOpen ((OnePoint.some : ℂ → Sphere) '' O) := he.isOpenMap _ hO
  have hcomp : IsCompact (closure O) :=
    (isCompact_closedBall (0 : ℂ) (Real.tan (R / 2))).of_isClosed_subset isClosed_closure
      (hO2.trans Metric.ball_subset_closedBall)
  have hcl : closure ((OnePoint.some : ℂ → Sphere) '' O) = OnePoint.some '' closure O :=
    subset_antisymm (closure_minimal (image_mono subset_closure)
      (hcomp.image he.continuous).isClosed) (image_closure_subset_closure_image he.continuous)
  have hfr : frontier ((OnePoint.some : ℂ → Sphere) '' O) = OnePoint.some '' frontier O := by
    rw [hOo.frontier_eq, hcl, hO.frontier_eq, image_sdiff he.injective]
  refine ⟨(a :: l).map Subtype.val, T ⁻¹' (OnePoint.some '' O),
    ⟨circuit_of_arc s T h1 h2, hOo.preimage T.continuous, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← T.image_symm]
    exact (hOc.image _ he.continuous.continuousOn).image _ T.symm.continuous.continuousOn
  · rw [← T.preimage_frontier, hfr, hOf, hcr, himg', preimage_image_eq _ T.injective]
  · intro y hy
    exact image_mono hO1 ((hbr y).1 hy)
  · intro y hy
    rw [← T.preimage_closure, hcl] at hy
    exact (hbR y).2 (image_mono hO2 hy)
  · have hnd : ((a :: l).map N.k).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, h1.names⟩
      obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
      exact h2 b hb he
    have hle : ((a :: l).map N.k).toFinset ⊆ F := by
      intro i hi
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
      exact h3 b hb
    calc ((a :: l).map Subtype.val).length = ((a :: l).map N.k).toFinset.card := by
          rw [List.toFinset_card_of_nodup hnd]; simp
      _ ≤ F.card := Finset.card_le_card hle
      _ ≤ (w.map Prod.fst).length := List.toFinset_card_le _
      _ = w.length := by simp

end CriticalFK.P1439
