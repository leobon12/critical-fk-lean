import CriticalFK.P740Jordan
import CriticalFK.P740Punct
import IGBlueprint.Lib.N39_2FinFork

/-! P740: every cell of the half layer of a Dirichlet window with a simple rim has a
simple rim. Bounded windows: P25/L6.5. Exterior windows: the closed Jordan chart of the
spherical domain, with the preimage of the pole removed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Bornology IGBlueprint
open scoped Classical
namespace CriticalFK.P740
open S10 S11 ST3 P221 P201

theorem ball_jordan (t : ℂ) : IsJordanWindow ⟨Metric.ball t 1, Metric.isOpen_ball⟩ := by
  refine ⟨?_, Metric.isBounded_ball⟩
  have h := IGBlueprint.Lib.N39_2Fin.jordan_tr (Q := points dWin) round_isJordanWindow.1 t
  have he : Metric.ball t 1 = (· + t) '' Metric.ball (0 : ℂ) 1 := by
    ext z
    simp only [Metric.mem_ball, mem_image, dist_eq_norm, sub_zero]
    constructor
    · exact fun hz => ⟨z - t, hz, sub_add_cancel z t⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  change JordanDisk (pt '' Metric.ball t 1)
  have hd : points dWin = Metric.ball (0 : ℂ) 1 := Metric.isOpen_ball.interior_eq
  rw [he, ← hd]; exact h

/-- Images of Jordan disks under a map injective on a closed disc: only the rim is needed. -/
theorem image_frontier {F : SphereMap} {V S : Region} (hF : Extended F disc V)
    (hi : InjOn F (closure disc)) (hne : Vᶜ.Nonempty) (hS : IsOpen S) (hSd : S ⊆ disc) :
    IsOpen (F '' S) ∧ frontier (F '' S) = F '' frontier S := by
  have ho := unif_open hF.1 hne hS hSd
  have hcl : closure S ⊆ closure disc := closure_mono hSd
  have hc : closure (F '' S) = F '' closure S := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image_of_continuousOn (hF.2.mono hcl)).isClosed
    · exact (hF.2.mono hcl).image_closure
  exact ⟨ho, by rw [ho.frontier_eq, hS.frontier_eq, hc,
    (hi.mono hcl).image_sdiff_subset subset_closure]⟩

/-- The cells of the transferred layer are the images of the cells, without the puncture. -/
theorem cell_of_punct {D U : Window} {q : ℂ} {f g : ℂ → ℂ} (P : Punct D U q f g)
    {A : Layer} {n : ℕ} (hn : CellIndex U (tr D U (pn D q) U f g A) n) :
    ∃ j, CellIndex D A j ∧ points (cell U (tr D U (pn D q) U f g A) n) =
      f '' (points (cell D A j) \ {q}) := by
  set E := cell U (tr D U (pn D q) U f g A) n with hE
  have hEU : points E ⊆ points U := P202.cell_le' _ _ _
  have hs : g '' points E ⊆ points D \ A.trace := by
    rintro _ ⟨x, hx, rfl⟩
    exact (P201.tr_off P.toU (hEU hx)).mp (P214.cell_subset _ _ _ hx)
  obtain ⟨j, hj, hgj⟩ := P211.conn_in_cell
    ((show (points E).Nonempty from ⟨_, P211.cell_nonempty hn⟩).image g)
    ((P211.cell_preconn _ _ _).image g (P.hg.1.continuousOn.mono hEU)) hs
  have h1 : points E ⊆ f '' (points (cell D A j) \ {q}) := by
    intro x hx
    exact ⟨g x, ⟨hgj (mem_image_of_mem g hx), (P.hg.2.mapsTo (hEU hx)).2⟩,
      P.fg x (hEU hx)⟩
  refine ⟨j, hj, h1.antisymm ?_⟩
  have hCD : points (cell D A j) ⊆ points D := P202.cell_le' _ _ _
  have hsub : points (cell D A j) \ {q} ⊆ (pn D q : Set ℂ) := fun z hz => ⟨hCD hz.1, hz.2⟩
  have hcon : IsPreconnected (points (cell D A j) \ {q}) := by
    have h := P.toD.cc (points (cell D A j)) (cell D A j).isOpen (P211.cell_preconn _ _ _) hCD
    convert h using 1
    ext z
    exact ⟨fun hz => ⟨hz.1, hsub hz⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
  have himg : f '' (points (cell D A j) \ {q}) ⊆
      points U \ (tr D U (pn D q) U f g A).trace := by
    rintro _ ⟨z, hz, rfl⟩
    have hU := P.hf.2.mapsTo (hsub hz)
    refine (P201.tr_off P.toU hU).mpr ?_
    rw [P.gf z (hsub hz)]
    exact P214.cell_subset _ _ _ hz.1
  obtain ⟨x, hx⟩ : (points E).Nonempty := ⟨_, P211.cell_nonempty hn⟩
  obtain ⟨m, _, hm⟩ := P211.conn_in_cell ⟨x, h1 hx⟩
    (hcon.image f (P.hf.1.continuousOn.mono hsub)) himg
  have hnm : n = m := P202.cell_unique hx (hm (h1 hx))
  subst hnm
  exact fun z hz => hm hz

theorem rimmed_of_image {W : Window} {F : SphereMap} {V S : Region} (hF : Extended F disc V)
    (hi : InjOn F (closure disc)) (hne : Vᶜ.Nonempty) (hS : JordanDisk S) (hSd : S ⊆ disc)
    (hW : pt ⁻¹' (F '' S) = points W) (hp : pole ∉ F '' frontier S) : Rimmed W := by
  have ho : IsOpen S := by obtain ⟨_, hh, _⟩ := hS; exact hh.1.2.1.1
  obtain ⟨_, hfr⟩ := image_frontier hF hi hne ho hSd
  obtain ⟨⟨η, he, hη⟩, htr⟩ := P38.jordanBoundary_spec S hS
  rw [← he, trace_loopOf] at htr
  have hm : ∀ x, η x ∈ closure disc := fun x =>
    closure_mono hSd (frontier_subset_closure (htr ▸ mem_range_self x))
  refine ⟨⟨fun x => F (η x), hF.2.comp_continuous η.continuous hm⟩,
    fun x y h => hη (hi (hm x) (hm y) h), ?_⟩
  rw [rim_eq hW (hfr ▸ hp), hfr, ← htr, ← range_comp]
  rfl

theorem rimmed_punct_cell {t q : ℂ} {U : Window} {f g : ℂ → ℂ} {F : SphereMap}
    (hF : Extended F disc (onSphere U ∪ {pole})) (hi : InjOn F (closure disc))
    (P : Punct ⟨Metric.ball t 1, Metric.isOpen_ball⟩ U q f g) (hq : F (pt (q - t)) = pole)
    (hf : ∀ z ∈ pn ⟨Metric.ball t 1, Metric.isOpen_ball⟩ q, pt (f z) = F (pt (z - t)))
    {A : Layer} (hA : frontier (Metric.ball t 1) ⊆ A.trace) (hqA : q ∉ A.trace)
    (hJ : ∀ j, CellIndex ⟨Metric.ball t 1, Metric.isOpen_ball⟩ A j →
      IsJordanWindow (cell ⟨Metric.ball t 1, Metric.isOpen_ball⟩ A j))
    {n : ℕ} (hn : CellIndex U (tr ⟨Metric.ball t 1, Metric.isOpen_ball⟩ U
      (pn ⟨Metric.ball t 1, Metric.isOpen_ball⟩ q) U f g A) n) :
    Rimmed (cell U (tr ⟨Metric.ball t 1, Metric.isOpen_ball⟩ U
      (pn ⟨Metric.ball t 1, Metric.isOpen_ball⟩ q) U f g A) n) := by
  obtain ⟨j, hj, he⟩ := cell_of_punct P hn
  set D : Window := ⟨Metric.ball t 1, Metric.isOpen_ball⟩ with hD
  have hCD : points (cell D A j) ⊆ Metric.ball t 1 := P202.cell_le' _ _ _
  have hb : ∀ z ∈ Metric.ball t 1, pt (z + -t) ∈ disc := fun z hz => ⟨z + -t, by
    change _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, ← sub_eq_add_neg, ← dist_eq_norm]; exact hz, rfl⟩
  have hSd : pt '' ((· + -t) '' points (cell D A j)) ⊆ disc := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hb z (hCD hz)
  have hne : (onSphere U ∪ {pole})ᶜ.Nonempty := by
    rw [ext_compl]; exact P.uc.nonempty.image _
  refine rimmed_of_image hF hi hne
    (IGBlueprint.Lib.N39_2Fin.jordan_tr (hJ j hj).1 (-t)) hSd ?_ ?_
  · rw [he]
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hz⟩
      have hwq : w ≠ q := by
        rintro rfl
        have : F (pt (w + -t)) = pole := by rw [← sub_eq_add_neg]; exact hq
        exact OnePoint.coe_ne_infty z (hz.symm.trans this)
      refine ⟨w, ⟨hw, hwq⟩, OnePoint.coe_injective ?_⟩
      exact (hf w ⟨hCD hw, hwq⟩).trans (by rw [sub_eq_add_neg]; exact hz)
    · rintro ⟨w, ⟨hw, hwq⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
      exact ((hf w ⟨hCD hw, hwq⟩).trans (by rw [sub_eq_add_neg])).symm
  · rintro ⟨y, hy, hyp⟩
    have hqd : pt (q + -t) ∈ disc := hb q P.qD
    have hyq : y = pt (q + -t) := hi (closure_mono hSd (frontier_subset_closure hy))
      (subset_closure hqd) (hyp.trans (by rw [← sub_eq_add_neg]; exact hq.symm))
    rw [hyq] at hy
    have h1 : q + -t ∈ frontier ((· + -t) '' points (cell D A j)) := by
      have h := preimage_frontier_pt (pt '' ((· + -t) '' points (cell D A j)))
      rw [show pt ⁻¹' (pt '' ((· + -t) '' points (cell D A j))) =
        (· + -t) '' points (cell D A j) from preimage_image_eq _ OnePoint.coe_injective] at h
      rw [← h]; exact hy
    rw [show ((· + -t) : ℂ → ℂ) = Homeomorph.addRight (-t) from rfl,
      ← Homeomorph.image_frontier] at h1
    obtain ⟨w, hw, hwe⟩ := h1
    have hwq : w = q := add_right_cancel hwe
    exact hqA (P211.frontier_cell (V := D) (A := A) hA j (hwq ▸ hw))

theorem tv_half {U : Window} (hU : IsDirichletDomain U) (m : ℝ) :
    TwoValuedMap U (m * heightGap) heightGap heightGap (halfLayer U m) :=
  P201.U6_1a_new.1.1 U hU _ _ _ heightGap_pos heightGap_pos (by linarith [heightGap_pos])

/-- **One step.** -/
theorem rimmed_cells {U : Window} (hU : IsDirichletDomain U) (hr : Rimmed U) (m : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => m * heightGap), ∀ n, CellIndex U (halfLayer U m h) n →
      Rimmed (cell U (halfLayer U m h) n) := by
  obtain ⟨G, hG, _, ⟨rfl, hb⟩ | rfl⟩ := jordan_of_rimmed hU hr
  · filter_upwards [P212.jordan_cells L6_5_closed U ⟨hG, hb⟩ m] with h hh n hn
    have hj := hh n hn
    refine rimmed_of_jordan hj.1 (preimage_image_eq _ OnePoint.coe_injective) ?_
    rw [P38.frontier_onSphere_of_bounded hj.2]
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  · obtain ⟨F, hF, hi⟩ := hG
    obtain ⟨t, q, f, g, P, hq, hf⟩ := exists_punct_of hF.1
    have hUD : IsDirichletDomain U := Or.inr ⟨F, hF.1⟩
    set D : Window := ⟨Metric.ball t 1, Metric.isOpen_ball⟩ with hD
    have hDJ : IsJordanWindow D := ball_jordan t
    obtain ⟨E, hE, hEk⟩ := exists_inv P (m * heightGap)
    have ha := heightGap_pos
    have hab : 2 * heightGap ≤ heightGap + heightGap := by linarith
    have hT := tv_half (P212.isDirichlet_of_jordan hDJ) m
    have hX := ex_map P hUD hE hEk ha ha hT
    have heq := maps_agree (P201.U6_1a_new.2.1 U hUD (m * heightGap)
      heightGap heightGap ha ha hab).2 hX
    have hv := graph_pair hT (p := fun _ A => ValidLayer D A)
      (hT.2.2.2.1.mono fun x hx => hx.1)
    have hh := pull_ae P hUD hE hEk (p := fun k =>
      (∀ n, CellIndex D (halfLayer D m k) n → IsJordanWindow (cell D (halfLayer D m k) n)) ∧
      q ∉ (halfLayer D m k).trace ∧ ValidLayer D (halfLayer D m k)) (by
        filter_upwards [P212.jordan_cells L6_5_closed D hDJ m, miss P ha ha hT, hv]
          with k h1 h2 h3 using ⟨h1, h2, h3⟩)
    filter_upwards [heq, hh] with h he hh n hn
    have ht : (halfLayer U m h).trace =
        (tr D U (pn D q) U f g (halfLayer D m (E h))).trace := he.1.symm
    rw [P201.cell_congr' ht]
    exact rimmed_punct_cell hF hi P hq hf hh.2.2.1 hh.2.1 hh.1 ((P201.index_congr ht n).mp hn)

end CriticalFK.P740
