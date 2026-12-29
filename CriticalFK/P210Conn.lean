import CriticalFK.P210Cell

/-! P210 (Lemma 6.5): connected sets which miss the cells. In the chart of a node such a set lies on
the curve of the node, or in one pocket, and then it touches the boundary only at the base. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {z : Cvs} {c : Curve} {p : Pocket}

theorem cell_cls {m : ℕ} {j : Idx m} (hj : ok z m j) {σ : Side} (ht : ty m j = .cell σ) : pc z m j ⊆ ded z m :=
  fun _ hw => mem_iUnion₂.2 ⟨j, ⟨hj, by rw [ht]; exact id⟩, hw⟩

theorem cell_sph (h : Nice z) {m : ℕ} {j : Idx m} (hj : ok z m j) {σ : Side} (ht : ty m j = .cell σ) :
    cht z m j '' half ⊆ pt '' cls z := by
  rw [← (h.cht hj).pt_reg]
  exact image_mono ((cell_cls hj ht).trans (subset_iUnion _ m))

theorem cell_val (h : Nice z) {m : ℕ} {j : Idx m} (hj : ok z m j) {σ : Side} (ht : ty m j = .cell σ) {w : ℂ} (hw : pt w ∈ cht z m j '' half) :
    mlim z w = σ.sign * lam 4 := by
  rw [← (h.cht hj).pt_reg] at hw
  obtain ⟨u, ⟨v, hv, rfl⟩, e⟩ := hw
  rw [← OnePoint.coe_injective e, mlim_at h.thin.1 (cell_cls hj ht ⟨v, hv, rfl⟩), mn_at (h.thin.1 m) hj hv, ht]
  rfl

/-- The curves of the nodes miss the cells. -/
theorem curve_off (h : Nice z) {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : (ty n i).live) :
    Disjoint (cht z n i '' (half ∩ (z n i).trace)) (pt '' cls z) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨⟨v, hv, rfl⟩, hvt⟩, rfl⟩ ⟨w, hw, e⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 hw
  have h1 : w ∈ out z (n + 1) := out_anti h.thin.1 (le_max_right m (n + 1)) (ded_out z _ (ded_mono z (le_max_left m (n + 1)) hm))
  rw [out_succ (h.thin.1 (n + 1))] at h1
  refine h1.2 (mem_iUnion₂.2 ⟨i, hi, v, ⟨hv, by rw [ite_eq_left hl]; exact hvt⟩, ?_⟩)
  exact OnePoint.coe_injective (((h.cht hi).at_pt hv).1.trans e.symm)

theorem shore_half {s : Side} {w : Sph} (h : w ∈ sideShore s) : w ∉ half := by
  rintro ⟨v, hv, rfl⟩
  rcases shore_cases h with e | ⟨x, -, e⟩
  · exact OnePoint.coe_ne_infty v e
  · have h4 : v = (x : ℂ) := OnePoint.coe_injective e
    rw [h4] at hv
    exact absurd (show (0 : ℝ) < (x : ℂ).im from hv) (by simp)

theorem base_half (hp : p.ofChord c) {w : Sph} (h : w ∈ p.base) : w ∉ half := shore_half (side_base hp rfl h)

/-- **Near an inner point of the curve of a node there are only cells and the curve.** -/
theorem near_arc (h : Nice z) {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : (ty n i).live) {w : Sph} (hw : w ∈ half) (hwt : w ∈ (z n i).trace) :
    ∃ N, IsOpen N ∧ w ∈ N ∧ ∀ u ∈ N, u ∈ half → u ∉ (z n i).trace → cht z n i u ∈ pt '' cls z := by
  have hf := h.fit hl
  have hc := hf.1
  obtain ⟨w0, hw0, rfl⟩ := hw
  have him : 0 < w0.im := hw0
  set V : Set Sph := pt '' Metric.ball w0 (w0.im / 2) with hV
  have hVo : IsOpen V := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hVc : closure V ⊆ half := by
    have h1 : closure V ⊆ pt '' Metric.closedBall w0 (w0.im / 2) :=
      closure_minimal (image_mono Metric.ball_subset_closedBall) ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    refine h1.trans ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v, ?_, rfl⟩
    have h2 := (Complex.abs_im_le_norm (v - w0)).trans (mem_closedBall_iff_norm.1 hv)
    have h3 := (abs_le.1 h2).1
    rw [Complex.sub_im] at h3
    show 0 < v.im
    linarith
  have hfin : ∀ s, {D : Window | ∃ p : Pocket, p.ofChord (z n i) ∧ p.side = s ∧ p.dom = D ∧ ∀ t ∈ sideContacts s (z n i), ¬ closure (onSphere p.dom) ⊆ (closure V)ᶜ}.Finite :=
    fun s => big_finite hc s fun t ht => isClosed_closure.isOpen_compl.mem_nhds fun h => shore_half ht.2 (hVc h)
  have key : ∀ D : Window, ∃ N, IsOpen N ∧ pt w0 ∈ N ∧ ((∃ p : Pocket, p.ofChord (z n i) ∧ p.dom = D) → ∀ u ∈ N, u ∈ onSphere D → cht z n i u ∈ pt '' cls z) := by
    intro D
    by_cases hD : ∃ p : Pocket, p.ofChord (z n i) ∧ p.dom = D
    · obtain ⟨p, hp, rfl⟩ := hD
      by_cases hcl : pt w0 ∈ closure (onSphere p.dom)
      · obtain ⟨t, ht, e⟩ := hwt
        rw [← e] at hcl ⊢
        have h1 := (N6_6Region.run_mem hp hc.1 ht).1 hcl
        obtain ⟨c1, c2⟩ := side_contacts hp rfl
        have h2 : (z n i).run t ∈ half := e ▸ ⟨w0, hw0, rfl⟩
        have h3 : t ∈ Ioo p.first p.last := ⟨lt_of_le_of_ne h1.1 fun e' => shore_half c1.2 (e' ▸ h2), lt_of_le_of_ne h1.2 fun e' => shore_half c2.2 (e' ▸ h2)⟩
        obtain ⟨K, hK, ⟨m, j, hj, htj, e3⟩, hnear⟩ := cell_near h hi hl hp
        obtain ⟨N, hN, h4, h5⟩ := hnear t h3
        exact ⟨N, hN, h4, fun _ u hu hud => cell_sph h hj htj (e3 ▸ mem_image_of_mem _ (h5 ⟨hu, hud⟩))⟩
      · exact ⟨_, isClosed_closure.isOpen_compl, hcl, fun _ u hu hud => (hu (subset_closure hud)).elim⟩
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h => (hD h).elim⟩
  choose N hN hwN hNs using key
  have hfa := (hfin .left).union (hfin .right)
  refine ⟨V ∩ ⋂ D ∈ _, N D, hVo.inter (hfa.isOpen_biInter fun D _ => hN D), ⟨⟨w0, Metric.mem_ball_self (by positivity), rfl⟩, mem_iInter₂.2 fun D _ => hwN D⟩, fun u hu huh hut => ?_⟩
  obtain ⟨p, hp, hup⟩ := pocket_at hf (subset_closure huh) hut
  have h1 : u ∈ onSphere p.dom := hup.resolve_right fun hb => base_half hp hb huh
  have h2 : ∀ t : ℝ, ¬ closure (onSphere p.dom) ⊆ (closure V)ᶜ := fun _ h => h (subset_closure h1) (subset_closure hu.1)
  refine hNs p.dom ⟨p, hp, rfl⟩ u (mem_iInter₂.1 hu.2 p.dom ?_) h1
  cases hs : p.side
  · exact Or.inl ⟨p, hp, hs, rfl, fun t _ => h2 t⟩
  · exact Or.inr ⟨p, hp, hs, rfl, fun t _ => h2 t⟩

/-- A connected set of inner points which misses the cells and meets the curve lies on it. -/
theorem on_curve (h : Nice z) {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : (ty n i).live) {S : Set Sph} (hS : IsPreconnected S) (hSh : S ⊆ half)
    (hd : Disjoint (cht z n i '' S) (pt '' cls z)) (hn : (S ∩ (z n i).trace).Nonempty) : S ⊆ (z n i).trace := by
  refine conn_sub hS (fun w hw => ?_) (fun w _ hcl => (N9_8.isClosed_trace _).closure_eq ▸ hcl) hn
  obtain ⟨N, hN, hwN, h1⟩ := near_arc h hi hl (hSh hw.1) hw.2
  exact ⟨N, hN, hwN, fun u hu => by_contra fun hut => disjoint_left.1 hd (mem_image_of_mem _ hu.2) (h1 u hu.1 (hSh hu.2) hut)⟩

/-- A connected set off the curve which misses the cells lies in one pocket, and does not come near the inner part of its arc. -/
theorem off_curve (h : Nice z) {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : (ty n i).live) {S : Set Sph} (hS : IsPreconnected S) (hSn : S.Nonempty)
    (hSh : S ⊆ closure half) (hd : Disjoint (cht z n i '' (S ∩ half)) (pt '' cls z)) (hn : Disjoint S (z n i).trace) :
    ∃ p : Pocket, p.ofChord (z n i) ∧ S ⊆ onSphere p.dom ∪ p.base ∧ ∀ t ∈ Ioo p.first p.last, (z n i).run t ∉ closure S := by
  have hf := h.fit hl
  obtain ⟨p, hp, hSp⟩ := in_pocket hf hS hSn hSh hn
  refine ⟨p, hp, hSp, fun t ht hcl => ?_⟩
  obtain ⟨K, hK, ⟨m, j, hj, htj, e3⟩, hnear⟩ := cell_near h hi hl hp
  obtain ⟨N, hN, h4, h5⟩ := hnear t ht
  have h6 : (z n i).run t ∉ sideShore p.side := fun h7 =>
    disjoint_left.1 (gap_side hf.1 hp rfl) ht ⟨⟨hp.1.trans ht.1.le, ht.2.le.trans hp.2.2.1⟩, h7⟩
  obtain ⟨u, ⟨huN, hus⟩, huS⟩ := mem_closure_iff.1 hcl _ (hN.inter isClosed_closure.isOpen_compl) ⟨h4, h6⟩
  rcases hSp huS with hu | hu
  · exact disjoint_left.1 hd (mem_image_of_mem _ ⟨huS, (N6_6Region.dom_in hp hu).1⟩) (cell_sph h hj htj (e3 ▸ mem_image_of_mem _ (h5 ⟨huN, hu⟩)))
  · exact hus (side_base hp rfl hu)

end CriticalFK.P210
