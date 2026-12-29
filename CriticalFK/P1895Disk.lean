import CriticalFK.P1895Orth

/-! P1895: the nodes of a disk: `cut` and the signed weights at a good sample; the sums up to a depth are bounded. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1241 P203 P38 P201 P1165 P1166

variable {U : Window} {c : ℝ} {h : Fld U}

theorem pole_closure {D : Set ℂ} (hD : Bornology.IsBounded D) : pole ∉ closure (pt '' D) := by
  obtain ⟨M, hM⟩ := hD.subset_closedBall 0
  have hK : IsClosed (pt '' Metric.closedBall (0 : ℂ) M) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  intro h
  obtain ⟨z, -, hz⟩ := closure_minimal (image_mono hM) hK h
  exact OnePoint.coe_ne_infty z hz

theorem node_pole (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) {u : List ℕ} (hn : u ≠ []) (hu : ActiveNode U c h u) :
    leftSign (nodeWall U c h u) = sg (pos U c h u) ∧
      ∃ E, P209.TwoSides (nodeWall U c h u).loop.trace (onSphere (nodeState U c h u).1) E ∧ pole ∈ E := by
  obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hn
  have hW := good_valid hU hf.good hn hu
  have h1 := wall_side hU hf.good hu
  have h2 := bounded_side hU hf.good hu
  have hp : pole ∉ onSphere (nodeState U c h (i :: t)).1 := P1868.pole_outside _
  cases hq : pos U c h (i :: t)
  · have e := h1.2 hq
    have hl : pole ∉ (nodeWall U c h (i :: t)).left := by
      change pole ∉ (nodeWall U c h (i :: t)).side .left; rw [e]; exact hp
    refine ⟨by rw [leftSign, ite_eq_right hl]; simp [sg], _, e ▸ P209.sides hW .left, ?_⟩
    have ht : pole ∉ (nodeWall U c h (i :: t)).loop.trace := by
      rw [node_trace hf.good hn hu]
      exact fun h3 => pole_closure (hU.subset (domain_suffix (List.nil_suffix))) (frontier_subset_closure h3)
    have h3 : pole ∈ (nodeWall U c h (i :: t)).side .left ∪ (nodeWall U c h (i :: t)).side Side.left.opp := by
      rw [(P209.sides hW .left).union]; exact ht
    exact h3.resolve_left hl
  · have e := h1.1 hq
    have hr : pole ∉ (nodeWall U c h (i :: t)).side .right := by rw [e]; exact hp
    have hl : pole ∈ (nodeWall U c h (i :: t)).side .left := by
      rcases h2 with h2 | h2
      · exact h2.1
      · by_contra h4
        have ht : pole ∉ (nodeWall U c h (i :: t)).loop.trace := by
          rw [node_trace hf.good hn hu]
          exact fun h3 => pole_closure (hU.subset (domain_suffix (List.nil_suffix))) (frontier_subset_closure h3)
        have h3 : pole ∈ (nodeWall U c h (i :: t)).side .right ∪ (nodeWall U c h (i :: t)).side Side.right.opp := by
          rw [(P209.sides hW .right).union]; exact ht
        exact h3.elim hr h4
    have hl' : pole ∈ (nodeWall U c h (i :: t)).left := hl
    exact ⟨by rw [leftSign, ite_eq_left hl']; simp [sg], _, e ▸ P209.sides hW .right, hl⟩

theorem inMass_node (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) (χ : PlaneTest) {u : List ℕ} (hn : u ≠ []) (hu : ActiveNode U c h u) :
    inMass χ (nodeWall U c h u).loop = cellMass U c h χ u := by
  obtain ⟨-, E, hE, hp⟩ := node_pole hU hf hn hu
  rw [inMass_eq _ hE hp, preimage_onSphere]; rfl

/-- The tree and its signs. -/
def tr (U : Window) (c : ℝ) (h : Fld U) : UnsignedTree := unsignedTree (signedDiskSystem U c h)
def sn (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) : Bool := slotSign (signedDiskSystem U c h) n

/-- Weight of a loop. -/
def wt (χ : ℂ → ℝ) (L : ST3.Loop) : ℝ := 2 * heightGap * inMass χ L

/-- Weight of a small loop. -/
def wtS (χ : ℂ → ℝ) (ε : ℝ) (L : ST3.Loop) : ℝ := if L.diameter < ε then wt χ L else 0

theorem measurable_wt (χ : PlaneTest) : Measurable (wt χ) := (measurable_inMass χ).const_mul _
theorem measurable_wtS (χ : PlaneTest) (ε : ℝ) : Measurable (wtS χ ε) :=
  (measurable_wt χ).ite (measurableSet_lt P38.measurable_loopDiameter measurable_const) measurable_const

def bd (χ : ℂ → ℝ) : ℝ := 2 * heightGap * ∫ z, |χ z|
theorem bd_nonneg (χ : ℂ → ℝ) : 0 ≤ bd χ := mul_nonneg (by have := heightGap_pos; positivity) (integral_nonneg fun _ => abs_nonneg _)

theorem abs_wt (χ : PlaneTest) (L : ST3.Loop) : |wt χ L| ≤ bd χ := by
  have hg := heightGap_pos
  rw [wt, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_inMass_le χ _) (by positivity)
theorem abs_wtS (χ : PlaneTest) (ε : ℝ) (L : ST3.Loop) : |wtS χ ε L| ≤ bd χ := by
  unfold wtS; split_ifs
  · exact abs_wt χ L
  · simpa using bd_nonneg χ

theorem sw_node (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) (χ : PlaneTest) (u : List ℕ) :
    sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h = nodeTerm U c h χ u := by
  unfold sw nodeTerm
  by_cases hu : u ≠ [] ∧ ActiveNode U c h u
  · have e0 : (tr U c h (Encodable.encode u)).isSome := (slot_iff u).2 hu
    rw [ite_eq_left e0, ite_eq_left hu]
    have e1 : slotLoop (tr U c h) (Encodable.encode u) = (nodeWall U c h u).loop := slot_loop hu
    have e2 : sn U c h (Encodable.encode u) = pos U c h u := slot_sign hu
    rw [e1, e2, wt, inMass_node hU hf χ hu.1 hu.2]; ring
  · have e0 : ¬ (tr U c h (Encodable.encode u)).isSome := fun h' => hu ((slot_iff u).1 h')
    rw [ite_eq_right e0, ite_eq_right hu]

/-- A slot of the tree with a large loop. -/
def Big (U : Window) (c : ℝ) (ε : ℝ) (h : Fld U) (u : List ℕ) : Prop :=
  (u ≠ [] ∧ ActiveNode U c h u) ∧ ε ≤ (nodeWall U c h u).loop.diameter

theorem big_finite {p : Bool} (hv : ValidSystem p (signedDiskSystem U c h)) {ε : ℝ} (hε : 0 < ε) : {u | Big U c ε h u}.Finite := by
  refine Set.Finite.of_finite_image (f := Encodable.encode) ((hv.2.2.1 ε hε).subset ?_) Encodable.encode_injective.injOn
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨nodeWall U c h u, ?_, hu.2⟩
  rw [signedDiskSystem_encode, signedNode, ite_eq_left hu.1]

/-- `cut` at a good sample is a finite sum over the nodes. -/
theorem cut_node (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) (χ : PlaneTest) {ε : ℝ} (F : Finset (List ℕ))
    (hF : ∀ u, Big U c ε h u → u ∈ F) :
    cut χ ε (signedDiskSystem U c h) = ∑ u ∈ F, sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h -
      ∑ u ∈ F, sw (tr U c) (sn U c) (wtS χ ε) (Encodable.encode u) h := by
  have key : ∀ u, (if (signedDiskSystem U c h (Encodable.encode u)).isSome ∧ ε ≤ (selectedWall (signedDiskSystem U c h) (Encodable.encode u)).loop.diameter
      then term χ (selectedWall (signedDiskSystem U c h) (Encodable.encode u)) else 0) =
      sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h - sw (tr U c) (sn U c) (wtS χ ε) (Encodable.encode u) h := fun u => by
    by_cases hu : u ≠ [] ∧ ActiveNode U c h u
    · have e0 : signedDiskSystem U c h (Encodable.encode u) = some (nodeWall U c h u) := by
        rw [signedDiskSystem_encode, signedNode, ite_eq_left hu]
      have e1 : slotLoop (tr U c h) (Encodable.encode u) = (nodeWall U c h u).loop := slot_loop hu
      have e2 : sn U c h (Encodable.encode u) = pos U c h u := slot_sign hu
      have e3 : (tr U c h (Encodable.encode u)).isSome := (slot_iff u).2 hu
      have e4 : selectedWall (signedDiskSystem U c h) (Encodable.encode u) = nodeWall U c h u := by rw [selectedWall, e0]; rfl
      rw [e4, e0]
      unfold sw
      rw [ite_eq_left e3, ite_eq_left e3, e1, e2, wtS, term, (node_pole hU hf hu.1 hu.2).1]
      by_cases hd : (nodeWall U c h u).loop.diameter < ε
      · rw [ite_eq_right (fun h => not_le.2 hd h.2), ite_eq_left hd, sub_self]
      · rw [ite_eq_left ⟨rfl, not_lt.1 hd⟩, ite_eq_right hd, wt]; ring
    · have e3 : ¬ (tr U c h (Encodable.encode u)).isSome := fun h' => hu ((slot_iff u).1 h')
      have e4 : ¬ (signedDiskSystem U c h (Encodable.encode u)).isSome := fun h' => e3 (by unfold tr unsignedTree; simpa using h')
      unfold sw
      rw [ite_eq_right e3, ite_eq_right e3, ite_eq_right fun h => e4 h.1, sub_zero]
  have h2 : ∀ n ∉ range (Encodable.encode : List ℕ → ℕ), (if (signedDiskSystem U c h n).isSome ∧ ε ≤ (selectedWall (signedDiskSystem U c h) n).loop.diameter
      then term χ (selectedWall (signedDiskSystem U c h) n) else 0) = 0 := by
    intro n hn
    rw [ite_eq_right]
    rintro ⟨h0, -⟩
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h0
    obtain ⟨s, hs, -⟩ := (signedDiskSystem_slot _ _ _ _ _).1 hW
    exact hn ⟨s, hs⟩
  unfold cut
  rw [← Function.Injective.tsum_eq Encodable.encode_injective (fun n hn => by by_contra h3; exact hn (h2 n h3)), ← Finset.sum_sub_distrib]
  simp_rw [key]
  refine tsum_eq_sum fun u hu => ?_
  rw [← key]
  refine ite_eq_right fun h3 => hu (hF u ?_)
  have h4 : u ≠ [] ∧ ActiveNode U c h u := (slot_iff u).1 (by unfold unsignedTree; simpa using h3.1)
  have e0 : signedDiskSystem U c h (Encodable.encode u) = some (nodeWall U c h u) := by
    rw [signedDiskSystem_encode, signedNode, ite_eq_left h4]
  refine ⟨h4, ?_⟩
  have h5 := h3.2
  rw [selectedWall, e0] at h5
  exact h5

/-- The sums up to a depth are bounded. -/
theorem sum_bounded (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) (χ : PlaneTest) {n : ℕ} (F : Finset (List ℕ)) (hF : ∀ u ∈ F, u.length ≤ n) :
    |∑ u ∈ F, sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h| ≤ (n + 1) * bd χ := by
  have hg := heightGap_pos
  let G := F.filter fun u => u ≠ [] ∧ ActiveNode U c h u
  have hi : Integrable (fun z => |χ z|) := (test_integrable χ).abs
  have h1 : |∑ u ∈ F, sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h| ≤ ∑ u ∈ G, 2 * heightGap * ∫ z in points (nodeState U c h u).1, |χ z| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [sw_node hU hf, nodeTerm]
    split_ifs with hu
    · rw [abs_mul, abs_mul, abs_sg, mul_one, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
    · simp
  refine h1.trans ?_
  rw [← Finset.mul_sum, bd, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∑ u ∈ G, ∫ z in points (nodeState U c h u).1, |χ z| = ∫ z, ∑ u ∈ G, (points (nodeState U c h u).1).indicator (fun z => |χ z|) z := by
    rw [integral_finsetSum _ fun u _ => hi.indicator (measurableSet_cell u)]
    exact Finset.sum_congr rfl fun u _ => (integral_indicator (measurableSet_cell u)).symm
  rw [h2, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun u _ => hi.indicator (measurableSet_cell u)) (hi.const_mul _) fun z => ?_
  dsimp only
  have h3 : ∑ u ∈ G, (points (nodeState U c h u).1).indicator (fun z => |χ z|) z = ((G.filter fun u => z ∈ points (nodeState U c h u).1).card : ℝ) * |χ z| := by
    simp only [indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h3]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h4 : (G.filter fun u => z ∈ points (nodeState U c h u).1).card ≤ (Finset.range (n + 1)).card := by
    refine Finset.card_le_card_of_injOn List.length (fun u hu => ?_) fun u hu v hv e => ?_
    · have := hF u (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).1
      simp only [Finset.coe_range, mem_Iio]; omega
    · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hu
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hv
      exact (suffix_of_mem_le hf (Finset.mem_filter.1 a1).2.2 (Finset.mem_filter.1 b1).2.2 e.le a2 b2).eq_of_length e
  rw [Finset.card_range] at h4
  exact_mod_cast h4

end CriticalFK.P1895
