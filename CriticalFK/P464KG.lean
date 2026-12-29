import CriticalFK.P464Cover
import CriticalFK.P460Rim

/-! P464, `Q13_grid`, 26: **the head, the loops which it meets and the field** (`KG`, `exists_KG`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201 CriticalFK.P460
open CriticalFK.S10 (Layer CellIndex)
open scoped ENNReal NNReal
namespace CriticalFK.P464

/-- The path of the trunk up to its capacity `T`, in the open half-plane. -/
def Hd (T : ℝ≥0) (h : HField) : Set ℂ := H ∩ (sg w1 T (S44.line h)).finiteTrace

/-- The loop `n` meets the head. -/
def Tc (T : ℝ≥0) (h : HField) (n : ℕ) : Prop := CellIndex dWin (S44.loopLayer h) n ∧ (closure (S44.filling h n) ∩ Hd T h).Nonempty

/-- **The splitting belongs to the field.** -/
structure KG (T : ℝ≥0) (x : X2) (h : HField) : Prop where
  line : sg w1 T x.1.1 = sg w1 T (S44.line h)
  inn : ∀ n, CellIndex dWin (S44.loopLayer h) n → IsCompact (closure (S44.filling h n)) ∧ closure (S44.filling h n) ⊆ H
  tc : ∀ n, Tc T h n → ∃ q, x ∈ A2 T q ∧ lab q ≠ 0 ∧ S44.filling h n = cel (A2 T) (F2 T) x q ∧ (S44.loopLayer h).label n = lab q
  cel : ∀ q, x ∈ A2 T q → lab q ≠ 0 → ∃ n, Tc T h n ∧ S44.filling h n = cel (A2 T) (F2 T) x q ∧ (S44.loopLayer h).label n = lab q
  rgn : rgn (A2 T) (F2 T) x = H \ closure (Hd T h ∪ ⋃ n, ⋃ _ : Tc T h n, S44.ring h n)

/-! ### The trees in the cells with the value 0 -/

theorem tyT_ty0 : ∀ ν, tyT p2 ⟨.P, 0⟩ ν = ty0 p0 ν
  | [] => rfl
  | i :: ν => by show p2.nx (tyT p2 ⟨.P, 0⟩ ν) i.1 = _; rw [tyT_ty0 ν]; rfl

theorem Ts_TT : Ts p2 ⟨.P, 0⟩ = P460.TT := by
  have h : (fun ν => p2.St (tyT p2 ⟨.P, 0⟩ ν)) = fun ν => p0.St (ty0 p0 ν) := funext fun ν => by rw [tyT_ty0]; rfl
  unfold Ts P460.TT T0
  rw [h]; rfl

theorem Nf_NN : Typed.Nf p2 (tyT p2 ⟨.P, 0⟩) 0 = NN := by
  ext ν
  have e : tyT p2 ⟨.P, 0⟩ = ty0 p0 := funext tyT_ty0
  show ¬ (0 ≤ ν.length ∧ p2.Leaf (tyT p2 ⟨.P, 0⟩ ν)) ↔ ¬ (ν ≠ [] ∧ p0.Leaf (ty0 p0 ν))
  rw [e]
  refine not_congr ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨Nat.zero_le _, h.2⟩⟩
  rintro rfl; exact nlP h.2

/-- The final cells in the closed half-plane are inside. -/
def Rm (ω : Om) : Prop := ∀ ν, (Ts p2 ⟨.P, 0⟩).bd (Typed.Nf p2 (tyT p2 ⟨.P, 0⟩) 0) ω ν → (Ts p2 ⟨.P, 0⟩).ch ν ω '' closure half ⊆ half

theorem ae_Rm (h : S43.U6_1a) : ∀ᵐ ω ∂(Ts p2 ⟨.P, 0⟩).P, Rm ω := by
  unfold Rm
  rw [Nf_NN, Ts_TT]
  filter_upwards [ae_rim h] with ω hω
  have e : P201.sb [] ω = ω := funext fun κ => by show ω (κ ++ []) = ω κ; rw [List.append_nil]
  have := hω [] rfl
  rwa [e] at this

/-- The trees at all cells. -/
def Zr (y : J2 → Om) : Prop := ∀ q, lab q = 0 → Rm (y q)

theorem ae_Zr (h : S43.U6_1a) : ∀ᵐ x ∂m3, Zr x.2 := by
  refine ae_snd3 (q := fun q ω => lab q = 0 → Rm ω) fun q => ?_
  by_cases h0 : lab q = 0
  · have e : ft q = ⟨.P, 0⟩ := by unfold ft; rw [h0]
    rw [e]; exact (ae_Rm h).mono fun _ h _ => h
  · exact ae_of_all _ fun _ h => absurd h h0

/-- A connected set which meets an open set and is not inside meets the frontier. -/
theorem meet_frontier {B U : Set ℂ} (hB : IsPreconnected B) (hU : IsOpen U) (h1 : (B ∩ U).Nonempty) (h2 : (B ∩ Uᶜ).Nonempty) :
    (B ∩ frontier U).Nonempty := by
  by_contra h
  obtain ⟨z, hz, hz'⟩ := h2
  refine hz' (hB.subset_left_of_subset_union hU isClosed_closure.isOpen_compl (disjoint_left.2 fun w hw hw' => hw' (subset_closure hw)) ?_ h1 hz)
  intro w hw
  by_cases hwU : w ∈ U
  · exact Or.inl hwU
  · exact Or.inr fun hc => h ⟨w, hw, by rw [hU.frontier_eq]; exact ⟨hc, hwU⟩⟩

theorem inside_H {h : HField} {n : ℕ} (hn : closure (points (S10.cell dWin (S44.loopLayer h) n)) ⊆ IGBlueprint.D) :
    IsCompact (closure (S44.filling h n)) ∧ closure (S44.filling h n) ⊆ H := by
  have h1 : closure (points (S10.cell dWin (S44.loopLayer h) n)) ⊆ points dWin := fun z hz => by
    have := hn hz
    exact P88.mem_disk.2 (mem_ball_zero_iff.1 this)
  have hK : IsCompact (closure (points (S10.cell dWin (S44.loopLayer h) n))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_ball.subset hn)
  have h2 : IsCompact (S44.toHalf '' closure (points (S10.cell dWin (S44.loopLayer h) n))) :=
    hK.image_of_continuousOn (toHalf_onto.1.continuousOn.mono h1)
  have h3 : closure (S44.filling h n) ⊆ S44.toHalf '' closure (points (S10.cell dWin (S44.loopLayer h) n)) :=
    closure_minimal (image_mono subset_closure) h2.isClosed
  refine ⟨h2.of_isClosed_subset isClosed_closure h3, h3.trans ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact toHalf_onto.2.mapsTo (h1 hw)

/-- A cell of a tree with its closure inside. -/
theorem rm_compact {f : SphereMap} (hf : Gd f) (h : f '' closure half ⊆ half) : ∃ K, IsCompact K ∧ K ⊆ H ∧ V f ⊆ K := by
  have h1 : IsCompact (f '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hf.cont
  refine ⟨IGBlueprint.pt ⁻¹' (f '' closure half), ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff ?_).2 h1
    exact h.trans (image_subset_range _ _)
  · obtain ⟨w, hw, e⟩ := h hz
    exact OnePoint.coe_injective e ▸ hw
  · obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨IGBlueprint.pt w, subset_closure ⟨w, hw, rfl⟩, (hf.coe hw).2⟩

section
variable {T : ℝ≥0} {x : X2} {y : J2 → Om} {h : HField}

theorem ft_leaf {q : J2} (hq : x ∈ A2 T q) (h0 : lab q ≠ 0) : p2.Leaf (ft q) := by
  refine ⟨rfl, ?_⟩
  rcases lab_or hq with h | h | h
  · exact Or.inl h
  · exact absurd h h0
  · exact Or.inr h

/-- The cells with values are not split. -/
theorem cel3_eq {q : J2} (hq : x ∈ A2 T q) (h0 : lab q ≠ 0) : cel (A3 T) (F3 T) (x, y) ⟨q, []⟩ = cel (A2 T) (F2 T) x q := by
  ext z
  constructor
  · intro hz
    obtain ⟨-, w, hw, rfl⟩ := gcel_mem.1 hz
    exact ⟨hq, w, (fill_cut q).toCls.cel_sub _ _ hw, rfl⟩
  · rintro ⟨-, w, hw, rfl⟩
    exact gcel_mem.2 ⟨hq, w, by rw [leaf_cel (ft_leaf hq h0)]; exact hw, rfl⟩

theorem rgn2_off (hG : G2 T x) : rgn (A2 T) (F2 T) x ⊆ N4_5K.offTr (sg w1 T x.1.1) := by
  rw [← hG.base]
  intro z hz
  obtain ⟨q, hq, w, hw, rfl⟩ := mem_iUnion.1 hz
  exact mem_iUnion.2 ⟨q.1.1, hq.1.1, _, ((line_cut q.1.1).wk q.1.2 _).maps ((Ts_ok (kt_vt q.1.1 q.1.2)).gd q.2 _ |>.V_sub ⟨w, hw, rfl⟩), rfl⟩

theorem kg_of (hG : G2 T x) (hy : Zr y) (hm : Mate3 T (x, y) h)
    (hI : ∀ n, CellIndex dWin (S44.loopLayer h) n → closure (points (S10.cell dWin (S44.loopLayer h) n)) ⊆ IGBlueprint.D) : KG T x h := by
  have hC := cls2 T
  have hin := fun n hn => inside_H (hI n hn)
  have hHd : Hd T h = H ∩ (sg w1 T x.1.1).finiteTrace := by unfold Hd; rw [← hm.line]
  have hoff : ∀ z ∈ rgn (A2 T) (F2 T) x, z ∉ Hd T h := fun z hz hz' => (rgn2_off hG hz).2 (hHd.subset hz').2
  have hcel : ∀ q, x ∈ A2 T q → lab q ≠ 0 → ∃ n, Tc T h n ∧ S44.filling h n = cel (A2 T) (F2 T) x q ∧ (S44.loopLayer h).label n = lab q := by
    intro q hq h0
    obtain ⟨n, h1, -, h2, h3⟩ := cel_loop hm (q := ⟨q, []⟩) ⟨hq, (leaf_tA (ft_leaf hq h0)).2 rfl⟩
    rw [cel3_eq hq h0] at h2
    obtain ⟨a, b⟩ := hin n h1
    refine ⟨n, ⟨h1, ?_⟩, h2, h3⟩
    rw [h2] at a b ⊢
    rw [hHd]; exact hG.touch hq h0 a b
  have htc : ∀ n, Tc T h n → ∃ q, x ∈ A2 T q ∧ lab q ≠ 0 ∧ S44.filling h n = cel (A2 T) (F2 T) x q ∧ (S44.loopLayer h).label n = lab q := by
    intro n hn
    obtain ⟨⟨q, ν⟩, hq, -, h2, h3⟩ := loop_cel hm hn.1
    by_cases h0 : lab q = 0
    · exfalso
      have hgd := (Ts_ok (ft_vt q)).gd ν (y q)
      have e : ft q = ⟨.P, 0⟩ := by unfold ft; rw [h0]
      have h4 : (Ts p2 (ft q)).ch ν (y q) '' closure half ⊆ half := by
        have h5 := hy q h0
        have h6 : (Ts p2 (ft q)).bd (Typed.Nf p2 (tyT p2 (ft q)) 0) (y q) ν := hq.2
        unfold Rm at h5
        rw [← e] at h5
        exact h5 ν h6
      obtain ⟨K, hK, hKH, hKV⟩ := rm_compact hgd h4
      have h7 : S44.filling h n ⊆ F2 T q x '' K := by
        rw [h2]
        intro z hz
        obtain ⟨-, w, hw, rfl⟩ := gcel_mem.1 hz
        exact ⟨w, hKV hw.2, rfl⟩
      have h8 : closure (S44.filling h n) ⊆ F2 T q x '' K :=
        closure_minimal h7 (hK.image_of_continuousOn ((hC.wk q x).diff.continuousOn.mono hKH)).isClosed
      obtain ⟨z, hz, hz'⟩ := hn.2
      obtain ⟨w, hw, rfl⟩ := h8 hz
      exact hoff _ (mem_iUnion.2 ⟨q, hq.1, w, hKH hw, rfl⟩) hz'
    · have hν := (leaf_tA (ft_leaf hq.1 h0)).1 hq.2
      have hν : ν = [] := hν
      subst hν
      rw [cel3_eq hq.1 h0] at h2
      exact ⟨q, hq.1, h0, h2, h3⟩
  refine ⟨hm.line, hin, htc, hcel, ?_⟩
  have hring : ∀ n, Tc T h n → Disjoint (rgn (A2 T) (F2 T) x) (S44.ring h n) := fun n hn => by
    obtain ⟨q, hq, h0, h2, -⟩ := htc n hn
    refine disjoint_left.2 fun z hz hz' => ?_
    unfold S44.ring at hz'
    rw [h2, (hC.cel_open x q).frontier_eq] at hz'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    by_cases e : j = q
    · exact hz'.2 (e ▸ hj)
    · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz'.1 _ (hC.cel_open x j) hj
      exact disjoint_left.1 (hC.cel_disj x e) hw hw'
  refine Subset.antisymm (fun z hz => ⟨hC.sub x hz, fun hz' => ?_⟩) ?_
  · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz' _ (hC.op x) hz
    rcases hw' with hw' | hw'
    · exact hoff w hw hw'
    · obtain ⟨n, hn, hw'⟩ := mem_iUnion₂.1 hw'
      exact disjoint_left.1 (hring n hn) hw hw'
  · rintro z ⟨hz, hn⟩
    by_contra hzr
    rcases hG.cover ⟨hz, hzr⟩ with h1 | h1
    · exact hn (subset_closure (Or.inl (by rw [hHd]; exact ⟨hz, h1⟩)))
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl z hn
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h1 _ isOpen_ball (mem_ball_self hε)
      obtain ⟨q, ⟨hq, h0⟩, hw2⟩ := mem_iUnion₂.1 hw'
      obtain ⟨n, hTn, h2, -⟩ := hcel q hq h0
      obtain ⟨v, hv, hv'⟩ := meet_frontier (convex_ball z ε).isPreconnected (hC.cel_open x q) ⟨w, hw, hw2⟩
        ⟨z, mem_ball_self hε, fun h' => hzr (mem_iUnion.2 ⟨q, h'⟩)⟩
      refine hball hv (subset_closure (Or.inr (mem_iUnion₂.2 ⟨n, hTn, ?_⟩)))
      unfold S44.ring; rw [h2]; exact hv'

end

/-- **Almost surely the splitting belongs to the field.** -/
theorem exists_KG (hU : S43.U6_1a) {T : ℝ≥0} (h0 : 0 < T) (hG : ∀ᵐ c ∂chordal 4 w1, c ∈ Gc T) :
    ∃ N : Kernel X2 HField, Fk (A2 T) (F2 T) (fun q _ => lab q) N ∧ (m2 ⊗ₘ N).map Prod.snd = zeroLaw ∧ ∀ᵐ q ∂m2 ⊗ₘ N, KG T q.1 q.2 := by
  obtain ⟨N, hN, N3, hN3, e1, e2, h3⟩ := exists_mate3 h0 hG ⟨hU.1, hU.2.1⟩
  have := hN.mar
  have := hN3.mar
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have mm : Measurable fun q : X3 × HField => (q.1.1, q.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine ⟨N, hN, e2, ?_⟩
  have e3 : (m3 ⊗ₘ N3).map Prod.snd = zeroLaw := by rw [← e2, ← e1, Measure.map_map measurable_snd mm]; rfl
  have h4 := ae_inside hU
  rw [← e3] at h4
  rw [← e1]
  refine ae_map_of_ae mm ?_
  have h5 : ∀ᵐ q ∂m3 ⊗ₘ N3, G2 T q.1.1 ∧ Zr q.1.2 := by
    have h6 : ∀ᵐ x ∂m3, G2 T x.1 ∧ Zr x.2 := (ae_fst3 (ae_G2 hG)).and (ae_Zr hU)
    have e4 : (m3 ⊗ₘ N3).map Prod.fst = m3 := Measure.fst_compProd _ _
    rw [← e4] at h6
    exact ae_of_ae_map measurable_fst.aemeasurable h6
  filter_upwards [h3, h5, ae_of_ae_map measurable_snd.aemeasurable h4] with q a b c using kg_of b.1 b.2 a c

end CriticalFK.P464
