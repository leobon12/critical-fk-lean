import CriticalFK.P1555Match

/-! P1555: the conditional law of a field on a large window given a layer which is read in a smaller one. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1555
open S10 P211 P736

/-- Disintegration commutes with restriction. -/
theorem fib_restrict {D V : Window} (hV : V ≤ D) (μ : Measure (Fld D)) [IsProbabilityMeasure μ]
    (ν : Measure (Fld V)) [IsProbabilityMeasure ν] (hν : μ.map (restrictField V) = ν)
    {G : Fld V → Layer} (hG : Measurable G) (hF : Measurable fun k : Fld D => G (restrictField V k)) :
    ∀ᵐ k ∂μ, (P212.fib μ (fun k => G (restrictField V k)) hF (G (restrictField V k))).map (restrictField V) =
      P212.fib ν G hG (G (restrictField V k)) := by
  have hr : Measurable (restrictField (U := D) V) := Lib.N2_3R.measurable_restrictField hV
  set κ := P212.fib μ (fun k => G (restrictField V k)) hF with hκ
  set F : Fld D → Layer := fun k => G (restrictField V k)
  have hSB : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  have hP : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have h1 : (μ.map F) ⊗ₘ (κ.map (restrictField V)) = μ.map fun k => (F k, restrictField V k) := by
    rw [Measure.compProd_map hr, P212.fib_joint, show (fun T : Fld D => (F T, T)) = fun T => (F T, id T) from rfl,
      Measure.map_map (measurable_id.prodMap hr) (hF.prodMk measurable_id)]
    rfl
  have h2 : (μ.map F) ⊗ₘ (P212.fib ν G hG) = μ.map fun k => (F k, restrictField V k) := by
    have e : μ.map F = ν.map G := by rw [← hν, Measure.map_map hG hr]; rfl
    rw [e, P212.fib_joint, ← hν, show (fun T : Fld V => (G T, T)) = fun T => (G T, id T) from rfl,
      Measure.map_map (hG.prodMk measurable_id) hr]
    rfl
  have : IsMarkovKernel (κ.map (restrictField V)) := Kernel.IsMarkovKernel.map _ hr
  have h3 := Kernel.ae_eq_of_compProd_eq (h1.trans h2.symm)
  filter_upwards [ae_of_ae_map hF.aemeasurable h3] with k hk
  rw [← hk, Kernel.map_apply _ hr]

theorem pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {r : X → Y} (hr : Measurable r)
    {μ : Measure X} {ν : Measure Y} (h : μ.map r = ν) {p : Y → Prop} (hp : ∀ᵐ y ∂ν, p y) : ∀ᵐ x ∂μ, p (r x) := by
  subst h; exact ae_of_ae_map hr.aemeasurable hp

/-- The node with a given domain and mean which reads the field of a large window. -/
def nd {D : Window} (V : Window) (m : ℝ) (k : Fld D) : HalfNode := rootNode V m (restrictField V k)

theorem ch_nd {D V : Window} (hV : V ≤ D) (m : ℝ) (k : Fld D) (i : ℕ) :
    ch (nd V m k) i = nd (cell V (HL (nd V m k)) i) ((HL (nd V m k)).label i / heightGap) k := by
  exact congrArg (fun F => (⟨cell V (HL (nd V m k)) i, (HL (nd V m k)).label i / heightGap, F, true, true⟩ : HalfNode))
    (Lib.N21_2.restrictField_trans (P202.cell_le' V (HL (nd V m k)) i) hV k)

theorem mnode_nd {Ω : Type} [MeasurableSpace Ω] {D : Window} {h : Ω → Fld D} {V : Ω → Window} {m : Ω → ℝ}
    (hV : Measurable V) (hm : Measurable m) (hle : ∀ ω, V ω ≤ D) :
    P212.MNode h fun ω => nd (V ω) (m ω) (h ω) :=
  ⟨hV, hm, measurable_const, measurable_const, hle, fun _ => rfl⟩

variable {D U : Window} {q : ℂ} {f g : ℂ → ℂ}

/-- A fixed pair of windows which correspond under the chart. -/
structure Pr (D U : Window) (q : ℂ) (g : ℂ → ℂ) (V W : Window) : Prop where
  hV : V ≤ D
  hW : W ≤ U
  dV : IsDirichletDomain V
  dW : IsDirichletDomain W
  qV : q ∉ frontier (points V)
  iff : ∀ w ∈ points U, w ∈ points W ↔ g w ∈ points V

theorem layer_map {V : Window} (hV : IsDirichletDomain V) (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 2 * heightGap ≤ a + b) : TwoValuedMap V c a b (twoValued V c a b) :=
  P201.U6_1a_new.1.1 V hV c a b ha hb hab

section
variable (hcov : SubwindowCovariance) (P : P201.Punct D U q f g) {V W : Window} (H : Pr D U q g V W)
  (μ : Measure (Fld D)) {c : ℝ} (hμ : μ.map (restrictField V) = gffLaw V fun _ => c)
include hcov P H hμ

/-- The field of the other window. -/
theorem law_right : μ.map (fun k => restrictField W (P201.rf P k)) = gffLaw W fun _ => c := by
  have hg := heightGap_pos
  obtain ⟨T, hT, hTl, hTr, -⟩ := hcov D U q f g P V W H.hV H.hW H.dV H.dW H.qV H.iff c heightGap heightGap
    hg hg (by linarith)
  simp only [hTr]
  rw [← hTl, ← hμ, Measure.map_map hT (Lib.N2_3R.measurable_restrictField H.hV)]
  rfl

/-- One pair of layers. -/
theorem layers_ae {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ k ∂μ, (LayerMatch U g (twoValued V c a b (restrictField V k))
        (twoValued W c a b (restrictField W (P201.rf P k))) ∧
      ∀ w ∈ points W, layerMean W (twoValued W c a b (restrictField W (P201.rf P k))) w =
        layerMean V (twoValued V c a b (restrictField V k)) (g w)) ∧
      P221.TraceBounds W (twoValued W c a b (restrictField W (P201.rf P k))) := by
  obtain ⟨T, hT, hTl, hTr, h⟩ := hcov D U q f g P V W H.hV H.hW H.dV H.dW H.qV H.iff c a b ha hb hab
  rw [← hμ] at h
  have h1 := P221.traceBounds_ae (layer_map H.dW c ha hb hab)
  rw [← law_right hcov P H μ hμ] at h1
  have hm : Measurable fun k => restrictField W (P201.rf P k) :=
    (Lib.N2_3R.measurable_restrictField H.hW).comp (P201.meas_rf P)
  filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField H.hV).aemeasurable h,
    ae_of_ae_map hm.aemeasurable h1] with k h2 h3
  refine ⟨?_, h3⟩
  rw [hTr]
  exact h2
end

section
variable (hcov : SubwindowCovariance) (P : P201.Punct D U q f g) {V W : Window} (H : Pr D U q g V W)
  (μ : Measure (Fld D)) {m : ℝ} (hμ : μ.map (restrictField V) = gffLaw V fun _ => m * heightGap)
include P H hμ

include hcov in
theorem node_ae : ∀ᵐ k ∂μ, NodeMatch U g (nd V m k) (nd W m (P201.rf P k)) := by
  have hg := heightGap_pos
  have has : ∀ b : Bool, _ := fun b => layers_ae hcov P H μ hμ
    (a := (2 - sg b) * heightGap) (b := (2 + sg b) * heightGap)
    (by rcases sg_cases b with he | he <;> rw [he] <;> nlinarith)
    (by rcases sg_cases b with he | he <;> rw [he] <;> nlinarith) (by nlinarith)
  filter_upwards [layers_ae hcov P H μ hμ hg hg (by linarith),
    layers_ae hcov P H μ hμ (a := 2 * heightGap) (b := 2 * heightGap) (by linarith) (by linarith) (by linarith),
    ae_all_iff.2 has] with k h1 h2 h3
  exact ⟨rfl, H.hW, h1.2, h2.2, fun b => (h3 b).2, h1.1.1, h2.1.1, fun b => (h3 b).1.1⟩

/-- The point is not on the frontier of a cell. -/
theorem miss_ae : ∀ᵐ k ∂μ, ∀ i, q ∉ frontier (points (cell V (HL (nd V m k)) i)) := by
  have hg := heightGap_pos
  have hF := layer_map H.dV (m * heightGap) hg hg (by linarith)
  have h1 := P221.traceBounds_ae hF
  have h2 : ∀ᵐ k ∂gffLaw V (fun _ => m * heightGap), q ∈ points V →
      q ∉ (twoValued V (m * heightGap) heightGap heightGap k).trace := by
    by_cases hq : q ∈ points V
    · have hb : P25.BoundedDisk V := P201.bounded_disk H.dV (P.bD.subset H.hV)
      exact (P201.graph_pair hF (p := fun _ A => q ∉ A.trace)
        (P201.point_null hb hg hg hF.2 hq)).mono fun k hk _ => hk
    · exact ae_of_all _ fun k h => absurd h hq
  rw [← hμ] at h1 h2
  have hr := (Lib.N2_3R.measurable_restrictField H.hV).aemeasurable (μ := μ)
  filter_upwards [ae_of_ae_map hr h1, ae_of_ae_map hr h2] with k k1 k2 i hq
  have hqV : q ∈ points V := by
    by_contra h
    refine H.qV ⟨closure_mono (P202.cell_le' _ _ i) (frontier_subset_closure hq), fun h' => h (interior_subset h')⟩
  exact k2 hqV (frontier_cell (A := HL (nd V m k)) k1.frontier i hq)

end

/-- **Trees of every finite depth match**, for every law under which the window reads a free field. -/
theorem tree_ae (hcov : SubwindowCovariance) (P : P201.Punct D U q f g) (n : ℕ) :
    ∀ {V W : Window}, Pr D U q g V W → ∀ (m : ℝ) (μ : Measure (Fld D)) [IsProbabilityMeasure μ],
      μ.map (restrictField V) = gffLaw V (fun _ => m * heightGap) →
      ∀ᵐ k ∂μ, TreeMatch U g n (nd V m k) (nd W m (P201.rf P k)) := by
  induction n with
  | zero => exact fun H m μ _ hμ => node_ae hcov P H μ hμ
  | succ n ih =>
    intro V W H m μ _ hμ
    have hg := heightGap_pos
    have hs := P201.U6_1a_new.1
    have hrV : Measurable (restrictField (U := D) V) := Lib.N2_3R.measurable_restrictField H.hV
    have hrW : Measurable fun k => restrictField W (P201.rf P k) :=
      (Lib.N2_3R.measurable_restrictField H.hW).comp (P201.meas_rf P)
    have hG := layer_map H.dV (m * heightGap) hg hg (by linarith)
    have hG' := layer_map H.dW (m * heightGap) hg hg (by linarith)
    set G : Fld V → Layer := twoValued V (m * heightGap) heightGap heightGap
    have hF : Measurable fun k : Fld D => G (restrictField V k) := hG.1.comp hrV
    have pV : IsProbabilityMeasure (gffLaw V fun _ => m * heightGap) :=
      P202.isProbability_gff (P202.admissible_of_dirichlet H.dV) _
    have pW : IsProbabilityMeasure (gffLaw W fun _ => m * heightGap) :=
      P202.isProbability_gff (P202.admissible_of_dirichlet H.dW) _
    -- the cells on both sides
    have cV := P212.ae_cells H.dV hG
    have cW := P212.ae_cells H.dW hG'
    have cV' := pull hrV hμ cV
    have cW' := pull hrW (law_right hcov P H μ hμ) cW
    have hn := node_ae hcov P H μ hμ
    -- the children, for a frozen layer
    set Q : Layer → Fld D → Prop := fun S k => ∀ i j, CellIndex V S i → CellIndex W (tl P S) j →
      g (rationalPoint j) ∈ points (cell V S i) →
      TreeMatch U g n (nd (cell V S i) (S.label i / heightGap) k)
        (nd (cell W (tl P S) j) (S.label i / heightGap) (P201.rf P k)) with hQ
    have hQm : MeasurableSet {x : Layer × Fld D | Q x.1 x.2} := by
      have ht : Measurable (tl P) := P201.meas_tr P.toU
      have hc : ∀ (O : Window) (i : ℕ), Measurable fun S : Layer => cell O S i := fun O i =>
        (P201.meas_cell i).comp (measurable_const.prodMk measurable_id)
      have hi : ∀ (O : Window) (i : ℕ), MeasurableSet {S : Layer | CellIndex O S i} := fun O i =>
        (P202.measurableSet_cellIndex i).preimage (measurable_const.prodMk measurable_id)
      refine all_m fun i => all_m fun j => P212.meas_imp ((hi V i).preimage measurable_fst)
        (P212.meas_imp ((hi W j).preimage (ht.comp measurable_fst))
          (P212.meas_imp ((P201.meas_mem _).preimage ((hc V i).comp measurable_fst)) ?_))
      have hl : Measurable fun x : Layer × Fld D => x.1.label i / heightGap :=
        ((P201.meas_lab i).comp measurable_fst).div_const _
      exact meas_tree hs measurable_snd ((P201.meas_rf P).comp measurable_snd) P n
        (mnode_nd ((hc V i).comp measurable_fst) hl fun x => (P202.cell_le' _ _ _).trans H.hV)
        (mnode_nd ((hc W j).comp (ht.comp measurable_fst)) hl fun x => (P202.cell_le' _ _ _).trans H.hW)
    have hup : ∀ᵐ k ∂μ, Q (G (restrictField V k)) k := by
      refine P212.up μ hF hQm ?_
      filter_upwards [hn, miss_ae P H μ hμ, cV',
        cW', fib_restrict H.hV μ _ hμ hG.1 hF] with k k1 k2 k3 k4 k5
      set S := G (restrictField V k)
      have ho := off_eq H.hW k1.half (match_tl P S)
      simp only [hQ, ae_all_iff]
      intro i j hi hj hij
      obtain ⟨d1, -, d3⟩ := k3 i hi
      have d2 := (k4 j ((index_eq ho j).2 hj)).1
      rw [show cell W (twoValued W (m * heightGap) heightGap heightGap (restrictField W (P201.rf P k))) j =
        cell W (tl P S) j from cells_eq ho j] at d2
      refine ih ⟨(P202.cell_le' _ _ _).trans H.hV, (P202.cell_le' _ _ _).trans H.hW, d1, d2, k2 i,
        cell_iff P H.hW H.iff (match_tl P S) H.hV (cell_nonempty hj) hij⟩ _ _ ?_
      rw [div_mul_cancel₀ _ hg.ne', ← d3, ← k5, Measure.map_map
        (Lib.N2_3R.measurable_restrictField (P202.cell_le' _ _ _)) hrV]
      refine congrArg (fun r => Measure.map r _) (funext fun l => ?_)
      exact (Lib.N21_2.restrictField_trans (P202.cell_le' _ _ _) H.hV l).symm
    filter_upwards [hn, hup, layers_ae hcov P H μ hμ hg hg (by linarith)] with k k1 k2 k3
    have ho := off_eq H.hW k1.half (match_tl P (G (restrictField V k)))
    -- one pair of corresponding cells
    have key : ∀ i j, CellIndex V (HL (nd V m k)) i → CellIndex W (HL (nd W m (P201.rf P k))) j →
        g (rationalPoint j) ∈ points (cell V (HL (nd V m k)) i) →
        TreeMatch U g n (ch (nd V m k) i) (ch (nd W m (P201.rf P k)) j) := by
      intro i j hi hj hij
      have h1 := k2 i j hi ((index_eq ho j).1 hj) hij
      have h2 : (HL (nd W m (P201.rf P k))).label j = (HL (nd V m k)).label i := by
        rw [← P202.layerMean_of_mem (cell_nonempty hj), ← P202.layerMean_of_mem hij]
        exact k3.1.2 _ (P202.cell_le' _ _ _ (cell_nonempty hj))
      rw [ch_nd H.hV, ch_nd H.hW, h2, show cell W (HL (nd W m (P201.rf P k))) j = _ from cells_eq ho j]
      exact h1
    refine ⟨k1, fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨j, hj, hij⟩ := exists_right P H.hW H.iff k1.half H.hV hi
      exact ⟨j, hj, key i j hi hj hij⟩
    · obtain ⟨i, hi, hij⟩ := exists_left H.hW H.iff k1.half hj
      exact ⟨i, hi, key i j hi hj hij⟩

/-- **P736.Gap2.** -/
theorem Gap2_of : CriticalFK.P736.Gap2 := by
  intro hcov D U q f g P hU m E hE hEk
  have hD : IsDirichletDomain D := Or.inl P.dir
  have : IsProbabilityMeasure (gffLaw D fun _ => m * heightGap) :=
    P202.isProbability_gff (P202.admissible_of_dirichlet hD) _
  have H : Pr D U q g D U := ⟨le_rfl, le_rfl, hD, hU, P201.not_front P.qD,
    fun w hw => ⟨fun _ => (P.hg.2.mapsTo hw).1, fun _ => hw⟩⟩
  have hid : restrictField (U := D) D = id := funext fun k => P212.restrictField_id D k
  have h := tree_ae hcov P 2 H m (gffLaw D fun _ => m * heightGap) (by rw [hid, Measure.map_id])
  obtain ⟨h1, -⟩ := P201.inv_ae P hU hE hEk
  filter_upwards [P201.pull_ae P hU hE hEk h, h1] with l hl he
  rw [he] at hl
  simpa only [nd, P212.restrictField_id] using hl

end CriticalFK.P1555
