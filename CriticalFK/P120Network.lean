import CriticalFK.P120Geometry
import CriticalFK.S06StatementsAuxiliary

/-! P120: the deterministic Whitney network, by induction on the level.
The bound holds with the majorant itself (the factor 10 of the statement is not needed),
and only the pseudo-distance clauses on the box are used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P120
open CriticalFK.S06

/-- One-sided form of the join: a coarse circuit `c`, already reached, a connector from the
finer place to the coarser one, and the finer circuit `c'`. -/
theorem circuits_hit {D : ℂ → ℂ → ℝ≥0∞} {U : Set ℂ} (hD : SemiMetric U D)
    {z z' : ℂ} {r r' : ℝ} (hz' : ann z' r' ⊆ U)
    (c : InteriorPath (ann z r)) (hc : Separates c.1 z (3 * r))
    (c' : InteriorPath (ann z' r')) (hc' : Separates c'.1 z' (3 * r'))
    (k : InteriorPath U) (h0' : dist (k.1 0) z' ≤ r') (h1' : 2 * r' ≤ dist (k.1 1) z')
    (h0 : 2 * r ≤ dist (k.1 0) z) (h1 : dist (k.1 1) z ≤ r) :
    ∃ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Conn D U (c.1 a) (c'.1 s) (length D k.1 0 1 + length D c'.1 0 1) := by
  obtain ⟨t', ht', a', ha', hta'⟩ := forced_crossing c' hc' k.1 h0' h1'
  obtain ⟨t, ht, a, ha, hta⟩ := forced_crossing c hc
    ⟨fun u => k.1 (1 - u), by fun_prop⟩ (by simpa using h1) (by simpa using h0)
  have ht'' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨a, ha, fun s hs => ?_⟩
  have e2 := conn_sub hD k ht'' ht'
  have e3 := conn_sub hD ⟨c'.1, fun u hu => hz' (c'.2 u hu)⟩ ha' hs
  simp only at e3
  rw [hta'] at e3
  rw [hta]
  exact e2.trans hD e3

theorem node_split (D : ℂ → ℂ → ℝ≥0∞) (n : ℕ) (x : ℝ) :
    windingCost D (boxCenter (n + 1) (mesh (n + 1) x)) (scale (n + 1)) +
      setCost D (connectorBox (n + 1) (mesh (n + 1) x)) (terminal (n + 1) (mesh (n + 1) x))
        (terminal n (mesh n x)) ≤ nodeCost D (n + 1) (mesh (n + 1) x) := by
  unfold nodeCost
  refine add_le_add le_rfl ?_
  have key : ∀ j : Fin 3, mesh n x = mesh n (mesh (n + 1) x + ((j : ℕ) - 1 : ℝ) * scale (n + 1)) →
      setCost D (connectorBox (n + 1) (mesh (n + 1) x)) (terminal (n + 1) (mesh (n + 1) x))
        (terminal n (mesh n x)) ≤ ∑ j : Fin 3,
      (let y := mesh (n + 1 - 1) (mesh (n + 1) x + ((j : ℕ) - 1 : ℝ) * scale (n + 1))
       windingCost D (boxCenter (n + 1 - 1) y) (scale (n + 1 - 1)) +
        setCost D (connectorBox (n + 1) (mesh (n + 1) x)) (terminal (n + 1) (mesh (n + 1) x))
          (terminal (n + 1 - 1) y)) := by
    intro j hj
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    simp only [Nat.add_sub_cancel]
    rw [← hj]
    exact le_add_self
  rcases mesh_parent n x with h | h
  · exact key 1 (by rw [h]; simp)
  · have e : (((2 : Fin 3) : ℕ) - 1 : ℝ) = 1 := by norm_num
    exact key 2 (by rw [e, one_mul]; exact h)

theorem coarse_split (D : ℂ → ℂ → ℝ≥0∞) {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    windingCost D (hub 0) (1 / 4) + (windingCost D (boxCenter 0 (mesh 0 x)) (scale 0) +
      setCost D coarseBox (terminal 0 (mesh 0 x)) (hubTerminal 0)) ≤ coarseCost D := by
  have e : mesh 0 x = ((⌊x / scale 0⌋ : ℤ) : ℝ) * scale 0 := by unfold mesh; ring
  unfold coarseCost
  refine add_le_add ((le_self_add).trans le_self_add) ?_
  rw [e]
  exact Finset.single_le_sum (f := fun j : ℤ =>
    windingCost D (boxCenter 0 ((j : ℝ) * scale 0)) (scale 0) +
      setCost D coarseBox (terminal 0 ((j : ℝ) * scale 0)) (hubTerminal 0))
    (fun _ _ => zero_le) (coarse_index hx)

/-- The constant of one chain down to level `N`: hub connection, then the nodes. -/
def chainCost (D : ℂ → ℂ → ℝ≥0∞) (x : ℝ) (N : ℕ) : ℝ≥0∞ :=
  windingCost D (boxCenter 0 (mesh 0 x)) (scale 0) +
    setCost D coarseBox (terminal 0 (mesh 0 x)) (hubTerminal 0) +
    ∑ k ∈ Finset.range N, nodeCost D (k + 1) (mesh (k + 1) x)

/-- Induction on the level: every point of a circuit at level `N` is reached from a given
point of a given hub circuit. -/
theorem chain {D : ℂ → ℂ → ℝ≥0∞} (hD : SemiMetric coarseBox D)
    (h : InteriorPath (ann (hub 0) (1 / 4))) (hh : Separates h.1 (hub 0) (3 * (1 / 4)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (N : ℕ)
    (hfin : chainCost D x N ≠ ⊤) : ∀ δ : ℝ≥0∞, δ ≠ 0 →
    ∃ c : InteriorPath (ann (boxCenter N (mesh N x)) (scale N)),
      Separates c.1 (boxCenter N (mesh N x)) (3 * scale N) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        Conn D coarseBox (h.1 s₀) (c.1 s) (length D h.1 0 1 + chainCost D x N + δ) := by
  induction N with
  | zero =>
    intro δ hδ
    have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
    simp only [chainCost, Finset.range_zero, Finset.sum_empty, add_zero] at hfin ⊢
    obtain ⟨hW, hS⟩ := ENNReal.add_ne_top.mp hfin
    obtain ⟨c, -, hc, hcl⟩ := exists_circuit (ENNReal.lt_add_right hW hδ2)
    obtain ⟨k, k0, k1, hkl⟩ := exists_connector (ENNReal.lt_add_right hS hδ2)
    obtain ⟨a, ha, H⟩ := circuits_hit hD (ann_box_subset 0 (mesh_range 0 hx)) h hh c hc k
      (terminal_near 0 k0) (hubTerminal_far k1) (terminal_far_hub k0) (hubTerminal_near k1)
    refine ⟨c, hc, fun s hs => ?_⟩
    have e1 := conn_sub hD ⟨h.1, fun u hu => ann_hub_subset (by simp) (h.2 u hu)⟩ hs₀ ha
    refine (e1.trans hD (H s hs)).mono ?_
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add hkl.le hcl.le).trans (le_of_eq ?_))
    rw [add_add_add_comm, ENNReal.add_halves, add_comm (setCost _ _ _ _)]
  | succ N ih =>
    intro δ hδ
    have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
    have hδ4 : δ / 2 / 2 ≠ 0 := (ENNReal.half_pos hδ2).ne'
    have hsucc : chainCost D x (N + 1) =
        chainCost D x N + nodeCost D (N + 1) (mesh (N + 1) x) := by
      simp only [chainCost, Finset.sum_range_succ, add_assoc]
    rw [hsucc] at hfin ⊢
    obtain ⟨hf1, hf2⟩ := ENNReal.add_ne_top.mp hfin
    obtain ⟨c, hc, hreach⟩ := ih hf1 (δ / 2) hδ2
    have hsplit := node_split D N x
    obtain ⟨hW, hS⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hf2 hsplit)
    obtain ⟨c', -, hc', hcl⟩ := exists_circuit (ENNReal.lt_add_right hW hδ4)
    obtain ⟨k, k0, k1, hkl⟩ := exists_connector (ENNReal.lt_add_right hS hδ4)
    have hX := mesh_range (N + 1) hx
    obtain ⟨a, ha, H⟩ := circuits_hit hD (ann_box_subset (N + 1) hX) c hc c' hc'
      ⟨k.1, fun u hu => connectorBox_subset N hX (k.2 u hu)⟩
      (terminal_near (N + 1) k0) (terminal_far_fine N k1) (terminal_far_coarse N k0)
      (terminal_near N k1)
    refine ⟨c', hc', fun s hs => ((hreach a ha).trans hD (H s hs)).mono ?_⟩
    have e : length D k.1 0 1 + length D c'.1 0 1 ≤
        nodeCost D (N + 1) (mesh (N + 1) x) + δ / 2 := by
      refine (add_le_add hkl.le hcl.le).trans ?_
      rw [add_add_add_comm, ENNReal.add_halves, add_comm (setCost _ _ _ _)]
      exact add_le_add hsplit le_rfl
    refine (add_le_add le_rfl e).trans (le_of_eq ?_)
    rw [add_add_add_comm, ENNReal.add_halves, add_assoc (length D h.1 0 1)]

/-- A rational point to the right with the same mesh values at the first `N` levels. -/
theorem rational_label {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (N : ℕ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
      ∀ k < N, mesh (k + 1) (q : ℝ) = mesh (k + 1) x := by
  rcases hx.2.eq_or_lt with h | h
  · exact ⟨1 / 2, by push_cast; constructor <;> norm_num, fun k _ => by rw [h]; push_cast; rfl⟩
  · have h1 : ∀ᶠ y in 𝓝[>] x, ∀ k ∈ Finset.range N,
        y < mesh (k + 1) x + scale (k + 1) := by
      rw [Filter.eventually_all_finset]
      exact fun k _ => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_mesh_add (k + 1) x))
    have h2 : ∀ᶠ y in 𝓝[>] x, y < 1 / 2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.and h2)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < u from hu)
    have hq := hsub ⟨hq1, hq2⟩
    exact ⟨q, ⟨hx.1.trans hq1.le, hq.2.le⟩, fun k hk =>
      mesh_eq_of_near (k + 1) hq1.le (hq.1 k (Finset.mem_range.mpr hk))⟩

/-- The mass comparison: all charged intervals lie to the right of `x`. -/
theorem cost_le_majorant {γ θ : ℝ} (hα : 0 ≤ alpha γ θ) (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ)
    (hm : m (Ioo (-1) 3) < ⊤)
    (hpos : ∀ a b : ℝ, -2 < a → a < b → b < 3 → 0 < m (Ioo a b))
    {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (N : ℕ) :
    coarseCost D + ∑ k ∈ Finset.range N, nodeCost D (k + 1) (mesh (k + 1) x) ≤
      slabMajorant γ θ D m * m (Ioo x 3) ^ alpha γ θ := by
  have hM : m (Ioo x 3) < ⊤ :=
    (measure_mono (Ioo_subset_Ioo_left (by linarith [hx.1]))).trans_lt hm
  have key : ∀ (C : ℝ≥0∞) (a b : ℝ), x ≤ a → a < b → b < 3 →
      C ≤ C / m (Ioo a b) ^ alpha γ θ * m (Ioo x 3) ^ alpha γ θ := by
    intro C a b h1 h2 h3
    have hle : m (Ioo a b) ≤ m (Ioo x 3) := measure_mono (Ioo_subset_Ioo h1 h3.le)
    have h0 : m (Ioo a b) ≠ 0 := (hpos a b (by linarith [hx.1]) h2 h3).ne'
    have ht : m (Ioo a b) ≠ ⊤ := (hle.trans_lt hM).ne
    calc C = C / m (Ioo a b) ^ alpha γ θ * m (Ioo a b) ^ alpha γ θ :=
          (ENNReal.div_mul_cancel (ENNReal.rpow_pos
            (pos_iff_ne_zero.mpr h0) ht).ne' (ENNReal.rpow_ne_top_of_nonneg hα ht)).symm
      _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hle hα) _
  obtain ⟨q, hq, hqm⟩ := rational_label hx N
  have hsum : ∑ k ∈ Finset.range N, nodeRatio γ θ D m (k + 1) (mesh (k + 1) x) ≤
      ⨆ (x : ℚ) (_ : (x : ℝ) ∈ Icc (-1/2 : ℝ) (1/2)) (N : ℕ),
        ∑ n ∈ Finset.range N, nodeRatio γ θ D m (n + 1) (mesh (n + 1) x) := by
    refine le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le N (le_of_eq ?_)))
    exact Finset.sum_congr rfl fun k hk => by rw [hqm k (Finset.mem_range.mp hk)]
  unfold slabMajorant
  rw [add_mul]
  refine add_le_add (key _ 1 2 (by linarith [hx.2]) (by norm_num) (by norm_num)) ?_
  refine le_trans ?_ (mul_le_mul_left hsum _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := lt_mesh_add (k + 1) x
  have h2 := mesh_le (k + 1) x
  have h3 := scale_pos (k + 1)
  have h4 := scale_small k
  exact key _ _ _ (by linarith) (by linarith) (by linarith [hx.2])

/-- Everything is reached from ONE prescribed point of ONE prescribed hub circuit. This is the
form for joining neighbouring slabs. -/
theorem network_from_loop {γ θ : ℝ} (hα : 0 ≤ alpha γ θ) {D : ℂ → ℂ → ℝ≥0∞} {m : Measure ℝ}
    (hD : SemiMetric coarseBox D) (hm : m (Ioo (-1) 3) < ⊤)
    (hpos : ∀ a b : ℝ, -2 < a → a < b → b < 3 → 0 < m (Ioo a b))
    (hA : slabMajorant γ θ D m < ⊤)
    (h : InteriorPath (ann (hub 0) (1 / 4))) (hh : Separates h.1 (hub 0) (3 * (1 / 4)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : InteriorPath coarseBox, p.1 0 = h.1 s₀ ∧ dist (p.1 1) (x : ℂ) < ε ∧
      windingCost D (hub 0) (1 / 4) + length D p.1 0 1 ≤ length D h.1 0 1 +
        slabMajorant γ θ D m * m (Ioo x 3) ^ alpha γ θ + ENNReal.ofReal ε := by
  obtain ⟨N, hN⟩ := (scale_tendsto.eventually (gt_mem_nhds
    (show (0 : ℝ) < ε / 7 by positivity))).exists
  have hbound : windingCost D (hub 0) (1 / 4) + chainCost D x N ≤
      slabMajorant γ θ D m * m (Ioo x 3) ^ alpha γ θ := by
    refine le_trans ?_ (cost_le_majorant hα D m hm hpos hx N)
    unfold chainCost
    rw [← add_assoc]
    exact add_le_add (coarse_split D hx) le_rfl
  have hM : m (Ioo x 3) < ⊤ :=
    (measure_mono (Ioo_subset_Ioo_left (by linarith [hx.1]))).trans_lt hm
  have hfin : chainCost D x N ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hA.ne (ENNReal.rpow_ne_top_of_nonneg hα hM.ne))
    ((le_add_self).trans hbound)
  obtain ⟨c, -, H⟩ := chain hD h hh hs₀ hx N hfin (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨p, p0, p1, hp⟩ := H 0 (by simp)
  refine ⟨p, p0, ?_, ?_⟩
  · rw [p1]
    have h1 := (c.2 0 (by simp)).2
    have h2 : dist (boxCenter N (mesh N x)) (x : ℂ) ≤ 5 * scale N := by
      have e : boxCenter N (mesh N x) - (x : ℂ) =
          ((mesh N x - x : ℝ) : ℂ) + ((4 * scale N : ℝ) : ℂ) * Complex.I := by
        simp only [boxCenter]; push_cast; ring
      rw [dist_eq_norm, e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith [mesh_le N x]),
        abs_of_nonneg (by linarith [scale_pos N])]
      linarith [lt_mesh_add N x]
    have := dist_triangle (c.1 0) (boxCenter N (mesh N x)) (x : ℂ)
    linarith
  · refine (add_le_add le_rfl hp).trans ?_
    calc windingCost D (hub 0) (1 / 4) +
          (length D h.1 0 1 + chainCost D x N + ENNReal.ofReal ε)
        = length D h.1 0 1 + (windingCost D (hub 0) (1 / 4) + chainCost D x N) +
          ENNReal.ofReal ε := by ring
      _ ≤ _ := add_le_add (add_le_add le_rfl hbound) le_rfl

/-- Repaired statement of `S06.U4_10_network`: only a pseudo-distance on the box, so that it
applies to distances which are intrinsic in the half plane or in the strip. -/
def U4_10_network_local : Prop :=
  ∀ γ θ : ℝ, 0 ≤ alpha γ θ → ∀ (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ), SemiMetric coarseBox D →
    m (Ioo (-1 : ℝ) 3) < ⊤ → (∀ a b : ℝ, -2 < a → a < b → b < 3 → 0 < m (Ioo a b)) →
    slabMajorant γ θ D m < ⊤ → SlabAccess γ θ D m (slabMajorant γ θ D m)

theorem network_local : U4_10_network_local := by
  intro γ θ hα D m hD hm hpos hA n x hx ε hε
  have hne : (ENNReal.ofReal (ε / 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hW : windingCost D (hub 0) (1 / 4) ≠ ⊤ := by
    have h0 : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
    have hM : m (Ioo 0 3) < ⊤ :=
      (measure_mono (Ioo_subset_Ioo_left (by norm_num))).trans_lt hm
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hA.ne
      (ENNReal.rpow_ne_top_of_nonneg hα hM.ne)) (le_trans ?_ (cost_le_majorant hα D m hm hpos h0 0))
    exact (le_self_add).trans ((coarse_split D h0).trans le_self_add)
  obtain ⟨h, -, hh, hl⟩ := exists_circuit (ENNReal.lt_add_right hW hne)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  choose p p0 p1 hp using fun i =>
    network_from_loop hα hD hm hpos hA h hh hz (hx i) (half_pos hε)
  refine ⟨h.1 0, ⟨(h.2 0 hz).1.le, ?_⟩, p, fun i => ⟨p0 i, (p1 i).trans (by linarith), ?_⟩⟩
  · have := (h.2 0 hz).2
    linarith
  · have h1 := (hp i).trans (add_le_add (add_le_add hl.le le_rfl) le_rfl)
    have h2 : windingCost D (hub 0) (1 / 4) + length D (p i).1 0 1 ≤
        windingCost D (hub 0) (1 / 4) + (slabMajorant γ θ D m * m (Ioo (x i) 3) ^ alpha γ θ +
          ENNReal.ofReal ε) := by
      refine h1.trans (le_of_eq ?_)
      rw [← add_halves ε, ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves ε]
      ring
    refine ((ENNReal.add_le_add_iff_left hW).mp h2).trans ?_
    exact add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow
      (measure_mono fun y hy => hy.1.le) hα) _) le_rfl

theorem slabAccess_mono {γ θ : ℝ} {D : ℂ → ℂ → ℝ≥0∞} {m : Measure ℝ} {A B : ℝ≥0∞}
    (hAB : A ≤ B) (h : SlabAccess γ θ D m A) : SlabAccess γ θ D m B := by
  intro n x hx ε hε
  obtain ⟨v, hv, p, hp⟩ := h n x hx ε hε
  exact ⟨v, hv, p, fun i => ⟨(hp i).1, (hp i).2.1,
    (hp i).2.2.trans (add_le_add (mul_le_mul_left hAB _) le_rfl)⟩⟩

/-- The form with the factor 10, as used in `U4_10_slab`. -/
theorem network_local_ten {γ θ : ℝ} (hα : 0 ≤ alpha γ θ) {D : ℂ → ℂ → ℝ≥0∞} {m : Measure ℝ}
    (hD : SemiMetric coarseBox D) (hm : m (Ioo (-1) 3) < ⊤)
    (hpos : ∀ a b : ℝ, -2 < a → a < b → b < 3 → 0 < m (Ioo a b))
    (hA : slabMajorant γ θ D m < ⊤) : SlabAccess γ θ D m (10 * slabMajorant γ θ D m) :=
  slabAccess_mono (le_mul_of_one_le_left zero_le (by norm_num))
    (network_local γ θ hα D m hD hm hpos hA)

theorem U4_10_network_of : CriticalFK.S06.U4_10_network := by
  intro γ hγ θ hθ D m hD hm hpos hA
  have hγ0 : 0 < γ := gamma0_spec.1.trans hγ.1
  have hα : 0 ≤ alpha γ θ := by
    have h1 := hθ.1.le
    have h2 := gamma0_spec.2.2.1.le
    unfold alpha beta
    positivity
  exact network_local γ θ hα D m hD hm hpos hA

/-- Neighbouring hubs of one slab: any point of any circuit about `hub 0` is joined to any
point of any circuit about `hub 1`. -/
theorem hub_step {D : ℂ → ℂ → ℝ≥0∞} (hD : SemiMetric coarseBox D)
    (h : InteriorPath (ann (hub 0) (1 / 4))) (hh : Separates h.1 (hub 0) (3 * (1 / 4)))
    (h' : InteriorPath (ann (hub 1) (1 / 4))) (hh' : Separates h'.1 (hub 1) (3 * (1 / 4)))
    (hS : setCost D coarseBox (hubTerminal 0) (hubTerminal 1) ≠ ⊤)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    Conn D coarseBox (h.1 s) (h'.1 s') (length D h.1 0 1 +
      (setCost D coarseBox (hubTerminal 0) (hubTerminal 1) + δ) + length D h'.1 0 1) := by
  obtain ⟨k, k0, k1, hk⟩ := exists_connector (ENNReal.lt_add_right hS hδ)
  have far : ∀ (x y : ℝ) (w : ℂ), |x - y| = 1 → w ∈ hubTerminal x →
      2 * (1 / 4 : ℝ) ≤ dist w (hub y) := by
    intro x y w hxy hw
    have h1 := abs_le.mp ((re_close w (hub x)).trans (Metric.mem_closedBall.mp hw))
    have h2 := abs_le.mp (re_close w (hub y))
    rw [hub_re] at h1 h2
    rcases abs_eq (zero_le_one' ℝ) |>.mp hxy with h | h <;>
      linarith [h1.1, h1.2, h2.1, h2.2]
  exact (circuits_join hD (ann_hub_subset (by simp)) (ann_hub_subset (by simp)) h hh h' hh' k
    (hubTerminal_near k0) (far 1 0 _ (by norm_num) k1) (far 0 1 _ (by norm_num) k0)
    (hubTerminal_near k1) hs hs').mono (add_le_add (add_le_add le_rfl hk.le) le_rfl)

end CriticalFK.P120
