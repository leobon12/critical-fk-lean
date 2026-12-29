import CriticalFK.P1295Window
import CriticalFK.P1295Limit

/-! P1295: four facts about one block of one extraction (two exact finite ones and two uniform
estimates) give the matching of every limiting node of an inherited continuation with a node
of a query tree of the payload, with the same perimeter and the same area. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1295
open I01 P559

section Facts
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
  (c : FiniteChartCode) (b : Fin c.blocks) (bound : ℕ)

/-- Area and perimeter of a query node of the payload are those of the same query run in the
original map, inside the disk of the entry. -/
def Covariant : Prop :=
  ∀ j, ∀ᵐ z ∂finiteChartMeasure p c bound j, ∀ i d, finiteEntry p c b j i z = some d →
    d.fresh = false → ∀ (q : ℕ) (a : S12.Address), a ≠ [] →
      let T := payloadTree (finitePayload p F c b j z) i (q+1) a
      let T' := callerTree (p.finite j z.1).2.1
        (mapQuery (p.finite j z.1).2.1 d.disk (diskEntryQuery q)) (p.scale j)
        (pairAreaUnit (p.scale j)) a
      nodeArea T = nodeArea T' ∧ nodePerim T = nodePerim T'

/-- Target invariance: a query of source zero whose target stays on the survivor of e and is not
its active slot (at that slot the route of the query has already stopped), and whose window does not meet the child of e, detaches the same child, and explores it alike. -/
def Invariant : Prop :=
  ∀ j, ∀ᵐ z ∂finiteChartMeasure p c bound j, ∀ i d, finiteEntry p c b j i z = some d →
    d.fresh = false →
    let x := (p.finite j z.1).2.1
    let tree := fun f => callerTree x f (p.scale j) (pairAreaUnit (p.scale j))
    ∀ (b' : S12.Address) (k : ℕ) (r : S12.Address) c' e, descendCaller x d b' = some c' →
      c'.fresh = false → e ∈ callerTrace x c' →
      (callerChildren x c')[k]? = some (detachedCaller x c' e) →
      (r ≠ [] → (detachedCaller x c' e).fresh = true) → 0 < e.child.filling.1 →
      ∀ (q : DiskEntry) (g : ℕ), q.1 = 0 → (mapQuery x d.disk q).target x = some g →
        g ∈ e.after.disk.boundary → g ≠ e.after.frame.active → (∀ h ∈ (mapQuery x d.disk q).eligible, h ∉ e.child.boundary) →
        ∃ k' : ℕ, ∀ r' : S12.Address, r' = [] ∨ r' = r →
          nodeArea (tree (mapQuery x d.disk q) (k' :: r')) = nodeArea (tree d (b' ++ k :: r')) ∧
          |nodePerim (tree (mapQuery x d.disk q) (k' :: r')) -
            nodePerim (tree d (b' ++ k :: r'))| ≤ 2 / p.scale j

/-- With high probability, uniformly in the size, a window of positive size around the target
survives the birth of the ancestor child of a fixed macroscopic node. -/
def ArcTight : Prop :=
  ∀ (i : ℕ) (a : S12.Address), a ≠ [] → ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, finiteChartMeasure p c bound j
      {z | ∃ d, finiteEntry p c b j i z = some d ∧ d.fresh = false ∧
        δ ≤ nodePerim (callerTree (p.finite j z.1).2.1 d (p.scale j)
          (pairAreaUnit (p.scale j)) a) ∧
        ¬ ArcGood η (p.scale j) (p.finite j z.1) d a} ≤ ε

/-- The number of macroscopic children of the first caller of a fixed query is tight. -/
def ChildTight : Prop :=
  ∀ (i q : ℕ) (δ : ℝ), 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℕ, ∀ᶠ j in atTop,
    finiteChartMeasure p c bound j {z | ∃ k ≥ K,
      δ ≤ nodePerim (payloadTree (finitePayload p F c b j z) i (q+1) [k])} ≤ ε
end Facts

/-- Query number and address of a payload node, compared with the node a of continuation i. -/
def Near (τ : ℝ) (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address)
    (s : ℕ × S12.Address) (x : BlockJoint c) : Prop :=
  nodeArea (payloadTree (x.2.1 b).2 i (s.1+1) s.2) = nodeArea (continuation c b i x a) ∧
  |nodePerim (payloadTree (x.2.1 b).2 i (s.1+1) s.2) - nodePerim (continuation c b i x a)| ≤ τ

def windowSet (M K : ℕ) (a : S12.Address) : Finset (ℕ × S12.Address) :=
  ((Finset.range M ×ˢ Finset.range K) ×ˢ a.tails.toFinset).image fun v =>
    (windowQuery ((v.1.1 : ℚ) / M) (((v.1.1 : ℚ) + 1) / M), v.1.2 :: v.2)

theorem mem_windowSet {M K : ℕ} {a : S12.Address} {s} (h : s ∈ windowSet M K a) :
    s.2 ≠ [] ∧ (diskEntryQuery s.1).1 = 0 := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨by simp, by rw [diskEntryQuery_window]⟩

section Extraction
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode} {b : Fin c.blocks} {bound : ℕ}

/-- One finite sample: a good arc, and no macroscopic child of late rank. -/
theorem match_sample (hc : Covariant p F c b bound)
    (hi : Invariant p c b bound) (hp : IsPrimaryExtraction p) (j : ℕ) :
    ∀ᵐ z ∂finiteChartMeasure p c bound j, ∀ i d a η, finiteEntry p c b j i z = some d →
      d.fresh = false → 0 < η → 2 / p.scale j ≤ η / 2 →
      ArcGood η (p.scale j) (p.finite j z.1) d a →
      ∀ K, (∀ m < ⌈1 / η⌉₊, ∀ k ≥ K, nodePerim (payloadTree (finitePayload p F c b j z) i
        (windowQuery ((m : ℚ) / ⌈1 / η⌉₊) (((m : ℚ) + 1) / ⌈1 / η⌉₊) + 1) [k]) < η / 2) →
      ∃ s ∈ windowSet ⌈1 / η⌉₊ K a, Near (2 / p.scale j) c b i a s (finiteJointAt p F c j z) := by
  filter_upwards [hc j, hi j, dense_ae hp c bound j] with z hcz hiz hdz
  intro i d a η hd hf hη hsmall hgood K hK
  obtain ⟨hnd, hbig, b', k, r, c', e, s, rfl, hb', hcf, he, hk, hr, hpos, hper, hs1, hs2, harc⟩ := hgood
  set M := ⌈1 / η⌉₊ with hM
  have hM1 : 1 / η ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < 1 / η + 1 := Nat.ceil_lt_add_one (by positivity)
  have hMp : M ≤ d.disk.filling.1 := by
    have : (M : ℝ) ≤ d.disk.filling.1 := by linarith
    exact_mod_cast this
  have hM0 : (0 : ℝ) < M := (by positivity : 0 < 1 / η).trans_le hM1
  obtain ⟨m, hm1, hmM, hm3, hm4⟩ := window_index hη hs1 hs2 hM1
  let q := windowQuery ((m : ℚ) / M) (((m : ℚ) + 1) / M)
  have hq : diskEntryQuery q = (0, [((m : ℝ) / M, ((m : ℝ) + 1) / M)]) := by
    rw [diskEntryQuery_window]; push_cast; rfl
  have hq0 : (diskEntryQuery q).1 = 0 := by rw [hq]
  obtain ⟨g, hg, hge⟩ := window_target hdz hnd hm1 hmM hMp hq0 (by rw [hq])
  have hwin : ∀ h ∈ (mapQuery (p.finite j z.1).2.1 d.disk (diskEntryQuery q)).eligible,
      (h ∈ e.after.disk.boundary ∧ h ≠ e.after.frame.active) ∧ h ∉ e.child.boundary := by
    intro h hh
    obtain ⟨hmem, hw⟩ := List.mem_filter.1 hh
    simp only [decide_eq_true_eq] at hw
    rw [hq] at hw
    obtain ⟨w, hw0, -, -, -, hw1⟩ := hw
    obtain rfl := List.mem_singleton.1 hw0
    replace hw := hw1
    refine harc h hmem ?_
    have hlen : ((m : ℝ) + 1) / M - (m : ℝ) / M ≤ η := by
      rw [← sub_div, add_sub_cancel_left, div_le_iff₀ hM0]
      rwa [div_le_iff₀ hη, mul_comm] at hM1
    rw [abs_le]
    constructor <;> linarith [hw.1, hw.2]
  obtain ⟨k', hk'⟩ := hiz i d hd hf b' k r c' e hb' hcf he hk hr hpos (diskEntryQuery q) g hq0 hg
    (hwin g hge).1.1 (hwin g hge).1.2 (fun h hh => (hwin h hh).2)
  have hcov := hcz i d hd hf q
  have hkK : k' < K := by
    by_contra hcon
    have h1 := hK m hmM k' (not_lt.1 hcon)
    have h2 := (hk' [] (.inl rfl)).2
    have h3 := (hcov [k'] (by simp)).2
    rw [h3] at h1
    have h4 := (abs_le.1 h2).1
    linarith
  refine ⟨(q, k' :: r), ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨((m, k'), r), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range, List.mem_toFinset, List.mem_tails]
    exact ⟨⟨hmM, hkK⟩, ⟨b' ++ [k], by simp⟩⟩
  · have h1 := hk' r (.inr rfl)
    have h2 := hcov (k' :: r) (by simp)
    unfold Near
    rw [finite_continuation, hd, finite_payload]
    simp only [Option.map_some, Option.getD_some]
    exact ⟨h2.1.trans h1.1, by rw [h2.2]; exact h1.2⟩

/-- A finite list of payload nodes is enough, up to small mass, uniformly in the size. -/
theorem match_uniform (hp : IsPrimaryExtraction p) (hc : Covariant p F c b bound)
    (hi : Invariant p c b bound) (ha : ArcTight p c b bound) (ht : ChildTight p F c b bound)
    (i : ℕ) {a : S12.Address} (hane : a ≠ []) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × S12.Address), (∀ s ∈ S, s.2 ≠ [] ∧ (diskEntryQuery s.1).1 = 0) ∧
      ∀ᶠ j in atTop, finiteChartMeasure p c bound j {z |
        ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 = false ∧
        δ ≤ nodePerim (continuation c b i (finiteJointAt p F c j z) a) ∧
        ∀ s ∈ S, ¬ Near (2 / p.scale j) c b i a s (finiteJointAt p F c j z)} ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hη, h1⟩ := ha i a hane δ hδ (ε / 2) hε2
  set M := ⌈1 / η⌉₊
  have hM : (M : ℝ≥0∞) ≠ 0 := by
    have : 0 < M := Nat.ceil_pos.2 (by positivity)
    exact_mod_cast this.ne'
  have hεM : 0 < ε / 2 / M := ENNReal.div_pos hε2.ne' (ENNReal.natCast_ne_top M)
  choose K hK using fun m : ℕ => ht i (windowQuery ((m : ℚ) / M) (((m : ℚ) + 1) / M)) (η / 2)
    (by positivity) (ε / 2 / M) hεM
  let K' := (Finset.range M).sup K
  refine ⟨windowSet M K' a, fun s hs => mem_windowSet hs, ?_⟩
  have hsc : ∀ᶠ j in atTop, 2 / p.scale j ≤ η / 2 :=
    (tendsto_const_nhds.div_atTop hp.1).eventually (Iic_mem_nhds (by positivity : (0:ℝ) < η / 2))
  have h2 : ∀ᶠ j in atTop, ∀ m ∈ Finset.range M, finiteChartMeasure p c bound j {z | ∃ k ≥ K m,
      η / 2 ≤ nodePerim (payloadTree (finitePayload p F c b j z) i
        (windowQuery ((m : ℚ) / M) (((m : ℚ) + 1) / M) + 1) [k])} ≤ ε / 2 / M :=
    (Finset.eventually_all _).2 fun m _ => hK m
  filter_upwards [h1, h2, hsc] with j h1 h2 hsc
  let A := {z | ∃ d, finiteEntry p c b j i z = some d ∧ d.fresh = false ∧
        δ ≤ nodePerim (callerTree (p.finite j z.1).2.1 d (p.scale j)
          (pairAreaUnit (p.scale j)) a) ∧ ¬ ArcGood η (p.scale j) (p.finite j z.1) d a}
  let B : ℕ → Set (Ω × MosaicMarks) := fun m => {z | ∃ k ≥ K m,
      η / 2 ≤ nodePerim (payloadTree (finitePayload p F c b j z) i
        (windowQuery ((m : ℚ) / M) (((m : ℚ) + 1) / M) + 1) [k])}
  calc _ ≤ finiteChartMeasure p c bound j (A ∪ ⋃ m ∈ Finset.range M, B m) := by
        refine measure_mono_ae ?_
        filter_upwards [match_sample hc hi hp j] with z hz hbad
        obtain ⟨hmode, hper, hno⟩ := hbad
        by_contra hcon
        obtain ⟨d, hd, hf⟩ := mode_entry p F c b j i z hmode
        rw [finite_continuation, hd] at hper
        simp only [Option.map_some, Option.getD_some] at hper
        have hA : z ∉ A := fun h => hcon (.inl h)
        have hB : ∀ m ∈ Finset.range M, z ∉ B m := fun m hm h => hcon (.inr (mem_biUnion hm h))
        have hgood : ArcGood η (p.scale j) (p.finite j z.1) d a := by
          by_contra hg; exact hA ⟨d, hd, hf, hper, hg⟩
        obtain ⟨s, hs, hn⟩ := hz i d a η hd hf hη hsc hgood K' (by
          intro m hm k hk
          by_contra hlt
          exact hB m (Finset.mem_range.2 hm)
            ⟨k, (Finset.le_sup (f := K) (Finset.mem_range.2 hm)).trans hk, not_lt.1 hlt⟩)
        exact hno s hs hn
    _ ≤ ε / 2 + ∑ m ∈ Finset.range M, ε / 2 / M :=
        (measure_union_le _ _).trans (add_le_add h1
          ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum h2)))
    _ = ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.mul_div_cancel hM (ENNReal.natCast_ne_top M), ENNReal.add_halves]
end Extraction

end CriticalFK.P1295
