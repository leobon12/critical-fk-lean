import CriticalFK.P1769Entry
import CriticalFK.P1769Near
import CriticalFK.P1822Cell

/-! P1769: at one good sample the area of a caller below an entry is the area of the limit of its cells. The flags in the cells give one
inequality, the flags outside the other one: the two limits meet in a null set only, since almost every point has small cells of nodes around it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1769
open I01 S08 ST3 P1587 P1761 P1858 P1828
open P1822 (Node limitCell entryAt Late)

theorem flag_in_cell {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (hD : P1158.Crosses D) {t : ST1.Flag n} (h : Sum.inl t ∈ range D.dart) :
    range (ST1.flagInclusion M.1.val t) ⊆ D.cell := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨a, ha⟩ := h
  exact .inl (.inl (mem_iUnion₂.2 ⟨t, ⟨a, fun i _ => P872.crossed_off ((hD a).2 ⟨t, ha⟩) i, t, ha, rfl⟩, p, rfl⟩))

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {c : FiniteChartCode} {m : MosaicMarks}

/-- The limit of the cells of the caller below the entry. -/
def rawCell (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (s : Ω × MosaicMarks) : Set ST1.Sphere :=
  spatialUpperLimit fun j => x.primary.placement s.1 j '' refinedCell c b (x.primary.finite j s.1) (x.primary.scale j) s.2 (.inl (i,a))

/-- What is used of one sample. -/
structure Fair (x : RawSurfaceData Ω) (ω : Ω) (c : FiniteChartCode) (m : MosaicMarks) : Prop where
  good : ∃ η c', Good x ω η c'
  sample : P1824.Sample x ω
  tight : ∀ᵐ p ∂((x.sphere ω).1.1.1.2 : Measure ST3.Sphere), ∀ n, Tight n (p, (x.sphere ω).1.1.2)
  rope : P1471.Rope c x.primary.scale (fun j => x.primary.finite j ω) (x.primary.limit ω).tree m
  nodes : ∀ (b : Fin c.blocks) (i : ℕ) (a : S12.Address), rawCell x c b i a (ω, m) =
    ⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit ω).tree e ∧ Late x c b i a (ω, m) e}, limitCell x ω e)

namespace Fair
variable (F : Fair x ω c m)
include F

theorem real : ∀ᶠ j in atTop, c.Realized (x.primary.finite j ω) (x.primary.scale j) m := F.rope.chain.track.real

/-- Near an interior point of the cell of a node all flags belong to the node. -/
theorem near_flags {e : S12.Address} (he : Node (x.primary.limit ω).tree e) {z : ST3.Sphere} (hz : z ∈ interior (limitCell x ω e)) :
    ∃ ε > 0, ∀ᶠ j in atTop, ∀ t p, dist (x.primary.placement ω j (ST1.flagInclusion _ t p)) z < ε →
      ∀ d, finiteCaller (x.primary.finite j ω) e = some d → Sum.inl t ∈ range d.disk.dart := by
  obtain ⟨ε, hε, h⟩ := F.sample.inner e he z hz
  exact ⟨ε, hε, h.mono fun j hj t p hd d hc => (P872.exact_caller _ e hc).good.centre_iff (hj t p hd d hc (mem_range_self _))⟩

/-- The flags outside of the caller below the entry. -/
def rest (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (s : Ω × MosaicMarks) : Set ST1.Sphere :=
  spatialUpperLimit fun j => x.primary.placement s.1 j '' ⋃ t ∈ (entryFlags c b i a (x.primary.finite j s.1) (x.primary.scale j) s.2)ᶜ,
    range (ST1.flagInclusion (ST1.representative (x.primary.finite j s.1).2.1.1.1).1.val t)

/-- The share of the flags. -/
def quota (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (s : Ω × MosaicMarks) (j : ℕ) : ℝ :=
  ((entryFlags c b i a (x.primary.finite j s.1) (x.primary.scale j) s.2).card : ℝ) / (4 * (((x.primary.finite j s.1).1 : ℝ) + 1))

variable {b : Fin c.blocks} {i : ℕ} {a : S12.Address} {r : ℝ}

theorem low (hr : Tendsto (quota x c b i a (ω, m)) atTop (𝓝 r)) : ENNReal.ofReal r ≤ ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (rawCell x c b i a (ω, m)) := by
  obtain ⟨η, c', G⟩ := F.good
  refine P1824.mass_flags G.sound.spatial (isClosed_iInter fun _ => isClosed_closure) subset_rfl ?_ hr
  filter_upwards [F.real] with j hj t ht p
  obtain ⟨d, hd, h⟩ := (Finset.mem_filter.1 ht).2
  refine mem_image_of_mem _ ?_
  have e : refinedCell c b (x.primary.finite j ω) (x.primary.scale j) m (.inl (i,a)) = d.disk.cell := by
    rw [P1471.refined_eq, hd]; rfl
  rw [e]
  exact flag_in_cell (entry_fit hj hd).1 h (mem_range_self p)

/-- The part of a node in the limit. -/
theorem in_node (hr : Tendsto (quota x c b i a (ω, m)) atTop (𝓝 r)) {e : S12.Address}
    (h : ∀ᶠ j in atTop, ∃ d d', entryAt c b i a (x.primary.finite j ω) (x.primary.scale j) m = some d ∧
      finiteCaller (x.primary.finite j ω) e = some d' ∧ range d.disk.dart ⊆ range d'.disk.dart) :
    ENNReal.ofReal r ≤ ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (limitCell x ω e) := by
  obtain ⟨η, c', G⟩ := F.good
  refine P1824.mass_flags G.sound.spatial (isClosed_iInter fun _ => isClosed_closure) subset_rfl ?_ hr
  filter_upwards [h] with j ⟨d, d', h1, h2, h3⟩ t ht p
  obtain ⟨d₁, hd, h⟩ := (Finset.mem_filter.1 ht).2
  cases h1.symm.trans hd
  unfold finitePrimaryCell; rw [h2]
  exact mem_image_of_mem _ (flag_in_cell (P1158.finiteCaller_crosses h2) (h3 h) (mem_range_self p))

/-- An entry with a late node has a positive share. -/
theorem quota_pos (hr : Tendsto (quota x c b i a (ω, m)) atTop (𝓝 r)) {e : S12.Address} (he : Late x c b i a (ω, m) e) : 0 < r := by
  obtain ⟨η, c', G⟩ := F.good
  have h1 := P1824.share G.sound e
  refine lt_of_lt_of_le (b := (P1160.area (x.primary.limit ω) e).toReal / Real.exp (2 * x.height ω)) ?_ (le_of_tendsto_of_tendsto h1 hr ?_)
  · exact div_pos (ENNReal.toReal_pos (G.sound.fine.good e).area_pos.ne' (G.sound.fine.good e).area_top) (Real.exp_pos _)
  · filter_upwards [he] with j ⟨d, d', h2, h3, h4⟩
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_)) (by positivity)
    obtain ⟨d₁, h5, h6⟩ := (Finset.mem_filter.1 ht).2
    cases h3.symm.trans h5
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, d, h2, h4.1 h6⟩

/-- **Inside and outside meet in a null set.** -/
theorem meet (hr : Tendsto (quota x c b i a (ω, m)) atTop (𝓝 r)) :
    ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (rawCell x c b i a (ω, m) ∩ rest x c b i a (ω, m)) = 0 := by
  obtain ⟨η, c', G⟩ := F.good
  have H := G.sound
  have hcen : ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere) (x.sphere ω).2.1.trace = 0 := by
    obtain ⟨o, ho⟩ := H.central
    rw [← ho]; exact (H.sphere.loops o).2
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [F.tight, measure_eq_zero_iff_ae_notMem.1 hcen] with p hp hpc ⟨h1, h2⟩
  have h1' := h1
  rw [F.nodes b i a] at h1'
  -- a late node, so the share is positive
  obtain ⟨e₀, he₀⟩ : ∃ e₀, Late x c b i a (ω, m) e₀ := by
    obtain ⟨q, hq, -⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 h1' 0) 1 one_pos
    obtain ⟨e, he, -⟩ := mem_iUnion₂.1 hq
    exact ⟨e, he.2.2⟩
  have hr0 := F.quota_pos hr he₀
  obtain ⟨U, hpU, hU, hUr⟩ := ({p} : Set ST3.Sphere).exists_isOpen_lt_of_lt (μ := ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere)) (ENNReal.ofReal r)
    (by rw [H.sphere.no_atoms p]; exact ENNReal.ofReal_pos.2 hr0)
  obtain ⟨e, hN, hpe, heU⟩ := small_node G hp hpc (hU.mem_nhds (hpU rfl))
  obtain ⟨ε, hε, hnear⟩ := F.near_flags hN hpe
  rcases rope_place F.rope b i a with h3 | h3
  · obtain ⟨j, h4, d, d', h5, -⟩ := (h3.and he₀).exists
    rw [h4] at h5; cases h5
  rcases h3 e with h3 | h3 | h3
  · -- all flags near p are inside
    obtain ⟨N, hN'⟩ := eventually_atTop.1 (hnear.and h3)
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 h2 N) ε hε
    obtain ⟨j, hj, u, hu, rfl⟩ := mem_iUnion₂.1 hq
    obtain ⟨t, ht, w, rfl⟩ := mem_iUnion₂.1 hu
    obtain ⟨h4, d, d', h5, h6, h7⟩ := hN' j hj
    refine Finset.mem_compl.1 ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, d, h5, h7 (h4 t w (by rwa [dist_comm]) d' h6)⟩)
  · -- a late node meets the interior of the cell of e
    obtain ⟨q, hq, hqe⟩ := mem_closure_iff.1 (mem_iInter.1 h1' 0) _ isOpen_interior hpe |>.imp fun q h => And.symm h
    obtain ⟨e', ⟨-, hN', hL⟩, hqe'⟩ := mem_iUnion₂.1 hq
    obtain ⟨V, hV, hVe⟩ := P1473.cell_side H e' hN'
    rw [hVe] at hqe'
    obtain ⟨q', hq1, hq2⟩ := mem_closure_iff.1 hqe' _ isOpen_interior hqe
    obtain ⟨ε₁, hε₁, h4⟩ := F.near_flags hN hq1
    obtain ⟨ε₂, hε₂, h5⟩ := F.near_flags hN' (interior_maximal (by rw [hVe]; exact subset_closure) hV hq2)
    obtain ⟨j, h6, h7, ⟨d, d', g1, g2, g3⟩, ⟨d₁, d₁', g4, g5, g6⟩⟩ := (h4.and (h5.and (h3.and hL))).exists
    obtain ⟨u, hu⟩ := (x.primary.placement ω j).surjective q'
    obtain ⟨t, w, rfl⟩ := flags_cover _ u
    cases g1.symm.trans g4
    exact disjoint_left.1 g3 (h6 t w (by rw [hu, dist_self]; exact hε₁) d' g2) (g6.1 (h7 t w (by rw [hu, dist_self]; exact hε₂) d₁' g5))
  · exact absurd ((F.in_node hr h3).trans (measure_mono heU)) (not_le.2 hUr)

/-- **The area of the limit of the cells.** -/
theorem mass (hr : Tendsto (quota x c b i a (ω, m)) atTop (𝓝 r)) :
    ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (rawCell x c b i a (ω, m)) = ENNReal.ofReal r := by
  obtain ⟨η, c', G⟩ := F.good
  have hr0 : 0 ≤ r := ge_of_tendsto' hr fun j => by unfold quota; positivity
  set μ := ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere)
  have cl : IsClosed (rest x c b i a (ω, m)) := isClosed_iInter fun _ => isClosed_closure
  have h1 := F.low hr
  have h2 : ENNReal.ofReal (1 - r) ≤ μ (rest x c b i a (ω, m)) := by
    refine P1824.mass_flags G.sound.spatial (L := fun j => (entryFlags c b i a (x.primary.finite j ω) (x.primary.scale j) m)ᶜ) cl subset_rfl
      (.of_forall fun j t ht p => mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ht, mem_range_self p⟩)) ?_
    refine (tendsto_const_nhds.sub hr).congr fun j => ?_
    have hN : (Fintype.card (ST1.Flag (ST4.size (x.primary.finite j ω).1)) : ℝ) = 4 * (((x.primary.finite j ω).1 : ℝ) + 1) := by
      rw [P84.flag_card]; simp [ST4.size]
    have hne : (4 * (((x.primary.finite j ω).1 : ℝ) + 1)) ≠ 0 := by positivity
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), hN, sub_div, div_self hne]; rfl
  have h3 : μ (rawCell x c b i a (ω, m)) + μ (rest x c b i a (ω, m)) ≤ 1 := by
    rw [← measure_union_add_inter _ cl.measurableSet, F.meet hr, add_zero]; exact prob_le_one
  refine le_antisymm ?_ h1
  have h4 : 1 ≤ ENNReal.ofReal r + ENNReal.ofReal (1 - r) := by
    refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
    rw [add_sub_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (((add_le_add_right h2 _).trans h3).trans h4)

end Fair
end CriticalFK.P1769
#print axioms CriticalFK.P1769.Fair.mass
