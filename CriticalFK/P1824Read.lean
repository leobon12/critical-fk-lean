import CriticalFK.P1824Defs

/-! P1824: which nodes lie outside of a block is settled along good sequences, hence read by a Borel set of (tree, marks). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1824
open I01 S08 P1153 P1159

section settle
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}
  {m : ℕ → MosaicMarks}

/-- An owner has the darts of the disk. -/
theorem owner_piece {x : PalmSample} {P : ℝ} {m : MosaicMarks} {l : S12.Address} {d} (hd : finiteCaller x l = some d) {i : ℕ}
    (h : Owned c P l i (x, m) ∨ Kept x P (mosaicRequests c.key.requests) m d.disk i) :
    ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ Solid r ∧
      range d.disk.dart ⊆ (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).ownedDarts := by
  rcases h with ⟨d', p, h1, h2, h3, e, he, h4⟩ | ⟨n, u, hr, hown⟩
  · cases hd.symm.trans h1
    obtain ⟨r, hr, rfl⟩ := piece_request h2
    rw [P562.readMosaicPiece_request] at h3
    cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h3
    exact ⟨_, hr, trivial, fun y hy => ⟨e, he, h4 hy⟩⟩
  · exact ⟨_, hr, trivial, hown⟩

/-- Owners are unique. -/
theorem owner_unique {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) {l : S12.Address} {d}
    (hd : finiteCaller x l = some d) (h0 : 0 < d.disk.filling.1) {i i' : ℕ}
    (h : Owned c P l i (x, m) ∨ Kept x P (mosaicRequests c.key.requests) m d.disk i)
    (h' : Owned c P l i' (x, m) ∨ Kept x P (mosaicRequests c.key.requests) m d.disk i') : i = i' := by
  obtain ⟨r, hr, -, h1⟩ := owner_piece hd h
  obtain ⟨r', hr', -, h2⟩ := owner_piece hd h'
  by_contra hne
  exact P874.key_ne_of_disjoint h0 (Disjoint.mono h1 h2 ((P865.adm_of hR.1).apart i r i' r' hr hr' hne).1) rfl

/-- **One owner from some size on**, if no request starts in the disk. -/
theorem one_owner {l : S12.Address} {ad : ℕ → S12.Address} (hT : TreeGood t) (hS : Seq P x t)
    (hF : P1483.Full (seqData P x t H) ()) (hR : ∀ j, c.Realized (x j) (P j) (m j))
    (hown : ∀ i, Settles fun j => Owned c (P j) l i (x j, m j))
    (had : ∀ᶠ j in atTop, Names (x j) (mosaicRequests c.key.requests) l ad) :
    ∃ i, ∀ᶠ j in atTop, ∃ d, finiteCaller (x j) l = some d ∧ 0 < d.disk.filling.1 ∧
      (Owned c (P j) l i (x j, m j) ∨ Kept (x j) (P j) (mosaicRequests c.key.requests) (m j) d.disk i) := by
  by_cases h : ∃ i, ∀ᶠ j in atTop, Owned c (P j) l i (x j, m j)
  · obtain ⟨i, h⟩ := h
    refine ⟨i, ?_⟩
    filter_upwards [h, hF l] with j h1 ⟨d, h2, h3⟩
    exact ⟨d, h2, h3, Or.inl h1⟩
  · rw [not_exists] at h
    have h1 : ∀ᶠ j in atTop, ∀ i, ¬ Owned c (P j) l i (x j, m j) := by
      have h2 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (mosaicRequests c.key.requests).length, ¬ Owned c (P j) l i (x j, m j) :=
        (Filter.eventually_all_finset _).2 fun i _ => (hown i).resolve_left (h i)
      filter_upwards [h2] with j h2 i h3
      obtain ⟨d, p, -, h4, -⟩ := id h3
      obtain ⟨r, hr, -⟩ := piece_request h4
      exact h2 i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1) h3
    have h2 : ∀ᶠ j in atTop, Names (x j) (mosaicRequests c.key.requests) l ad ∧ ∃ d, finiteCaller (x j) l = some d ∧
        0 < d.disk.filling.1 ∧ ∃ i, Kept (x j) (P j) (mosaicRequests c.key.requests) (m j) d.disk i ∧ Under (ad i) l := by
      filter_upwards [h1, had, flag_ev hT hS hF l] with j h3 h4 ⟨d, h5, h6, y, hy⟩
      exact ⟨h4, d, h5, h6, (owner_exists (hR j) h4 h5 hy).resolve_left fun ⟨i, hi⟩ => h3 i hi⟩
    obtain ⟨j₀, hN₀, d₀, h3, h4, i₀, h5, h6⟩ := h2.exists
    refine ⟨i₀, ?_⟩
    filter_upwards [h2] with j ⟨hN, d, h7, h8, i, h9, h10⟩
    refine ⟨d, h7, h8, Or.inr ?_⟩
    have hi : i = i₀ := by
      obtain ⟨n, u, hr, -⟩ := id h9
      obtain ⟨n', u', hr', -⟩ := id h5
      rcases List.prefix_or_prefix_of_prefix h6.2 h10.2 with q | q
      · exact (kept_unique (hR j₀) hN₀ h3 h4 h5 hr ⟨h6.1.trans h10.1.symm, q⟩ h10).symm
      · exact kept_unique (hR j) hN h7 h8 h9 hr' ⟨h10.1.trans h6.1.symm, q⟩ h6
    exact hi ▸ h9

/-- **Whether a node lies outside of the block is settled.** -/
theorem out_settles (b : Fin c.blocks) (l : S12.Address) (hT : TreeGood t) (hS : Seq P x t)
    (g : P1374.Base (seqData P x t H) ()) (hF : P1483.Full (seqData P x t H) ()) (hR : ∀ j, c.Realized (x j) (P j) (m j))
    (hown : ∀ i, Settles fun j => Owned c (P j) l i (x j, m j)) : Settles fun j => OutAt c b (P j) l (x j, m j) := by
  rcases names_settle hT g hF hR l with h | ⟨ad, had⟩
  · right
    filter_upwards [h] with j h
    rintro ⟨d, hd, h2, -⟩
    exact h d hd h2
  obtain ⟨i, hi⟩ := one_owner hT hS hF hR hown (had.mono fun j h => h.1)
  by_cases hg : i ∈ c.groups.getD b.val []
  · right
    filter_upwards [hi] with j ⟨d, h1, h2, h3⟩
    rintro ⟨d', h4, -, i', h5, h6⟩
    cases h1.symm.trans h4
    exact h5 (owner_unique (hR j) h1 h2 h3 h6 ▸ hg)
  · left
    filter_upwards [hi, had] with j ⟨d, h1, h2, h3⟩ h4
    exact ⟨d, h1, h4.2 d h1, i, hg, h3⟩

end settle

/-! ### One Borel set for all surfaces: the scale is a part of the sample -/

/-- Samples with a scale at least j, rings balanced up to 1/(k+1), and ranks s. -/
def classes (c : FiniteChartCode) (s : List ℕ) (k j : ℕ) : Set (ℝ × PalmSample × MosaicMarks) :=
  {w | (j : ℝ) ≤ w.1 ∧ w.2 ∈ samples (fun _ => w.1) c k 0 ∧ w.2.2.2 = s}

def treeRead (_ : ℕ) (w : ℝ × PalmSample × MosaicMarks) : S12.PrimaryInput × Seeds :=
  (finitePrimary w.2.1 w.1 (pairAreaUnit w.1), w.2.2.1)

/-- The Borel set: limits near which all samples have the node outside of the block. -/
def outSet (c : FiniteChartCode) (b : Fin c.blocks) (l : S12.Address) : Set (S12.PrimaryInput × MosaicMarks) :=
  {v | ∃ n, (v.1, v.2.1) ∈ sure (classes c v.2.2) treeRead (fun _ w => OutAt c b w.1 l w.2) n}

theorem outSet_measurable (c : FiniteChartCode) (b : Fin c.blocks) (l : S12.Address) : MeasurableSet (outSet c b l) := by
  have e : outSet c b l = ⋃ s : List ℕ, ⋃ n, {v | v.2.2 = s} ∩ (fun v : S12.PrimaryInput × MosaicMarks => (v.1, v.2.1)) ⁻¹'
      sure (classes c s) treeRead (fun _ w => OutAt c b w.1 l w.2) n := by
    ext v
    simp only [outSet, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨n, h⟩ => ⟨_, n, rfl, h⟩, fun ⟨s, n, h, h'⟩ => ⟨n, h ▸ h'⟩⟩
  rw [e]
  refine .iUnion fun s => .iUnion fun n => ?_
  have m1 : Measurable fun v : S12.PrimaryInput × MosaicMarks => v.2.2 := measurable_snd.snd
  have m2 : Measurable fun v : S12.PrimaryInput × MosaicMarks => (v.1, v.2.1) := measurable_fst.prodMk measurable_snd.fst
  exact (m1 (measurableSet_singleton s)).inter (m2 (sure_open _ _ _ _).measurableSet)

/-- Along good sequences the status is settled. -/
theorem settles_classes {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) (l : S12.Address) {t : S12.PrimaryInput}
    {u : Seeds} {s : List ℕ} (ht : TreeGood t) (hu : Quiet t u) {J : ℕ → ℕ} {w : ℕ → ℝ × PalmSample × MosaicMarks}
    (hJ : Tendsto J atTop atTop) (hw : ∀ n, w n ∈ classes c s n (J n))
    (hl : Tendsto (fun n => treeRead (J n) (w n)) atTop (𝓝 (t, u))) : Settles fun n => OutAt c b (w n).1 l (w n).2 := by
  have hP : Tendsto (fun n => (w n).1) atTop atTop :=
    tendsto_atTop_mono (fun n => (hw n).1) (tendsto_natCast_atTop_atTop.comp hJ)
  have hs := seq_of (P := fun n => (w n).1) hP (J := id) (w := fun n => (w n).2) (c := c) tendsto_id (fun n => (hw n).2.1)
    ((continuous_fst.tendsto _).comp hl)
  have H : ∀ n, Placement (w n).2.1 := fun n => (hw n).2.1.1.some
  obtain ⟨g, hF⟩ := SeqBase_of _ _ t H ht hs
  exact out_settles b l ht hs g hF (fun n => (hw n).2.1.2.1)
    (MarksOwn_of c hc l _ _ t H (fun n => (w n).2.2) ht hs g hF (fun n => (hw n).2.1.2.1) u s (fun n => (hw n).2.2)
      ((continuous_snd.tendsto _).comp hl) hu)

/-- **Which nodes lie outside of a block is settled and read from tree and marks**, by one Borel set for all surfaces. -/
theorem out_read (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type}
    [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {c : FiniteChartCode} (hc : c.Separable) :
    ∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw, Real x c s → ∀ (b : Fin c.blocks) (l : S12.Address),
      Settles (fun j => OutAt c b (x.primary.scale j) l (x.primary.finite j s.1, s.2)) ∧
      (LateOut x c b l s ↔ ((x.primary.limit s.1).tree, s.2) ∈ outSet c b l) := by
  have := P599.Cut.markLaw_sfinite
  have := (P589.surface_core κ x hx).1
  obtain ⟨hP, hlab, hmesh⟩ := labels_ring hx
  have ht : AEMeasurable (fun ω => (x.primary.limit ω).tree) x.primary.law := ((P589.SurfaceInputMeasurable_of κ Ω x hx).2).fst
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlab, Measure.quasiMeasurePreserving_fst.ae hmesh,
    Measure.quasiMeasurePreserving_fst.ae (good_ae (FreeTree_of h1 h3) (UnitTree_of h1 h3) hx), quiet_ae ht] with
    z z1 z2 z3 z4 hreal b l
  have hk : ∀ k, ∀ᶠ j in atTop, (x.primary.scale j, x.primary.finite j z.1, z.2) ∈ classes c z.2.2 k k := fun k => by
    filter_upwards [in_samples x.primary (c := c) z2.2.2.2.1 hreal k, hP.eventually_ge_atTop (k : ℝ)] with j h4 h5
    exact ⟨h5, h4, rfl⟩
  have hr : Tendsto (fun j => treeRead j (x.primary.scale j, x.primary.finite j z.1, z.2)) atTop
      (𝓝 ((x.primary.limit z.1).tree, z.2.1)) :=
    (tendsto_pi_nhds.2 fun a => (z1 a).2.2.2).prodMk_nhds tendsto_const_nhds
  have near : ∀ {H' : ℕ → ℝ × PalmSample × MosaicMarks → Prop} {n},
      ((x.primary.limit z.1).tree, z.2.1) ∈ sure (classes c z.2.2) treeRead H' n →
        ∀ᶠ j in atTop, H' n (x.primary.scale j, x.primary.finite j z.1, z.2) := by
    intro H' n h
    filter_upwards [hr.eventually ((sure_open _ _ _ _).mem_nhds h), hk n] with j a1 a2
    exact sure_spec le_rfl a2 a1
  rcases decided (K := classes c z.2.2) (r := treeRead) (H := fun _ w => OutAt c b w.1 l w.2) fun J w hJ hw hl =>
      settles_classes hc b l z3 z4 hJ hw hl with ⟨n, h⟩ | ⟨n, h⟩
  · exact ⟨.inl (near h), iff_of_true (near h) ⟨n, h⟩⟩
  · refine ⟨.inr (near h), iff_of_false (fun h' => ?_) ?_⟩
    · obtain ⟨j, j1, j2⟩ := ((near h).and h').exists
      exact j1 j2
    · rintro ⟨n', h'⟩
      obtain ⟨j, j1, j2⟩ := ((near h).and (near h')).exists
      exact j1 j2

end CriticalFK.P1824
#print axioms CriticalFK.P1824.out_read
