import CriticalFK.P1193Glue
import CriticalFK.P564Cylinder

/-! P1193: from the limit laws depth by depth to ONE limit law of the tree of an entry, for all sequences. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1193
open I01 P564

/-- Convergence of entry data; a fresh entry needs no labels. -/
structure Near (P : ℕ → ℝ) (n : ℕ → ℕ) (m' : ℕ → EntryMode) (r : ℝ) (m : EntryMode) (e : EntryExtra) : Prop where
  scale : Tendsto P atTop atTop
  size : Tendsto (fun j => (n j : ℝ) / P j) atTop (𝓝 r)
  mode : Tendsto m' atTop (𝓝 m)
  extra : m.1 = false → Tendsto (fun j => entryExtra (m' j)) atTop (𝓝 e)

/-- The number of a label. -/
def val' : Unit ⊕ ℝ → ℝ := Sum.elim (fun _ => 0) id

structure IsLaw (r : ℝ) (m : EntryMode) (e : EntryExtra) (ν : Measure S12.PrimaryInput) : Prop where
  prob : IsProbabilityMeasure ν
  lim : ∀ P n m', Near P n m' r m e → ∀ g : S12.PrimaryInput →ᵇ ℝ,
    Tendsto (fun j => ∫ t, g t ∂entryLaw (P j) (n j) (m' j)) atTop (𝓝 (∫ t, g t ∂ν))

/-- For regular data of an inherited entry the position of the labels is read from the labels. -/
theorem extra_eq {m : EntryMode} {e : EntryExtra} (h : Reg m e) (hm : m.1 = false) : entryExtra m = e := by
  obtain h | ⟨-, h | ⟨h0, hab, h1, hk, -, hd⟩⟩ := h
  · cases h
  · rw [hm] at h; cases h
  obtain ⟨b, lo, hi⟩ := e
  dsimp only at h0 hab h1 hk hd
  have in1 : ∀ k, b k = true → ∃ x ∈ Ioo lo hi, m.2.2.1 k = .inr x := fun k hb => by
    rcases hk k with h | h
    · rw [h.1] at hb; cases hb
    · exact h.2
  have out : ∀ k, b k = false → m.2.2.1 k = .inr 1 := fun k hb => by
    rcases hk k with h | h
    · exact h.2
    · rw [h.1] at hb; cases hb
  have v1 : ∀ d k, labelOr d (m.2.2.1 k) = if b k = true then val' (m.2.2.1 k) else d := by
    intro d k
    cases hb : b k with
    | false => rw [out k hb]; simp [labelOr]
    | true =>
      obtain ⟨x, hx, e⟩ := in1 k hb
      rw [e]
      simp [labelOr, val', lt_of_lt_of_le hx.2 h1]
  have v2 : ∀ k, b k = true → val' (m.2.2.1 k) ∈ Ioo lo hi := fun k hb => by
    obtain ⟨x, hx, e⟩ := in1 k hb
    rw [e]; exact hx
  have w1 : ∀ k, lowLabel (m.2.2.1 k) = if b k = true then val' (m.2.2.1 k) else 1 := by
    intro k
    cases hb : b k with
    | false => rw [out k hb]; simp [lowLabel]
    | true =>
      obtain ⟨x, hx, e⟩ := in1 k hb
      rw [e]
      simp [lowLabel, val', lt_of_lt_of_le hx.2 h1, lt_of_le_of_lt h0 hx.1]
  have bd1 : ∀ k, lo ≤ lowLabel (m.2.2.1 k) := fun k => by
    rw [w1]; split_ifs with hb
    · exact (v2 k hb).1.le
    · linarith
  have bd2 : ∀ k, labelOr 0 (m.2.2.1 k) ≤ hi := fun k => by
    rw [v1]; split_ifs with hb
    · exact (v2 k hb).2.le
    · linarith
  refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ ?_)
  · change insideLabel (m.2.2.1 k) = b k
    cases hb : b k with
    | false => rw [out k hb]; simp [insideLabel]
    | true =>
      obtain ⟨x, hx, e⟩ := in1 k hb
      rw [e]; simp [insideLabel, lt_of_lt_of_le hx.2 h1]
  · change (⨅ k, lowLabel (m.2.2.1 k)) = lo
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_ciInf bd1)
    obtain ⟨k, hb, x, hx, e⟩ := hd lo (min hi (lo + ε)) le_rfl (lt_min hab (by linarith)) (min_le_left _ _)
    refine (ciInf_le ⟨lo, by rintro _ ⟨k, rfl⟩; exact bd1 k⟩ k).trans ?_
    rw [w1, hb, e]
    exact (hx.2.trans_le (min_le_right _ _)).le
  · change (⨆ k, labelOr 0 (m.2.2.1 k)) = hi
    refine le_antisymm (ciSup_le bd2) (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨k, hb, x, hx, e⟩ := hd (max lo (hi - ε)) hi (le_max_left _ _) (max_lt hab (by linarith)) le_rfl
    have h2 : x ≤ ⨆ k, labelOr 0 (m.2.2.1 k) := by
      refine le_trans ?_ (le_ciSup ⟨hi, by rintro _ ⟨k, rfl⟩; exact bd2 k⟩ k)
      rw [v1, hb, e]
      exact le_rfl
    linarith [(le_max_right lo (hi - ε)).trans_lt hx.1]

/-- The tree of a fresh entry depends on sign and direction only. -/
theorem tree_fresh {m m' : EntryMode} (h : m.1 = true) (h' : m'.1 = true) (e : m'.2.1 = m.2.1) (P : ℝ)
    (D : S08.Filling) (u : Seeds) : entryTree P D u m' = entryTree P D u m := by
  have ht : ∀ J : JoinedDisk D.1 D.2, entryTape J u m' = entryTape J u m := fun J => by
    funext q
    simp [entryTape, h, h', e]
  have hc : ∀ (J : JoinedDisk D.1 D.2) u, entryCaller J u m' = entryCaller J u m := fun J u => by
    simp [entryCaller, h, h', e]
  unfold entryTree
  cases joinedDisk D.2 with
  | none => rfl
  | some J =>
    let G : Seeds → S12.PrimaryInput := fun v => callerTree (J.sample, v) (entryCaller J v m) P (pairAreaUnit P)
    have a : callerTree (J.sample, entryTape J u m') (entryCaller J (entryTape J u m') m') P (pairAreaUnit P) =
        G (entryTape J u m') := by rw [hc]
    exact a.trans (congrArg G (ht J))

theorem law_fresh {m m' : EntryMode} (h : m.1 = true) (h' : m'.1 = true) (e : m'.2.1 = m.2.1) (P : ℝ) (n : ℕ) :
    entryLaw P n m' = entryLaw P n m := by
  unfold entryLaw
  simp only [tree_fresh h h' e]

/-- Finite readings determine weak convergence. -/
theorem weak_of_looks {μ : ℕ → Measure S12.PrimaryInput} {ν : Measure S12.PrimaryInput}
    (hμ : ∀ j, IsProbabilityMeasure (μ j)) (hν : IsProbabilityMeasure ν)
    (h : ∀ (I : Finset S12.Address) (f : (I → Unit ⊕ S12.PrimaryNode) →ᵇ ℝ),
      Tendsto (fun j => ∫ t, f (look I t) ∂μ j) atTop (𝓝 (∫ t, f (look I t) ∂ν)))
    (g : S12.PrimaryInput →ᵇ ℝ) : Tendsto (fun j => ∫ t, g t ∂μ j) atTop (𝓝 (∫ t, g t ∂ν)) := by
  obtain ⟨_, _, _⟩ := good_slot
  have hm : Measurable (Prod.mk () : S12.PrimaryInput → Unit × S12.PrimaryInput) := measurable_prodMk_left
  have tr : ∀ (m : Measure S12.PrimaryInput) (f : (Unit × S12.PrimaryInput) → ℝ), Measurable f →
      ∫ z, f z ∂m.map (Prod.mk ()) = ∫ t, f ((), t) ∂m := fun m f hf =>
    integral_map hm.aemeasurable hf.aestronglyMeasurable
  have := weak_of_cylinders (X := Unit) (E := Unit ⊕ S12.PrimaryNode) (ι := S12.Address)
    (μ := fun j => (μ j).map (Prod.mk ())) (ν := ν.map (Prod.mk ()))
    (fun j => prob_map (hμ j) hm) (prob_map hν hm) (fun I f => by
      have hf : Measurable fun z : Unit × S12.PrimaryInput => f (cut I z) :=
        f.continuous.measurable.comp (measurable_cut I)
      simp only [tr _ _ hf]
      exact h I (f.compContinuous ⟨Prod.mk (), Continuous.prodMk_right ()⟩))
    (g.compContinuous ⟨Prod.snd, continuous_snd⟩)
  have hg : Measurable fun z : Unit × S12.PrimaryInput => g z.2 := g.continuous.measurable.comp measurable_snd
  change Tendsto (fun j => ∫ z, g z.2 ∂(μ j).map (Prod.mk ())) atTop (𝓝 (∫ z, g z.2 ∂ν.map (Prod.mk ()))) at this
  simpa only [tr _ _ hg] using this

/-- Sizes with a given limit. -/
theorem sizes {r : ℝ} (hr : 0 < r) : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop ∧
    Tendsto (fun j : ℕ => ((⌈r * ((j : ℝ) + 1)⌉₊ : ℕ) : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 r) := by
  have h : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact ⟨h, (tendsto_nat_ceil_mul_div_atTop hr.le).comp h⟩

theorem one_law_aux (h : ∀ d, Claim d) {m : EntryMode} {e : EntryExtra} (hm : Reg m e) (he : entryExtra m = e)
    {r : ℝ} (hr : 0 < r) : ∃ ν : Measure S12.PrimaryInput, IsProbabilityMeasure ν ∧ ∀ P n m', Toward P n m' r m e →
      ∀ g : S12.PrimaryInput →ᵇ ℝ,
        Tendsto (fun j => ∫ t, g t ∂entryLaw (P j) (n j) (m' j)) atTop (𝓝 (∫ t, g t ∂ν)) := by
  choose ν' hν' hlim using fun d => h d m e hm r hr
  have hc : Toward (fun j => (j : ℝ) + 1) (fun j => ⌈r * ((j : ℝ) + 1)⌉₊) (fun _ => m) r m e :=
    ⟨(sizes hr).1, (sizes hr).2, tendsto_const_nhds, by rw [he]; exact tendsto_const_nhds⟩
  obtain ⟨ν, hν, hν1⟩ := all_depths fun d => ⟨ν' d, hν' d, hlim d _ _ _ hc⟩
  refine ⟨ν, hν, fun P n m' ht => weak_of_looks (fun j => entryLaw_probability _ _ _) hν fun I f => ?_⟩
  have hd : ∀ a ∈ I, a.length < I.sup List.length + 1 := fun a ha => Nat.lt_succ_of_le (Finset.le_sup ha)
  have e1 := tendsto_nhds_unique (hν1 I f) (hlim _ _ _ _ hc I hd f)
  rw [e1]
  exact hlim _ _ _ _ ht I hd f

theorem one_law (h : ∀ d, Claim d) {m : EntryMode} {e : EntryExtra} (hm : Reg m e) {r : ℝ} (hr : 0 < r) :
    ∃ ν, IsLaw r m e ν := by
  cases hb : m.1 with
  | false =>
    obtain ⟨ν, hν, hl⟩ := one_law_aux h hm (extra_eq hm hb) hr
    exact ⟨ν, hν, fun P n m' hn => hl P n m' ⟨hn.scale, hn.size, hn.mode, hn.extra hb⟩⟩
  | true =>
    have hm' : Reg m (entryExtra m) := .inr ⟨⟨1, one_pos, rfl⟩, .inl hb⟩
    obtain ⟨ν, hν, hl⟩ := one_law_aux h hm' rfl hr
    refine ⟨ν, hν, fun P n m' hn g => ?_⟩
    refine (hl P n (fun _ => m) ⟨hn.scale, hn.size, tendsto_const_nhds, tendsto_const_nhds⟩ g).congr' ?_
    have h1 : ∀ᶠ j in atTop, (m' j).1 = true :=
      ((continuous_fst.tendsto m).comp hn.mode).eventually ((isOpen_discrete {true}).mem_nhds hb)
    have h2 : ∀ᶠ j in atTop, (m' j).2.1 = m.2.1 :=
      (((continuous_fst.comp continuous_snd).tendsto m).comp hn.mode).eventually
        ((isOpen_discrete {m.2.1}).mem_nhds rfl)
    filter_upwards [h1, h2] with j a b
    rw [law_fresh hb a b]

end CriticalFK.P1193
