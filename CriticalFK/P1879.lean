import CriticalFK.P1879Block
import CriticalFK.P1825Plan

/-! P1879: **`P1825.Gap2`**, the second part of the certificate. In the limit no label of a list lies at an end of the arc which a later
disk keeps of the rim (`fan_sharp`, `neat_ae`); so each label has two neighbours on the same side of the ends, and in the maps the
slots between them are all on the disk or all off it. For the entry itself see `fam_node`, `fam_stop`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1879
open I01 S48
open P1691 (exists_side)

section one
variable {k : ℕ} {x : FiniteSample k}

/-- A chain of callers which all go on with the list keeps the list. -/
theorem chain_pool : ∀ (b : List ℕ) {d c : FanCaller (ST1.representative x.1.1)}, descendCaller x d b = some c →
    (∀ b', b' <+: b → ∀ c', descendCaller x d b' = some c' → c'.fresh = false) → c.poolKey = d.poolKey ∧ c.originalRim = d.originalRim
  | [], d, c, h, _ => by obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
  | i :: b, d, c, h, hf => by
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    have h1 := chain_pool b h fun b' hb' c' hc' => hf (i :: b') (List.cons_prefix_cons.2 ⟨rfl, hb'⟩) c' (Option.bind_eq_some_iff.2 ⟨e, he, hc'⟩)
    have h2 : e.fresh = false := hf [i] (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩) e (Option.bind_eq_some_iff.2 ⟨e, he, rfl⟩)
    have h3 : e.poolKey = d.poolKey ∧ e.originalRim = d.originalRim := by
      have hm := List.mem_of_getElem? he
      rw [callerChildren, List.mem_mergeSort] at hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hm
        rcases P957.detached_shape x d a with ⟨pos, h⟩ | ⟨-, h⟩
        · rw [h] at h2; simp [freshCaller] at h2
        · rw [h]; exact ⟨rfl, rfl⟩
      · have hm := Option.mem_toList.1 hm
        obtain ⟨t, -, hm⟩ := Option.bind_eq_some_iff.1 (show terminalCaller x d = some e from hm)
        dsimp only at hm
        split_ifs at hm
        obtain rfl := Option.some.inj hm
        exact ⟨rfl, rfl⟩
    exact ⟨h1.1.trans h3.1, h1.2.trans h3.2⟩

/-- A slot which is not the first one is not the active slot of a caller with source zero. -/
theorem ne_active {c : FanCaller (ST1.representative x.1.1)} (hs : c.sourceIndex = 0) {u : ℕ} (hu : u ∈ c.disk.boundary)
    (h : 0 < c.disk.boundary.idxOf u) : u ≠ c.active := by
  rintro rfl
  have hp := List.length_pos_of_mem hu
  have e : c.active = c.disk.boundary[0] := by unfold FanCaller.active; rw [hs, List.getElem?_eq_getElem hp, Option.getD_some]
  rw [e] at h
  cases hb : c.disk.boundary with
  | nil => rw [hb] at hp; simp at hp
  | cons a l => simp [hb] at h
end one

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- **Near a label a primary caller has all slots or none**, and not its active slot. -/
theorem node_apart {ω : Ω} (H : Calm p ω) (A : S12.Address) (m : ℕ) : ∃ n : ℕ, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) A = some c →
    c.fresh = false → ∀ t, c.targetAt (p.finite j ω).2.1 m = some t → ∀ u ∈ c.originalRim,
      |(c.originalRim.idxOf u : ℝ) - c.originalRim.idxOf t| ≤ p.scale j / ((n : ℝ) + 1) →
        u ≠ c.active ∧ (u ∈ c.disk.boundary ↔ t ∈ c.disk.boundary) := by
  obtain ⟨n₁, h1⟩ := (node_tidy H A).wide m
  obtain ⟨n₂, h2⟩ : ∃ n : ℕ, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) A = some c → c.fresh = false →
      ∀ t, c.targetAt (p.finite j ω).2.1 m = some t → t ∉ c.disk.boundary → ∀ u ∈ c.originalRim,
        |(c.originalRim.idxOf u : ℝ) - c.originalRim.idxOf t| ≤ p.scale j / ((n : ℝ) + 1) → u ∉ c.disk.boundary := by
    obtain ⟨s, a, rfl⟩ := exists_side A
    obtain ⟨b, hb⟩ := exists_born H s a
    by_cases hab : a = b
    · subst hab
      refine ⟨0, ?_⟩
      filter_upwards [fresh_ev H.typ s a] with j hj c hc hf
      exact absurd ((hj c hc).1 hf) hb.root
    · obtain ⟨n, hn⟩ := node_out H.typ (H.neat s) hb hab m
      exact ⟨n, hn.mono fun j hj c hc _ => hj c hc⟩
  refine ⟨max n₁ n₂, ?_⟩
  filter_upwards [h1, h2, clear_ev H.typ A, H.typ.base.scale.eventually_gt_atTop 0] with j h1 h2 ⟨c', h3, h4, h5⟩ hP c hc hf t ht u hu hut
  have hcc := Option.some.inj (hc.symm.trans h3)
  subst hcc
  have hs : c.sourceIndex = 0 := by
    rcases h5.shape with ⟨h, -⟩ | ⟨-, h⟩
    · rw [hf] at h; cases h
    · exact h
  by_cases hb : t ∈ c.disk.boundary
  · obtain ⟨k1, k2⟩ := (h1 c ⟨hf, hc⟩ t ht hb).keep u hu (hut.trans (scale_le hP.le (le_max_left _ _)))
    exact ⟨ne_active hs k1 k2, iff_of_true k1 hb⟩
  · have k1 := h2 c hc hf t ht hb u hu (hut.trans (scale_le hP.le (le_max_right _ _)))
    refine ⟨?_, iff_of_false k1 hb⟩
    rintro rfl
    refine k1 ?_
    have hp : 0 < c.disk.boundary.length := by rw [P656.boundary_length]; exact h4
    unfold FanCaller.active
    rw [hs, List.getElem?_eq_getElem hp, Option.getD_some]
    exact List.getElem_mem hp

/-- **The task.** -/
theorem Gap2_of : CriticalFK.P1825.Gap2 := by
  intro h1 h3 Ω _ p hp c _ b i bound a
  have hcalm : ∀ᵐ ω ∂p.law, (∀ s, Neat (lim p ω s)) ∧ P1291.Upright p ω := (neat_ae h1 h3 hp).and ((P1291.limit_nodes h1 h3 hp).mono fun _ h => h.1)
  have sM : SFinite mosaicMarkLaw := by
    have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  filter_upwards [P1785.fine_ae h1 h3 hp c bound, ae_restrict_of_ae (P1665.ends_ae h1 h3 hp),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hcalm), H21.same_ae h1 h3 hp c bound] with z g hE ⟨hN, hU⟩ hsame K
  have H : Calm p z.1 := ⟨g.typ, hN, hU, g.good⟩
  have hL : H21.Lives p z.1 := fun a v hv => (P1160.node_good g.typ.conv.good hv).life_pos
  have E := block_tidy H ⟨g.good, g.dense, g.neutral, hE, g.bit⟩ g.real hL b i
  obtain ⟨n₀, s0⟩ := E.size
  obtain ⟨N, s1⟩ := E.many K
  obtain ⟨n₁, s2⟩ := common (ι := Fin N) (Q := fun m n j => ∀ d, (d.fresh = false ∧ blockEntry c b (p.finite j z.1) (p.scale j) z.2 i = some d) →
      ∀ t, d.targetAt (p.finite j z.1).2.1 m = some t → t ∈ d.disk.boundary → Wide (p.scale j / ((n : ℝ) + 1)) d.originalRim d.disk.boundary t)
    (fun r n n' j h0 h1 h2 d hd t ht hb => (h2 d hd t ht hb).mono (scale_le h0.le h1)) g.good.scale fun m => E.wide m
  -- the callers below the entry
  have hF : ∀ q : {q // q ∈ a.inits}, ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
      cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i = some d → q.1 ≠ [] → H21.Same F (p.finite j z.1) q.1 d := fun q => by
    by_cases hq : q.1 = []
    · exact ⟨∅, .of_forall fun j d _ h => absurd hq h⟩
    · obtain ⟨F, hF⟩ := hsame (some b) i q.1 hq
      exact ⟨F, hF.mono fun j hj d hd _ => hj d hd⟩
  obtain ⟨F, s3⟩ := P1665.finite_union (Q := fun (q : {q // q ∈ a.inits}) F j => ∀ d,
      cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i = some d → q.1 ≠ [] → H21.Same F (p.finite j z.1) q.1 d)
    (fun r F F' j h h1 d hd hq => (h1 d hd hq).mono h) hF
  obtain ⟨n₂, s4⟩ := common (ι := F × Fin N) (Q := fun r n j => ∀ c, finiteCaller (p.finite j z.1) r.1.1 = some c →
      c.fresh = false → ∀ t, c.targetAt (p.finite j z.1).2.1 r.2 = some t → ∀ u ∈ c.originalRim,
        |(c.originalRim.idxOf u : ℝ) - c.originalRim.idxOf t| ≤ p.scale j / ((n : ℝ) + 1) →
          u ≠ c.active ∧ (u ∈ c.disk.boundary ↔ t ∈ c.disk.boundary))
    (fun r n n' j h0 h1 h2 c hc hf t ht u hu hut => h2 c hc hf t ht u hu (hut.trans (scale_le h0.le h1))) g.good.scale
    fun r => node_apart H r.1.1 r.2
  obtain ⟨n₃, s5⟩ := P1785.entries_pass (b := b) g.good (P1785.passes g.typ g.good g.falling one_pos) g.dense g.neutral g.bit g.real i
  set C : ℝ := (n₀ : ℝ) + 1 with hC
  have hC0 : 0 < C := by positivity
  set n := max n₁ n₂
  refine ⟨N, 1 / (((n : ℝ) + 1) * C), by positivity, fun κ hκ hκ1 ρ hρ => ⟨min κ (ρ / C), lt_min hκ (by positivity), ?_⟩⟩
  filter_upwards [s0, s1, s2, s3, s4, s5, g.real, g.good.scale.eventually_gt_atTop 0] with j s0 s1 s2 s3 s4 s5 hr hP d hd hf
  have hd' : blockEntry c b (p.finite j z.1) (p.scale j) z.2 i = some d := hd
  have hsize : (d.disk.filling.1 : ℝ) ≤ C * p.scale j := (s0 d ⟨hf, hd'⟩).trans (by rw [hC]; nlinarith)
  have hsrc := (P1291.entry_inherited (g.bit j) hr hd' hf).source
  have hfull := (s5 d hd' hf).2.2
  have hD0 : (0 : ℝ) ≤ d.disk.filling.1 := Nat.cast_nonneg _
  have hκD : κ * d.disk.filling.1 ≤ p.scale j / ((n : ℝ) + 1) := by
    calc κ * d.disk.filling.1 ≤ 1 / (((n : ℝ) + 1) * C) * (C * p.scale j) := mul_le_mul hκ1 hsize hD0 (by positivity)
      _ = _ := by field_simp
  have hεD : min κ (ρ / C) * d.disk.filling.1 ≤ p.scale j / ((n : ℝ) + 1) := (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0).trans hκD
  have hw : ∀ m < N, ∀ t ∈ d.disk.boundary, d.targetAt (p.finite j z.1).2.1 m = some t →
      Wide (p.scale j / ((n : ℝ) + 1)) d.originalRim d.disk.boundary t := fun m hm t htb ht =>
    (s2 ⟨m, hm⟩ d ⟨hf, hd'⟩ t ht htb).mono (scale_le hP.le (le_max_left _ _))
  refine ⟨min_le_left _ _, ?_, ?_, fun m hm t htb ht => ?_, fun q hq c' hc' hold m hm t htb ht s hs hst => ?_⟩
  · calc min κ (ρ / C) * d.disk.filling.1 ≤ ρ / C * (C * p.scale j) := mul_le_mul (min_le_right _ _) hsize hD0 (by positivity)
      _ = _ := by field_simp
  · exact s1 d ⟨hf, hd'⟩
  · have W := hw m hm t htb ht
    have h5 := W.hi
    rw [P656.boundary_length] at h5
    refine ⟨hκD.trans W.lo, by linarith, fun s hs hst => ?_⟩
    exact hfull s (W.near s hs (le_trans hst hεD)).1 hs
  · have W := hw m hm t htb ht
    obtain ⟨k1, k2⟩ := W.near s hs (le_trans hst hεD)
    have k3 : |(d.originalRim.idxOf s : ℝ) - d.originalRim.idxOf t| ≤ p.scale j / ((n : ℝ) + 1) := by rw [k2]; exact le_trans hst hεD
    by_cases hq0 : q = []
    · subst hq0
      obtain rfl := Option.some.inj hc'
      exact ⟨ne_active hsrc hs (W.keep s k1 k3).2, iff_of_true hs htb⟩
    · obtain ⟨A, hA, -, h6⟩ := s3 ⟨q, (List.mem_inits _ _).2 hq⟩ d hd hq0 c' hc'
      obtain ⟨e1, e2⟩ := chain_pool q hc' hold
      have hcf := hold q (List.prefix_refl _) c' hc'
      refine s4 (⟨A, hA⟩, ⟨m, hm⟩) c' h6 hcf t (by rw [same_target e1 e2]; exact ht) s (by rw [e2]; exact k1) ?_
      rw [e2]; exact k3.trans (scale_le hP.le (le_max_right _ _))

end CriticalFK.P1879
#print axioms CriticalFK.P1879.Gap2_of
#check (CriticalFK.P1879.Gap2_of : CriticalFK.P1825.Gap2)
