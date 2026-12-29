import CriticalFK.P901Cut

/-! P901: `P502.Gap6`. A Jordan curve inside the drawing of a primal walk is the drawing of a
primal walk which uses each of its edges once. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P901
open I01 P502

variable {k : ℕ} {x : FiniteSample k}

theorem on_edge {w : WalkCode} (hw : w.Valid x) (hN : 0 < w.steps.length) {s : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) : ∃ i < w.steps.length, ∃ s' ∈ Ico (0:ℝ) 1,
      s = (i + s') / w.steps.length ∧ liftWalk x.1.1 w s = liftEdge x.1.1 (w.at i) s' := by
  have hN' : (0:ℝ) < w.steps.length := by exact_mod_cast hN
  have h0 : 0 ≤ s * w.steps.length := mul_nonneg hs.1 hN'.le
  have hi : ⌊s * w.steps.length⌋₊ < w.steps.length :=
    (Nat.floor_lt h0).2 (by nlinarith [hs.2])
  have h1 : 0 ≤ s * w.steps.length - ⌊s * w.steps.length⌋₊ := sub_nonneg.2 (Nat.floor_le h0)
  have h2 : s * w.steps.length - ⌊s * w.steps.length⌋₊ < 1 := by
    linarith [Nat.lt_floor_add_one (s * w.steps.length)]
  have he : s = ((⌊s * w.steps.length⌋₊ : ℝ) + (s * w.steps.length - ⌊s * w.steps.length⌋₊)) /
      w.steps.length := by
    rw [add_sub_cancel, mul_div_cancel_right₀ _ hN'.ne']
  refine ⟨_, hi, _, ⟨h1, h2⟩, he, ?_⟩
  rw [← P896.liftWalk_edge hw hi h1 h2.le, ← he]

theorem on_edge' {w : WalkCode} (hw : w.Valid x) (hN : 0 < w.steps.length) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : ∃ i < w.steps.length, ∃ s' ∈ Icc (0:ℝ) 1,
      liftWalk x.1.1 w s = liftEdge x.1.1 (w.at i) s' := by
  rcases hs.2.lt_or_eq with h | rfl
  · obtain ⟨i, hi, s', hs', -, h⟩ := on_edge hw hN ⟨hs.1, h⟩
    exact ⟨i, hi, s', Ico_subset_Icc_self hs', h⟩
  · refine ⟨w.steps.length-1, by omega, 1, by simp, ?_⟩
    rw [P898.lift_one hw, P896.at_length w hN, liftEdge_one]

theorem mid_same (c : ST1.F (ST4.size k)) {d d' : DartCode}
    (h : (dartOf k d).1 = (dartOf k d').1) : liftEdge c d (1/2) = liftEdge c d' (1/2) := by
  rcases dart_same h with h | h
  · exact liftEdge_congr c h _
  · rw [liftEdge_congr c h, P897.liftEdge_flip]
    norm_num

theorem code_fst {d d' : DartCode} (hd : d.1 < k+1) (hd' : d'.1 < k+1)
    (h : (dartOf k d).1 = (dartOf k d').1) : d.1 = d'.1 := by
  have := congrArg Fin.val h
  simpa [dartOf, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] using this

theorem Runs.start {c : ST1.F (ST4.size k)} {g : ℝ → ST1.FlagSphere (ST1.representative c).1.val}
    {d : DartCode} {a b : ℝ} (h : Runs g d a b) (hab : a < b) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    ∃ r ∈ Ico a b, liftEdge c d s = g r := by
  rcases hs.1.eq_or_lt with rfl | h0
  · exact ⟨a, ⟨le_rfl, hab⟩, h.zero⟩
  · obtain ⟨r, hr, h⟩ := h.inside s ⟨h0, hs.2⟩
    exact ⟨r, Ioo_subset_Ico_self hr, h⟩

theorem same_index {N : ℕ} {t : ℕ → ℝ} (ht : ∀ i j, i < j → j ≤ N → t i < t j) {i j : ℕ}
    (hi : i < N) (hj : j < N) {r : ℝ} (h1 : r ∈ Ico (t i) (t (i+1)))
    (h2 : r ∈ Ico (t j) (t (j+1))) : i = j := by
  have key : ∀ i j, i < N → j < N → r ∈ Ico (t i) (t (i+1)) → r ∈ Ico (t j) (t (j+1)) →
      ¬ i < j := by
    intro i j hi hj h1 h2 hij
    have : t (i+1) ≤ t j := by
      rcases Nat.lt_or_eq_of_le (show i+1 ≤ j from hij) with h | h
      · exact (ht _ _ h hj.le).le
      · rw [h]
    linarith [h1.2, h2.1]
  rcases lt_trichotomy i j with h | h | h
  · exact absurd h (key i j hi hj h1 h2)
  · exact h
  · exact absurd h (key j i hj hi h2 h1)

theorem find_index {t : ℕ → ℝ} {r : ℝ} (h0 : t 0 ≤ r) :
    ∀ n, r < t n → ∃ i < n, r ∈ Ico (t i) (t (i+1)) := by
  intro n
  induction n with
  | zero => intro h; linarith
  | succ n ih =>
    intro h
    by_cases hn : r < t n
    · obtain ⟨i, hi, h⟩ := ih hn
      exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, not_lt.1 hn, h⟩

/-- The walk which reads the directed edges of a cut curve. -/
theorem recode {g : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val}
    (hper : ∀ t, g (t+1) = g t) (hi : ∀ a, InjOn g (Ico a (a+1)))
    {N : ℕ} {D : ℕ → DartCode} {t : ℕ → ℝ} (hN : 0 < N) (htN : t N = t 0 + 1)
    (ht : ∀ i j, i < j → j ≤ N → t i < t j) (hD : ∀ i < N, Runs g (D i) (t i) (t (i+1))) :
    ∃ v : WalkCode, v.Valid x ∧ v.steps = (List.range N).map D ∧
      liftWalk x.1.1 v 0 = liftWalk x.1.1 v 1 ∧ InjOn (liftWalk x.1.1 v) (Ico 0 1) ∧
      liftWalk x.1.1 v '' Icc 0 1 = range g := by
  let v : WalkCode := ⟨D 0, (List.range N).map D⟩
  have hl : v.steps.length = N := by simp [v]
  have hat : ∀ i < N, v.at i = D i := fun i h => by
    rw [P896.at_lt v (by omega)]
    simp [v]
  have hv : v.Valid x := by
    refine ⟨(hD 0 hN).bound, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
      exact (hD i (List.mem_range.1 hi)).bound
    · dsimp only
      rw [hat 0 hN]
    · intro i hiv
      rw [hl] at hiv
      rcases Nat.lt_or_eq_of_le (show i+1 ≤ N from hiv) with h | h
      · rw [hat i hiv, hat (i+1) h]
        have h' : liftVertex x.1.1 (flipCode (D i)) = liftVertex x.1.1 (D (i+1)) := by
          rw [← liftEdge_one, ← liftEdge_zero, (hD i hiv).one, (hD (i+1) h).zero]
        exact F13.vertexPoint_injective (ST1.representative x.1.1).1.val h'
      · have := P896.at_length v (by omega)
        rw [hl] at this
        rw [h, this, show N-1 = i by omega]
  have hsub : ∀ i < N, Ico (t i) (t (i+1)) ⊆ Ico (t 0) (t 0 + 1) := fun i hiN r hr => by
    have h1 : t 0 ≤ t i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact le_rfl
      · exact (ht 0 i h hiN.le).le
    have h2 : t (i+1) ≤ t N := by
      rcases Nat.lt_or_eq_of_le (show i+1 ≤ N from hiN) with h | h
      · exact (ht _ _ h le_rfl).le
      · rw [h]
    exact ⟨h1.trans hr.1, (hr.2.trans_le h2).trans_eq htN⟩
  have hlen : 0 < v.steps.length := by omega
  have hclose : liftWalk x.1.1 v 0 = liftWalk x.1.1 v 1 := by
    rw [P898.lift_zero hv, P898.lift_one hv, P896.at_length v hlen, hl, hat 0 hN,
      hat (N-1) (by omega), ← liftEdge_one, ← liftEdge_zero, (hD 0 hN).zero,
      (hD (N-1) (by omega)).one, Nat.sub_add_cancel hN, htN, hper]
  refine ⟨v, hv, rfl, hclose, ?_, ?_⟩
  · intro s1 hs1 s2 hs2 h
    obtain ⟨i, hi1, a, ha, e1, h1⟩ := on_edge hv hlen hs1
    obtain ⟨j, hj1, b, hb, e2, h2⟩ := on_edge hv hlen hs2
    rw [hl] at hi1 hj1
    rw [hat i hi1] at h1
    rw [hat j hj1] at h2
    obtain ⟨r1, hr1, g1⟩ := (hD i hi1).start (ht _ _ (Nat.lt_succ_self i) hi1) ha
    obtain ⟨r2, hr2, g2⟩ := (hD j hj1).start (ht _ _ (Nat.lt_succ_self j) hj1) hb
    have hr : r1 = r2 := hi (t 0) (hsub i hi1 hr1) (hsub j hj1 hr2)
      (by rw [← g1, ← g2, ← h1, ← h2, h])
    subst hr
    obtain rfl := same_index ht hi1 hj1 hr1 hr2
    have hab : a = b := by
      have he : liftEdge x.1.1 (D i) a = liftEdge x.1.1 (D i) b := g1.trans g2.symm
      rcases ha.1.eq_or_lt with ha0 | ha0
      · rcases hb.1.eq_or_lt with hb0 | hb0
        · rw [← ha0, ← hb0]
        · exact (edge_inj _ hb0 hb.2 ha.1 ha.2.le he.symm).symm
      · exact edge_inj _ ha0 ha.2 hb.1 hb.2.le he
    rw [e1, e2, hab]
  · ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      have key : ∀ s ∈ Ico (0:ℝ) 1, liftWalk x.1.1 v s ∈ range g := fun s hs => by
        obtain ⟨i, hi1, a, ha, -, h1⟩ := on_edge hv hlen hs
        rw [hl] at hi1
        rw [hat i hi1] at h1
        obtain ⟨r, -, h⟩ := (hD i hi1).start (ht _ _ (Nat.lt_succ_self i) hi1) ha
        exact ⟨r, by rw [h1, h]⟩
      rcases hs.2.lt_or_eq with h | rfl
      · exact key s ⟨hs.1, h⟩
      · exact hclose ▸ key 0 (by simp)
    · rintro ⟨r0, rfl⟩
      obtain ⟨r, hr, hr0⟩ := Function.Periodic.exists_mem_Ico (f := g) (c := 1) hper
        one_pos r0 (t 0)
      rw [hr0]
      obtain ⟨i, hiN, hri⟩ := find_index hr.1 N (by rw [htN]; exact hr.2)
      obtain ⟨s, hs, h⟩ := (hD i hiN).covers r (Ico_subset_Icc_self hri)
      have hN' : (0:ℝ) < v.steps.length := by exact_mod_cast hlen
      have hiN' : (i:ℝ) + 1 ≤ v.steps.length := by rw [hl]; exact_mod_cast hiN
      refine ⟨(i + s) / v.steps.length, ⟨div_nonneg (add_nonneg (Nat.cast_nonneg i) hs.1) hN'.le,
        (div_le_one hN').2 (by linarith [hs.2])⟩, ?_⟩
      rw [P896.liftWalk_edge hv (by omega) hs.1 hs.2, hat i hiN, h]

/-- The edges of the cut are distinct and occur in every walk whose drawing contains `g`. -/
theorem count {g : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val}
    (hi : ∀ a, InjOn g (Ico a (a+1)))
    {N : ℕ} {D : ℕ → DartCode} {t : ℕ → ℝ} (htN : t N = t 0 + 1)
    (ht : ∀ i j, i < j → j ≤ N → t i < t j) (hD : ∀ i < N, Runs g (D i) (t i) (t (i+1)))
    {u : WalkCode} (hu : u.Valid x)
    (hG : ∀ r, ∃ i < u.steps.length, ∃ s ∈ Icc (0:ℝ) 1, g r = liftEdge x.1.1 (u.at i) s) :
    N ≤ u.steps.length := by
  have hhalf : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have hle : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := fun i j h hj => by
    rcases h.lt_or_eq with h | rfl
    · exact (ht i j h hj).le
    · exact le_rfl
  have hnd : ((List.range N).map fun i => (D i).1).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi1 j hj1 hij
    rw [List.mem_range] at hi1 hj1
    obtain ⟨r1, hr1, h1⟩ := (hD i hi1).inside _ hhalf
    obtain ⟨r2, hr2, h2⟩ := (hD j hj1).inside _ hhalf
    have hm := mid_same x.1.1 (d := D i) (d' := D j) (by simp only [dartOf, hij])
    have h0 : ∀ i < N, Ioo (t i) (t (i+1)) ⊆ Ico (t 0) (t 0 + 1) := fun i hiN r hr =>
      ⟨(hle 0 i (Nat.zero_le _) hiN.le).trans hr.1.le,
        (hr.2.trans_le (hle _ N hiN le_rfl)).trans_eq htN⟩
    have hr : r1 = r2 := hi (t 0) (h0 i hi1 hr1) (h0 j hj1 hr2) (by rw [← h1, ← h2, hm])
    subst hr
    exact same_index ht hi1 hj1 (Ioo_subset_Ico_self hr1) (Ioo_subset_Ico_self hr2)
  have hss : ((List.range N).map fun i => (D i).1) ⊆ u.steps.map Prod.fst := by
    intro e he
    obtain ⟨i, hi1, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hi1
    obtain ⟨r, -, h⟩ := (hD i hi1).inside _ hhalf
    obtain ⟨j, hj, s, hs, h'⟩ := hG r
    have := code_fst (hD i hi1).bound (P896.at_bound hu j)
      (edge_common _ hhalf.1 hhalf.2 hs.1 hs.2 (h.trans h'))
    change (D i).1 ∈ _
    rw [this, P896.at_lt u hj]
    exact List.mem_map_of_mem (List.getElem_mem hj)
  simpa using (hnd.subperm hss).length_le

theorem Gap6_of : CriticalFK.P502.Gap6 := by
  intro k x q u hu γ hγ hr
  obtain ⟨e, he⟩ := uniformization_homeomorph (ST1.representative x.1.1).1 x.1.2
  have hce := chartEmbedding_open q
  have hdraw : ∀ {w : WalkCode}, walkAvailable x w q → ∀ s : unitInterval,
      chartEmbedding q (walkDraw x w q s) = e (liftWalk x.1.1 w s) := fun hw s => by
    rw [walkDraw_embedded, dite_eq_left hw.2, walkPoint_eq, he]
  let G : unitInterval → ST1.FlagSphere (ST1.representative x.1.1).1.val :=
    fun s => e.symm (chartEmbedding q (γ s))
  have hGc : Continuous G := e.symm.continuous.comp (hce.continuous.comp γ.continuous)
  have hGi : ∀ {a b}, G a = G b ↔ γ a = γ b := fun {a b} =>
    e.symm.injective.eq_iff.trans hce.injective.eq_iff
  have hGu : ∀ a, ∃ s : unitInterval, G a = liftWalk x.1.1 u s := fun a => by
    obtain ⟨s, hs⟩ := hr ⟨a, rfl⟩
    exact ⟨s, by simp only [G]; rw [← hs, hdraw hu, e.symm_apply_apply]⟩
  let f : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val :=
    fun s => G (projIcc 0 1 zero_le_one s)
  have hfc : Continuous f := hGc.comp continuous_projIcc
  have hf : ∀ s (hs : s ∈ Icc (0:ℝ) 1), f s = G ⟨s, hs⟩ := fun s hs => by
    simp only [f, projIcc_of_mem _ hs]
  have hf01 : f 0 = f 1 := by
    rw [hf 0 (by simp), hf 1 (by simp)]
    exact hGi.2 hγ.1
  have hfi : InjOn f (Ico 0 1) := fun a ha b hb h => by
    rw [hf a (Ico_subset_Icc_self ha), hf b (Ico_subset_Icc_self hb)] at h
    exact congrArg Subtype.val (hγ.2 (x₁ := ⟨a, Ico_subset_Icc_self ha⟩)
      (x₂ := ⟨b, Ico_subset_Icc_self hb⟩) ⟨ha.1, ha.2⟩ ⟨hb.1, hb.2⟩ (hGi.1 h))
  let g : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val := f ∘ Int.fract
  have hg : Continuous g := hfc.continuousOn.comp_fract'' hf01
  have hper : ∀ t, g (t+1) = g t := fun t => by simp [g]
  have hfr : ∀ t : ℝ, Int.fract t ∈ Ico (0:ℝ) 1 := fun t => ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hi : ∀ a, InjOn g (Ico a (a+1)) := fun a s hs t ht h => by
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hfi (hfr s) (hfr t) h)
    have h1 : (z:ℝ) < 1 := by linarith [hs.2, ht.1]
    have h2 : (-1:ℝ) < z := by linarith [hs.1, ht.2]
    have h1' : z < 1 := by exact_mod_cast h1
    have h2' : -1 < z := by exact_mod_cast h2
    have : z = 0 := by omega
    rw [this] at hz
    push_cast at hz
    linarith
  have hgr : range g = range G := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (hf _ (Ico_subset_Icc_self (hfr t))).symm⟩
    · rintro ⟨s, rfl⟩
      rcases s.2.2.lt_or_eq with h | h
      · refine ⟨s, ?_⟩
        simp only [g, Function.comp, Int.fract_eq_self.2 ⟨s.2.1, h⟩]
        exact hf _ s.2
      · refine ⟨0, ?_⟩
        simp only [g, Function.comp, Int.fract_zero]
        rw [hf01, hf 1 (by simp)]
        exact congrArg G (Subtype.ext h.symm)
  have hlen : 0 < u.steps.length := by
    by_contra h
    have hz : u.steps.length = 0 := by omega
    have : f 0 = f (1/2) := by
      rw [hf 0 (by simp), hf (1/2) (by norm_num)]
      obtain ⟨a, ha⟩ := hGu ⟨0, by simp⟩
      obtain ⟨b, hb⟩ := hGu ⟨1/2, by norm_num⟩
      rw [ha, hb, P896.liftWalk_empty _ _ hz, P896.liftWalk_empty _ _ hz]
    have := hfi (by simp) (by norm_num) this
    norm_num at this
  have hG : ∀ r, ∃ i < u.steps.length, ∃ s ∈ Icc (0:ℝ) 1,
      g r = liftEdge x.1.1 (u.at i) s := fun r => by
    obtain ⟨a, ha⟩ := hgr.subset ⟨r, rfl⟩
    obtain ⟨s, hs⟩ := hGu a
    obtain ⟨i, hi, s', hs', h⟩ := on_edge' hu.1 hlen s.2
    exact ⟨i, hi, s', hs', by rw [← ha, hs, h]⟩
  obtain ⟨N, D, t, hN, htN, ht, hD⟩ := cut hg hper hi fun r => by
    obtain ⟨i, -, s, hs, h⟩ := hG r
    exact ⟨_, P896.at_bound hu.1 i, s, hs, h⟩
  obtain ⟨v, hv, hvs, h01, hvi, hvr⟩ := recode (x := x) hper hi hN htN ht hD
  have hpt : ∀ s : unitInterval, ∃ a, liftWalk x.1.1 v s = G a := fun s => by
    obtain ⟨a, ha⟩ := (hvr.trans hgr).subset ⟨s, s.2, rfl⟩
    exact ⟨a, ha.symm⟩
  have hav : walkAvailable x v q := by
    refine ⟨hv, (draws_iff x v q).2 ⟨(walkPoint_continuous_iff x v).2
      ((liftWalk_continuous x v hv).comp continuous_subtype_val), ?_⟩⟩
    rintro _ ⟨s, rfl⟩
    obtain ⟨a, ha⟩ := hpt s
    refine ⟨γ a, ?_⟩
    dsimp only
    rw [walkPoint_eq, he, ha]
    exact (e.apply_symm_apply _).symm
  have hdG : ∀ s a, liftWalk x.1.1 v (s : unitInterval) = G a → walkDraw x v q s = γ a :=
    fun s a h => hce.injective (by rw [hdraw hav, h]; exact e.apply_symm_apply _)
  refine ⟨v, hav, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (P898.draw_eq_iff hav hav 0 1).2 (by simpa using h01)
  · intro a ha b hb h
    exact Subtype.ext (hvi ⟨ha.1, ha.2⟩ ⟨hb.1, hb.2⟩ ((P898.draw_eq_iff hav hav a b).1 h))
  · ext z
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨a, ha⟩ := hpt s
      exact ⟨a, (hdG s a ha).symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨s, hs, h⟩ := (hvr.trans hgr).symm.subset ⟨a, rfl⟩
      exact ⟨⟨s, hs⟩, hdG ⟨s, hs⟩ a h⟩
  · rw [hvs, List.length_map, List.length_range]
    exact count hi htN ht hD hu.1 hG

#print axioms recode
#print axioms count
#print axioms Gap6_of
end CriticalFK.P901
