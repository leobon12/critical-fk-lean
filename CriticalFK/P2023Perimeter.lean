import CriticalFK.P2023Entry
import CriticalFK.P1771
import CriticalFK.P1998Area
import CriticalFK.P494LimitHalf

/-! P2023: **the perimeters of all callers below twin entries** (first half of `P1998.Gap1`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2023
open S08 I01 P1153 P1159 P1163 P1696 P1694 P1624 P1294 P1771 P701 P1622 P1998
open P560 hiding subtree below
open P1691 (Slim slim side)

/-! ### Labels numbered inside of the entry -/

/-- Labels which go on are numbered. -/
def Kept (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  e.1 = false → ∀ a v, T a = .inr v → (∀ i ≤ a.length, nodeSource (T (a.take i)) = 0) → ∀ j, here (sl T a) j → onRim (e.2.2.1 j) = true

theorem place_relabel (σ : ℕ → Option ℕ) (l : ℕ → Unit ⊕ ℝ) (n : ℕ) : P1691.place (relabel σ l n) = ((σ n).map fun j => P1691.place (l j)).getD 1 := by
  unfold relabel; cases σ n <;> rfl

theorem ren_top (σ : ℕ → Option ℕ) (v : S12.PrimaryNode) : Ren σ (slim (.inr v)) (slim (.inr (relabelNode σ v))) := by
  refine ⟨rfl, rfl, rfl, rfl, fun n j h => ?_, fun n h => ?_⟩
  · change P1691.place (relabel σ v.2.2.2.2.2.2.2.1 n) = P1691.place _
    rw [place_relabel, h]; rfl
  · change (1 : ℝ) ≤ P1691.place (relabel σ v.2.2.2.2.2.2.2.1 n)
    rw [place_relabel, h]; exact le_rfl

theorem ren_id (A : Slim) : Ren some A A := ⟨rfl, rfl, rfl, rfl, fun n j h => by rw [Option.some.inj h], fun n h => by cases h⟩

theorem normal_law {e : EntryMode} {T : S12.PrimaryInput} (h : Lawful T) (hk : Kept e T) : Lawful (normalTree e T) := by
  have inr : ∀ a w, normalTree e T a = .inr w → ∃ v, T a = .inr v := fun a w hw => by
    cases hT : T a with
    | inl u => unfold normalTree at hw; rw [hT] at hw; cases hw
    | inr v => exact ⟨v, rfl⟩
  have same : ∀ a, goes (sl (normalTree e T) a) ↔ goes (sl T a) := fun a => by
    unfold sl normalTree
    cases hT : T a with
    | inl u => exact Iff.rfl
    | inr v => dsimp only; split_ifs <;> exact Iff.rfl
  have key : ∀ a v, T a = .inr v → ∃ σ, Rens σ (sl T a) (sl (normalTree e T) a) (fun k => sl T (a ++ [k])) fun k => sl (normalTree e T) (a ++ [k]) := by
    intro a v hv
    by_cases hc : e.1 = false ∧ ∀ i ≤ a.length, nodeSource (T (a.take i)) = 0
    · refine ⟨transmitted e.2.2.1, ?_, ⟨P1786.transmitted_increasing _, fun j hj => ?_⟩, fun k => same _, fun k hg => ?_⟩
      · unfold sl normalTree
        rw [hv]; dsimp only; rw [ite_eq_left hc]
        exact ren_top _ v
      · exact ⟨_, (P599.transmitted_eq_some e.2.2.1 _ j).2 ⟨hk hc.1 a v hv hc.2 j hj, rfl⟩⟩
      · obtain ⟨u, hu⟩ := goes_right hg
        have hs : nodeSource (T (a ++ [k])) = 0 := by
          have h1 := hg.2
          unfold sl at h1
          rw [hu] at h1 ⊢; exact h1
        have hc' : e.1 = false ∧ ∀ i ≤ (a ++ [k]).length, nodeSource (T ((a ++ [k]).take i)) = 0 := by
          refine ⟨hc.1, fun i hi => ?_⟩
          rcases Nat.lt_or_ge a.length i with h1 | h1
          · rw [List.take_of_length_le (by simp; omega)]; exact hs
          · rw [List.take_append_of_le_length h1]; exact hc.2 i h1
        unfold sl normalTree
        rw [hu]; dsimp only; rw [ite_eq_left hc']
        exact ren_top _ u
    · refine ⟨some, ?_, ⟨fun n n' j j' h1 h2 => by cases h1; cases h2; exact Iff.rfl, fun j _ => ⟨j, rfl⟩⟩, fun k => same _, fun k hg => ?_⟩
      · have : sl (normalTree e T) a = sl T a := by
          unfold sl normalTree
          rw [hv]; dsimp only; rw [ite_eq_right hc]
        rw [this]; exact ren_id _
      · obtain ⟨u, hu⟩ := goes_right hg
        have hc' : ¬ (e.1 = false ∧ ∀ i ≤ (a ++ [k]).length, nodeSource (T ((a ++ [k]).take i)) = 0) := fun h2 => hc ⟨h2.1, fun i hi => by
          have := h2.2 i (hi.trans (by simp))
          rwa [List.take_append_of_le_length hi] at this⟩
        have : sl (normalTree e T) (a ++ [k]) = sl T (a ++ [k]) := by
          unfold sl normalTree
          rw [hu]; dsimp only; rw [ite_eq_right hc']
        rw [this]; exact ren_id _
  refine ⟨fun a w hw => ?_, fun a w hw => ?_, fun a w ha hw => ?_, fun a ha hg => ?_⟩
  · obtain ⟨v, hv⟩ := inr a w hw
    obtain ⟨σ, hσ⟩ := key a v hv
    exact hσ.ties (h.ties a v hv)
  · obtain ⟨v, hv⟩ := inr a w hw
    obtain ⟨σ, hσ⟩ := key a v hv
    exact hσ.some_kid (h.ties a v hv) (h.kid a v hv)
  · obtain ⟨v, hv⟩ := inr a w hw
    obtain ⟨σ, hσ⟩ := key a v hv
    exact hσ.even (h.ties a v hv) (h.even a v ha hv)
  · have h1 := h.area a ha ((same a).1 hg)
    obtain ⟨v, hv⟩ := goes_right ((same a).1 hg)
    obtain ⟨σ, hσ⟩ := key a v hv
    rwa [hσ.top.area]

/-! ### All entries of a cut -/

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

theorem here_label {T : S12.PrimaryInput} {a : S12.Address} {v} (hv : T a = .inr v) {j : ℕ} (hj : here (sl T a) j) :
    v.2.2.2.2.2.2.2.1 j = .inr (pl (sl T a) j) := by
  have e : pl (sl T a) j = P1691.place (v.2.2.2.2.2.2.2.1 j) := by unfold sl; rw [hv]; rfl
  unfold here at hj
  rw [e] at hj ⊢
  cases hl : v.2.2.2.2.2.2.2.1 j with
  | inl u => rw [hl] at hj; exact absurd hj (lt_irrefl _)
  | inr r => rfl

theorem kept_sub (hL : LabelFine t) {e : EntryMode} {l : S12.Address} (h : EntryOK e (subtree l t)) : Kept e (subtree l t) := fun h1 a v hv hs j hj => by
  refine h.keep h1 a v hv hs j _ (here_label hv hj) ?_ hj
  rw [sl_sub] at hj ⊢
  rw [pl_eq]; exact hL.pos _ j ((here_iff j).1 hj)

def Fit (e : EntryMode) (T : S12.PrimaryInput) : Prop := Lawful T ∧ Kept e T

theorem fit_sub (r : Run c P x m t C) (K : Known t) (hR : ∀ s, Rich (side t s)) {e : EntryMode} {l : S12.Address}
    (he : e.1 = false → ∀ j, Present t l j → onRim (e.2.2.1 j) = true) : Fit e (subtree l t) :=
  ⟨sub_law r.fine.extra.labels hR l, kept_sub r.fine.extra.labels (subtree_ok r K he)⟩

theorem fit_empty (e : EntryMode) : Fit e S12.emptyPrimary := ⟨empty_law, fun _ _ _ h => (Sum.inl_ne_inr h).elim⟩

theorem fit_sweep (r : Run c P x m t C) (K : Known t) (hR : ∀ s, Rich (side t s)) {b i} (hT : ¬ TermIndex c b i) : Fit (C.2.1 b i) (C.2.2 b i) := by
  rcases P1693.index_cases c b i hT with ⟨ss, n, hs⟩ | hs
  swap
  · rw [(P1693.entry_none r (.of_forall fun j => (hs _ _ _ (r.real j)).1) (.of_forall fun j => (hs _ _ _ (r.real j)).2)).2]
    exact fit_empty _
  set ss' := ss.filter fun s => decide (P1693.IsRank c s)
  have hs' : ∀ s ∈ ss', P1693.IsRank c s := fun s hs => by simpa using (List.mem_filter.1 hs).2
  have hsort : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      cutEntry c x P m b i = (P1693.sorted c x P m ss')[n]?.join ∧ cutSign c x P m b i = none := fun x P m hR => by
    have h1 := hs x P m hR
    rw [P1693.flatMap_ranks] at h1
    exact h1
  by_cases hne : ss' = []
  · rw [(P1693.entry_none r (.of_forall fun j => by
      rw [(hsort _ _ _ (r.real j)).1, hne, P1693.sorted, List.flatMap_nil, List.mergeSort_nil]; rfl) (.of_forall fun j => (hsort _ _ _ (r.real j)).2)).2]
    exact fit_empty _
  · obtain ⟨κ, l, hκ, hl⟩ := P1693.ranks_long r hs' hne n
    obtain ⟨h1, h2⟩ := P1693.entry_at r ((P1693.rank_ev r hs' hκ hl).mono fun j hj => by rw [(hsort _ _ _ (r.real j)).1, hj]; rfl)
      (.of_forall fun j => (hsort _ _ _ (r.real j)).2)
    rw [h2]
    exact fit_sub r K hR (mode_ok h1)

theorem fit_entry (r : Run c P x m t C) (K : Known t) (hv : ∀ a, Level (seen (t a))) (hR : ∀ s, Rich (side t s)) (b ι) : Fit (C.2.1 b ι) (C.2.2 b ι) := by
  by_cases hb : TermIndex c b ι
  swap
  · exact fit_sweep r K hR hb
  obtain ⟨i, e, s, hreq, hread⟩ := read_both (r.real 0) hb
  have hn : e ∈ names c := P1578.names_of (List.mem_of_getElem? hreq) rfl .refl
  obtain ⟨a, v, h1, h2, -⟩ := common r r hn
  have Q : Ctx c P x m t C i e s a v := ⟨r, K.proper, hreq, h1, h2⟩
  by_cases hf : s = .start ∧ sourceOf (t a) ≠ 0
  · obtain ⟨q1, q2⟩ := fresh_entry Q (fun x P m => (hread x P m).1) (fun x P m => (hread x P m).2) hf.1 hf.2
    rw [q1, q2]
    exact fit_sub r K hR fun h => absurd h (by simp)
  obtain ⟨θ, S⟩ := site_of Q hb (fun x P m => (hread x P m).1) hf
  have ok := site_ok S K (hv a) (fun x P m => (hread x P m).2)
  refine ⟨site_law S K (hv a) hR, fun h1 l u hu hs j hj => ?_⟩
  cases l with
  | nil =>
    rw [S.mode (fun x P m => (hread x P m).2) hu]
    change onRim (u.2.2.2.2.2.2.2.1 j) = true
    rw [here_label hu hj]
    exact decide_eq_true hj
  | cons r' l =>
    refine ok.keep h1 _ u hu hs j _ (here_label hu hj) ?_ hj
    have e1 : sl (C.2.2 b ι) (r' :: l) = slim (t (below (P873.child a (Nat.nth (After c P x m e s a) r')) l)) := by
      have := congrFun (kids S r') l
      have h2 : sl (subtree [r'] (C.2.2 b ι)) l = sl (subtree (P873.child a (Nat.nth (After c P x m e s a) r')) t) l := congrArg slim this
      rwa [sl_sub, sl_sub, show below [r'] l = r' :: l by simp [below]] at h2
    rw [e1] at hj ⊢
    rw [pl_eq]; exact r.fine.extra.labels.pos _ j ((here_iff j).1 hj)

end

/-- **One surface**: the trees of all entries of all good charts are lawful. -/
theorem lawful_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hb : IsSurfaceBlocks κ x T F L) {c : FiniteChartCode} (hc : c.Separable) :
    ∀ᵐ s ∂allChartMeasure x.primary c, ∀ (b : Fin c.blocks) (i : ℕ), Lawful (trees L c b s i) := by
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  have hR : ∀ᵐ z ∂limitChartMeasure x.primary c bound, (Known (x.primary.limit z.1).tree ∧ ∀ a, Level (seen ((x.primary.limit z.1).tree a))) ∧
      ∀ s, Rich (side (x.primary.limit z.1).tree s) :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae ((known_ae h1 h3 hp).and (rich_ae h1 h3 hp)))
  filter_upwards [P1469.whole_ae h1 h3 hp hc hg hB bound, (ae_allCharts x.primary c _).1 (P1772.cut_limit h1 h3 hb hc) bound, hR, ae_restrict_mem hS]
    with z a1 a2 a3 hz b i
  obtain ⟨w, hw⟩ := a1 hz
  obtain ⟨N, -, r⟩ := P1772.late_run (hw.strong hg X.scale) a2
  have := fit_entry r a3.1.1 a3.1.2 a3.2 (some b) i
  exact normal_law this.1 this.2

/-! ### Twins -/

theorem alike_of {q q' : Unit ⊕ S12.PrimaryNode} (h : q'.map id nodeNames = q.map id nodeNames) : Alike (slim q) (slim q') := by
  cases q with
  | inl u => cases q' with
    | inl u' => exact ⟨rfl, rfl, fun _ => rfl⟩
    | inr v' => cases h
  | inr v => cases q' with
    | inl u' => cases h
    | inr v' =>
      have h : nodeNames v' = nodeNames v := Sum.inr.inj h
      have h1 : v'.2.2.2.1 = v.2.2.2.1 := show (nodeNames v').2.2.2.1 = (nodeNames v).2.2.2.1 by rw [h]
      have h2 : v'.2.2.2.2.2.2.2.1 = v.2.2.2.2.2.2.2.1 := show (nodeNames v').2.2.2.2.2.2.2.1 = (nodeNames v).2.2.2.2.2.2.2.1 by rw [h]
      exact ⟨rfl, h1, fun j => congrArg (fun l : ℕ → Unit ⊕ ℝ => P1691.place (l j)) h2⟩

theorem area_proper (h1 : CriticalFK.S48.TreeExists) : Proper cdfA := by
  obtain ⟨Ω, _, _, T, hT, -⟩ := h1
  have := P660.unit_prob hT
  have : IsProbabilityMeasure areaLaw := (Measure.isProbabilityMeasure_map_iff P483.measurable_totalArea.aemeasurable).2 inferInstance
  refine proper_of areaLaw ?_
  unfold areaLaw
  rw [Measure.map_apply P483.measurable_totalArea measurableSet_Iic]
  have := ae_iff.1 P494.unit_pos
  simp only [not_lt] at this; exact this

/-- **Two lawful trees with the same names, and areas in the ratio t².** -/
theorem twin_trees {T T' : S12.PrimaryInput} (h : Lawful T) (h' : Lawful T') (hF : Proper cdfA) {t : ℝ} (ht : 0 < t)
    (hn : ∀ a, (T' a).map id nodeNames = (T a).map id nodeNames) (ha : ∀ a, nodeArea (T' a) = nodeArea (T a) / ENNReal.ofReal (t ^ 2)) (a : S12.Address) :
    nodePerimeter (T' a) = nodePerimeter (T a) / t := by
  have al : ∀ a, Alike (sl T a) (sl T' a) := fun a => alike_of (hn a)
  have ar_eq : ∀ q : Unit ⊕ S12.PrimaryNode, ar (slim q) = nodeArea q := fun q => by cases q <;> rfl
  have low : ∀ a, a ≠ [] → ∀ v v', T a = .inr v → T' a = .inr v' → pr (sl T' a) = pr (sl T a) / t := fun a ha' v v' hv hv' =>
    even_unit hF (h.ties a v hv) (h'.ties a v' hv') (al a) (fun k => al _) (h.even a v ha' hv) (h'.even a v' ha' hv') (fun k => h.area _ (by simp)) ht
      fun k => by unfold sl; rw [ar_eq, ar_eq]; exact ha _
  rw [← pr_eq, ← pr_eq]
  change pr (sl T' a) = pr (sl T a) / t
  cases hv : T a with
  | inl u =>
    have h1 := hn a
    rw [hv] at h1
    cases hv' : T' a with
    | inr v' => rw [hv'] at h1; cases h1
    | inl u' => unfold sl; rw [hv, hv']; change (0 : ℝ) = 0 / t; rw [zero_div]
  | inr v =>
    have h1 := hn a
    rw [hv] at h1
    cases hv' : T' a with
    | inl u' => rw [hv'] at h1; cases h1
    | inr v' =>
      by_cases h0 : a = []
      swap
      · exact low a h0 v v' hv hv'
      -- the root, from a child which keeps labels
      obtain ⟨k, k1, k2⟩ := h.kid a v hv
      obtain ⟨u, hu⟩ := goes_right k1
      obtain ⟨u', hu'⟩ := goes_right ((al _).goes.2 k1)
      have r := ratio_eq (h.ties a v hv) (h'.ties a v' hv') (al a) (fun k => al (a ++ [k])) k1 k2
      rw [low (a ++ [k]) (by simp) u u' hu hu'] at r
      have p := (h.ties a v hv).kid k k1
      have : pr (sl T (a ++ [k])) * (pr (sl T a) / t) = pr (sl T (a ++ [k])) * pr (sl T' a) := by rw [← r]; ring
      exact (mul_left_cancel₀ p.ne' this).symm

/-- **First half of `P1998.Gap1`.** -/
theorem perimeters_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (hW : CriticalFK.S43.WholePlane) (hM : CriticalFK.S43.WholePlaneMobius) : OnTwins TwinPerimeters := by
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht ht' z a K U ha hK hKU A _ μ q hμ hq q1 q2 hf
  have hA := areas_of h1 h3 hT h9 hW hM κ κ' Ω Ω' x y T T' F F' L N t hx hy ht ht' z a K U ha hK hKU A μ q hμ hq q1 q2 hf
  have hO : OnSurfaces fun {Ω} _ (_ : RawSurfaceData Ω) L c b s => ∀ i : ℕ, Lawful (trees L c b s i) := fun κ Ω _ x T F L hb c hc _ =>
    lawful_ae h1 h3 hb hc
  filter_upwards [hA, P1624.along hO hx hq.fst q1, P1624.along hO hy hq.snd q2] with i ea ex ey e e' hp hn k l
  have g := ea e e' hp hn
  obtain ⟨⟨hc, hr, -⟩, ⟨hc', hr', -⟩, -, hg, hg', -⟩ := hp
  exact twin_trees (ex e.1 hc hr hg.1 e.2 k) (ey e'.1 hc' hr' hg'.1 e'.2 k) (area_proper h1) ht (hn.2 k) (g k) l

end CriticalFK.P2023
#print axioms CriticalFK.P2023.perimeters_of
