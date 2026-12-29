import CriticalFK.P1710Cells
import CriticalFK.P1700Plan

/-! P1710, second part: the closure of the pairs (skeleton point, same skeleton point of the other picture) is the graph of a homeomorphism of
the closed disc. This proves `P1700.Gap1` (`SoftPictures`). -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P1710
open P1700

variable {O : List ℕ → Type} [∀ a, TopologicalSpace (O a)] {C : Code O} {P P' : Picture O}

/-- Closure of the pairs of corresponding skeleton points. -/
def rel (P P' : Picture O) : Set (ℂ × ℂ) := closure (range fun x => (sk P x, sk P' x))

omit [∀ a, TopologicalSpace (O a)] in
theorem rel_swap {p p' : ℂ} (h : (p, p') ∈ rel P P') : (p', p) ∈ rel P' P := by
  refine map_mem_closure (f := Prod.swap) (x := (p, p')) continuous_swap h ?_
  rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩

theorem rel_sub (h : Follows P C) (h' : Follows P' C) : rel P P' ⊆ D ×ˢ D :=
  closure_minimal (range_subset_iff.2 fun x => ⟨cell_sub h _ (sk_mem h x), cell_sub h' _ (sk_mem h' x)⟩)
    (isClosed_closedBall.prod isClosed_closedBall)

theorem rel_compact (h : Follows P C) (h' : Follows P' C) : IsCompact (rel P P') :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure (rel_sub h h')

theorem rel_onto (h : Follows P C) (h' : Follows P' C) {p : ℂ} (hp : p ∈ D) : ∃ p', (p, p') ∈ rel P P' := by
  have h1 : p ∈ cell P [] := ⟨p, hp, rfl⟩
  have h2 : closure (sk P '' {x | [] <+: x.1}) ⊆ Prod.fst '' rel P P' := by
    refine closure_minimal ?_ ((rel_compact h h').image continuous_fst).isClosed
    rintro _ ⟨x, -, rfl⟩
    exact ⟨_, subset_closure ⟨x, rfl⟩, rfl⟩
  obtain ⟨⟨q, p'⟩, hq, rfl⟩ := h2 (dense_cell h [] h1)
  exact ⟨p', hq⟩

/-- Where a path leaves a set of addresses. -/
theorem exit_from (F : Set (List ℕ)) : ∀ (r c : List ℕ), c ∈ F → c ++ r ∉ F → ∃ b i, b ∈ F ∧ b ++ [i] ∉ F ∧ b ++ [i] <+: c ++ r
  | [], c, hc, h => absurd hc (by simpa using h)
  | i :: r, c, hc, h => by
    by_cases h1 : c ++ [i] ∈ F
    · obtain ⟨b, j, h2, h3, h4⟩ := exit_from F r (c ++ [i]) h1 (by simpa using h)
      exact ⟨b, j, h2, h3, by simpa using h4⟩
    · exact ⟨c, i, hc, h1, ⟨r, by simp⟩⟩

theorem diam_small (h : Follows P C) {ι : Type} {l : Filter ι} {b : ι → List ℕ} (hb : Tendsto b l cofinite) :
    Tendsto (fun x => diam (cell P (b x))) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun e he => .of_forall fun x => he.trans_le diam_nonneg, fun e he => ?_⟩
  filter_upwards [hb (h.mesh e he).compl_mem_cofinite] with x hx
  exact not_le.1 hx

/-- **A pair of the closure** is a pair of the skeletons of a given finite set of addresses or lies in the cells of an address just outside. -/
theorem rel_cases [∀ a, CompactSpace (O a)] (h : Follows P C) (h' : Follows P' C) {F : Set (List ℕ)} (hF : F.Finite) (h0 : [] ∈ F)
    {p p' : ℂ} (hp : (p, p') ∈ rel P P') : (∃ x : Σ a, O a, x.1 ∈ F ∧ p = sk P x ∧ p' = sk P' x) ∨
      ∃ b i, b ∈ F ∧ b ++ [i] ∉ F ∧ p ∈ cell P (b ++ [i]) ∧ p' ∈ cell P' (b ++ [i]) := by
  let f : (Σ a, O a) → ℂ × ℂ := fun x => (sk P x, sk P' x)
  -- the pairs with address in `F` form a compact set
  have hK : IsClosed (⋃ a ∈ F, range fun u : O a => f ⟨a, u⟩) :=
    (hF.isCompact_biUnion fun a _ => isCompact_range ((sk_cont h a).prodMk (sk_cont h' a))).isClosed
  have case1 : ∀ (U : Ultrafilter (Σ a, O a)) (g : (Σ a, O a) → Σ a, O a), Tendsto (f ∘ g) U (𝓝 (p, p')) → (∀ᶠ x in U, (g x).1 ∈ F) →
      ∃ x : Σ a, O a, x.1 ∈ F ∧ p = sk P x ∧ p' = sk P' x := by
    intro U g hg hU
    have := hK.mem_of_tendsto hg (hU.mono fun x hx => mem_iUnion₂.2 ⟨(g x).1, hx, (g x).2, rfl⟩)
    obtain ⟨a, ha, u, hu⟩ := mem_iUnion₂.1 this
    exact ⟨⟨a, u⟩, ha, (congrArg Prod.fst hu).symm, (congrArg Prod.snd hu).symm⟩
  have hne : (comap f (𝓝 (p, p'))).NeBot := by
    refine comap_neBot_iff.2 fun t ht => ?_
    obtain ⟨_, h1, x, rfl⟩ := mem_closure_iff_nhds.1 hp t ht
    exact ⟨x, h1⟩
  let U := Ultrafilter.of (comap f (𝓝 (p, p')))
  have hU : Tendsto f U (𝓝 (p, p')) := tendsto_comap.mono_left (Ultrafilter.of_le _)
  rcases U.eventually_or.1 (.of_forall fun x => em (x.1 ∈ F)) with h1 | h1
  · exact .inl (case1 U id hU h1)
  have h2 : ∀ x : Σ a, O a, ∃ (b : List ℕ) (i : ℕ), x.1 ∉ F → b ∈ F ∧ b ++ [i] ∉ F ∧ b ++ [i] <+: x.1 := fun x => by
    by_cases hx : x.1 ∈ F
    · exact ⟨[], 0, fun h => absurd hx h⟩
    · obtain ⟨b, i, h3⟩ := exit_from F x.1 [] h0 (by simpa using hx)
      exact ⟨b, i, fun _ => by simpa using h3⟩
  choose b i hb using h2
  have hm : ∀ᶠ x in U, sk P x ∈ cell P (b x ++ [i x]) ∧ sk P' x ∈ cell P' (b x ++ [i x]) :=
    h1.mono fun x hx => ⟨cell_mono h (hb x hx).2.2 (sk_mem h x), cell_mono h' (hb x hx).2.2 (sk_mem h' x)⟩
  rcases (U.map fun x => b x ++ [i x]).le_cofinite_or_eq_pure with h3 | ⟨a, h3⟩
  · -- the cells shrink: replace the points by rim points
    left
    let g : (Σ a, O a) → Σ a, O a := fun x => ⟨b x, C.gate (b x) (i x) 0⟩
    have h4 : Tendsto (fun x => b x ++ [i x]) U cofinite := h3
    refine case1 U g ?_ (h1.mono fun x hx => (hb x hx).1)
    have near : ∀ {Q : Picture O} (_ : Follows Q C) {q : ℂ}, Tendsto (sk Q) U (𝓝 q) → (∀ᶠ x in U, sk Q x ∈ cell Q (b x ++ [i x])) →
        Tendsto (sk Q ∘ g) U (𝓝 q) := by
      intro Q hQ q hq hc
      refine hq.congr_dist (squeeze_zero' (.of_forall fun x => dist_nonneg) (hc.mono fun x hx => ?_) (diam_small hQ h4))
      refine dist_le_diam_of_mem (cell_compact hQ _).isBounded hx ?_
      change sk Q ⟨b x, C.gate (b x) (i x) 0⟩ ∈ _
      rw [← sk_glue hQ]
      exact sk_mem hQ ⟨b x ++ [i x], _⟩
    exact (near h ((continuous_fst.tendsto _).comp hU) (hm.mono fun x hx => hx.1)).prodMk_nhds
      (near h' ((continuous_snd.tendsto _).comp hU) (hm.mono fun x hx => hx.2))
  · right
    have h4 : ∀ᶠ x in U, b x ++ [i x] = a := by
      have : ({a} : Set (List ℕ)) ∈ U.map fun x => b x ++ [i x] := by rw [h3]; exact mem_singleton a
      exact this
    obtain ⟨x, hx, hx'⟩ := (h1.and h4).exists
    refine ⟨b x, i x, (hb x hx).1, (hb x hx).2.1, ?_⟩
    rw [hx']
    have := ((cell_compact h a).isClosed.prod (cell_compact h' a).isClosed).mem_of_tendsto hU
      ((hm.and h4).mono fun y hy => by rw [← hy.2]; exact hy.1)
    exact this

/-- **The closure is a graph.** -/
theorem rel_unique [∀ a, CompactSpace (O a)] (h : Follows P C) (h' : Follows P' C) {p p' q' : ℂ} (hp : (p, p') ∈ rel P P')
    (hq : (p, q') ∈ rel P P') : p' = q' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  -- addresses of big cells, with all prefixes
  let M : Set (List ℕ) := insert [] {a | ε / 2 ≤ diam (cell P' a)}
  let F : Set (List ℕ) := ⋃ e ∈ M, {a | a <+: e}
  have hF : F.Finite := ((h'.mesh (ε / 2) (by positivity)).insert []).biUnion fun e _ =>
    (List.finite_toSet e.inits).subset fun a ha => (List.mem_inits a e).2 ha
  have h0 : [] ∈ F := mem_iUnion₂.2 ⟨[], mem_insert _ _, List.prefix_rfl⟩
  have hpre : ∀ a b, b <+: a → a ∈ F → b ∈ F := fun a b hb ha => by
    obtain ⟨e, he, h1⟩ := mem_iUnion₂.1 ha
    exact mem_iUnion₂.2 ⟨e, he, hb.trans h1⟩
  have hd : ∀ a, a ∉ F → ∀ {x y : ℂ}, x ∈ cell P' a → y ∈ cell P' a → dist x y ≤ ε / 2 := fun a ha x y hx hy => by
    refine (dist_le_diam_of_mem (cell_compact h' a).isBounded hx hy).trans (le_of_lt (not_le.1 fun h1 => ha ?_))
    exact mem_iUnion₂.2 ⟨a, mem_insert_of_mem _ h1, List.prefix_rfl⟩
  -- a pair of `F` against a pair of cells
  have mixed : ∀ {x : Σ a, O a} {b : List ℕ} {r : ℂ}, x.1 ∈ F → b ∉ F → sk P x ∈ cell P b → r ∈ cell P' b → dist (sk P' x) r ≤ ε / 2 := by
    intro x b r hx hb h1 h2
    obtain ⟨t, ht⟩ := meet_skel h (fun h3 => hb (hpre _ _ h3 hx)) h1
    have h3 : sk P' x = sk P' ⟨b, C.rim b t⟩ := transfer h h' ht
    rw [h3]
    exact hd b hb (sk_mem h' ⟨b, _⟩) h2
  rcases rel_cases h h' hF h0 hp with ⟨x, hx, rfl, rfl⟩ | ⟨a, i, ha, ha', h1, h2⟩
  · rcases rel_cases h h' hF h0 hq with ⟨y, hy, h3, rfl⟩ | ⟨b, j, hb, hb', h3, h4⟩
    · rw [transfer h h' h3, dist_self]; exact hε.le
    · exact (mixed hx hb' h3 h4).trans (by linarith)
  · rcases rel_cases h h' hF h0 hq with ⟨y, hy, rfl, rfl⟩ | ⟨b, j, hb, hb', h3, h4⟩
    · rw [dist_comm]; exact (mixed hy ha' h1 h2).trans (by linarith)
    · by_cases hab : a ++ [i] = b ++ [j]
      · exact (hd _ hb' (hab ▸ h2) h4).trans (by linarith)
      · have no : ∀ {c d : List ℕ} {k l : ℕ}, d ∈ F → c ++ [k] ∉ F → c ++ [k] ≠ d ++ [l] → ¬ c ++ [k] <+: d ++ [l] := by
          intro c d k l hdF hc hne hp
          rcases List.prefix_concat_iff.1 hp with h5 | h5
          · exact hne h5
          · exact hc (hpre _ _ h5 hdF)
        have n1 := no hb ha' hab
        have n2 := no ha hb' (Ne.symm hab)
        obtain ⟨t, ht⟩ := meet_cell h n2 n1 h1 h3
        obtain ⟨s, hs⟩ := meet_cell h n1 n2 h3 h1
        have h5 : sk P' ⟨a ++ [i], C.rim _ s⟩ = sk P' ⟨b ++ [j], C.rim _ t⟩ := transfer h h' (hs.symm.trans ht)
        have h6 := hd _ ha' h2 (sk_mem h' ⟨a ++ [i], C.rim _ s⟩)
        have h7 := hd _ hb' (sk_mem h' ⟨b ++ [j], C.rim _ t⟩) h4
        have h8 := dist_triangle p' (sk P' ⟨a ++ [i], C.rim _ s⟩) q'
        rw [h5] at h6 h8
        linarith

/-- The homeomorphism whose graph is the closure. -/
theorem exists_homeo [∀ a, CompactSpace (O a)] (h : Follows P C) (h' : Follows P' C) :
    ∃ G : S07.ClosedDisk ≃ₜ S07.ClosedDisk, ∀ w, (w.1, (G w).1) ∈ rel P P' := by
  have : CompactSpace (rel P P') := isCompact_iff_compactSpace.1 (rel_compact h h')
  let f : rel P P' → S07.ClosedDisk := fun r => ⟨r.1.1, (rel_sub h h' r.2).1⟩
  let g : rel P P' → S07.ClosedDisk := fun r => ⟨r.1.2, (rel_sub h h' r.2).2⟩
  have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hg : Continuous g := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have bf : Function.Bijective f := by
    refine ⟨?_, fun w => ?_⟩
    · rintro ⟨⟨p, p'⟩, hp⟩ ⟨⟨q, q'⟩, hq⟩ e
      obtain rfl : p = q := congrArg Subtype.val e
      obtain rfl := rel_unique h h' hp hq
      rfl
    · obtain ⟨p', hp⟩ := rel_onto h h' w.2
      exact ⟨⟨(w.1, p'), hp⟩, rfl⟩
  have bg : Function.Bijective g := by
    refine ⟨?_, fun w => ?_⟩
    · rintro ⟨⟨p, p'⟩, hp⟩ ⟨⟨q, q'⟩, hq⟩ e
      obtain rfl : p' = q' := congrArg Subtype.val e
      obtain rfl := rel_unique h' h (rel_swap hp) (rel_swap hq)
      rfl
    · obtain ⟨p, hp⟩ := rel_onto h' h w.2
      exact ⟨⟨(p, w.1), rel_swap hp⟩, rfl⟩
  let ef := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bf) hf
  let eg := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bg) hg
  refine ⟨ef.symm.trans eg, fun w => ?_⟩
  have h1 : (f (ef.symm w)).1 = w.1 := congrArg Subtype.val (ef.apply_symm_apply w)
  have h2 : (w.1, ((ef.symm.trans eg) w).1) = (ef.symm w).1 := Prod.ext h1.symm rfl
  rw [h2]
  exact (ef.symm w).2

/-- A continuous map which follows the skeleton maps cells into cells. -/
theorem cell_to_cell (h : Follows P C) (h' : Follows P' C) (G : S07.ClosedDisk ≃ₜ S07.ClosedDisk)
    (hG : ∀ x (w : S07.ClosedDisk), w.1 = sk P x → (G w).1 = sk P' x) (a : List ℕ) (w : S07.ClosedDisk) (hw : w.1 ∈ cell P a) :
    (G w).1 ∈ cell P' a := by
  have h1 : w ∈ closure ((↑) ⁻¹' (sk P '' {x | a <+: x.1}) : Set S07.ClosedDisk) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage, Subtype.image_preimage_coe, inter_eq_right.2]
    · exact dense_cell h a hw
    · rintro _ ⟨x, -, rfl⟩; exact cell_sub h _ (sk_mem h x)
  refine closure_minimal (t := {w : S07.ClosedDisk | (G w).1 ∈ cell P' a}) ?_
    ((cell_compact h' a).isClosed.preimage (continuous_subtype_val.comp G.continuous)) h1
  rintro v ⟨x, hx, e⟩
  change (G v).1 ∈ cell P' a
  rw [hG x v e.symm]
  exact cell_mono h' hx (sk_mem h' x)

/-- **`SoftPictures`**: two pictures of one code differ by a homeomorphism of the closed disc. -/
theorem Gap1_of : CriticalFK.P1700.Gap1 := by
  intro O _ _ C P P' h h'
  obtain ⟨G, hG⟩ := exists_homeo h h'
  have h1 : ∀ x (w : S07.ClosedDisk), w.1 = sk P x → (G w).1 = sk P' x := fun x w hw =>
    rel_unique h h' (hG w) (by rw [hw]; exact subset_closure ⟨x, rfl⟩)
  have h2 : ∀ x (w : S07.ClosedDisk), w.1 = sk P' x → (G.symm w).1 = sk P x := fun x w hw => by
    have h3 := rel_swap (hG (G.symm w))
    rw [G.apply_symm_apply] at h3
    exact rel_unique h' h h3 (by rw [hw]; exact subset_closure ⟨x, rfl⟩)
  refine ⟨G, fun a u w hw => h1 ⟨a, u⟩ w hw, fun a w => ⟨cell_to_cell h h' G h1 a w, fun hw => ?_⟩⟩
  have := cell_to_cell h' h G.symm h2 a (G w) hw
  rwa [G.symm_apply_apply] at this

end CriticalFK.P1710
#print axioms CriticalFK.P1710.Gap1_of
