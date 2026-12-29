import CriticalFK.P1471Where
import CriticalFK.P1587Cells
import CriticalFK.P1587Descend

/-! P1471: the limit of the placed cells of a caller below an entry, at one sample. It is what the late callers strictly below it leave:
`⋂ n, closure (⋃ e, closure (limit cell of e))` over the addresses e with number at least n which lie below the entry from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1471
open I01 S08 P1153 P1159 P1374
open P1822 (entryAt)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- What is used of one sample, besides its rope. -/
structure Spot (p : PrimaryData Ω) (ω : Ω) : Prop where
  fine : P1587.Fine p ω
  mesh : ∀ ε : ℝ, 0 < ε → ∃ A : Finset S12.Address, ∀ a, a ∉ A → (∃ v, (p.limit ω).tree a = .inr v) →
    ∀ x ∈ (p.limit ω).cell a, ∀ y ∈ (p.limit ω).cell a, dist x y < ε
  near : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell p ω j a, ∃ w ∈ (p.limit ω).cell a, dist z w < ε

/-- An end of a window for the late part of the sequence is one for the sequence. -/
theorem end_back {N : ℕ} {H} {l v f θ} (h : End (seqData (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (p.limit ω).tree H) () l v f θ) :
    ∃ f', End p ω l v f' θ ∧ ∀ j, f' (j + N) = f j := by
  rcases h with ⟨h0, h⟩ | ⟨h0, I, c, hc, ⟨ε₀, h1, h2⟩, h3⟩
  · exact ⟨fun j => ⌊F05.peelingTime (p.scale j) * θ⌋₊, .inl ⟨h0, fun _ => rfl⟩, fun j => (h j).symm⟩
  · refine ⟨fun j => f (j - N), .inr ⟨h0, fun j => I (j - N), c, hc, ⟨ε₀, h1, fun ε hε => ?_⟩, ?_⟩, fun j => by simp⟩
    · refine (shift_ev N).1 ?_
      filter_upwards [h2 ε hε] with j hj R M
      simp only [Nat.add_sub_cancel]
      exact hj R M
    · refine (shift_ev N).1 ?_
      filter_upwards [h3] with j hj
      simpa only [Nat.add_sub_cancel] using hj

variable {c : FiniteChartCode} {m : MosaicMarks}

/-- The caller e lies strictly below the entry from some size on. -/
def Late (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (e : S12.Address) : Prop :=
  ∀ᶠ j in atTop, P1822.Under c b i a (p.finite j ω) (p.scale j) m e

/-- What a site says for the whole sequence. -/
theorem site_view (hR : Rope c p.scale (fun j => p.finite j ω) (p.limit ω).tree m) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) :
    (∀ᶠ j in atTop, entryAt c b i a (p.finite j ω) (p.scale j) m = none) ∨
      ∃ l v f θ, ∃ K : Set ℕ, (p.limit ω).tree l = .inr v ∧ End p ω l v f θ ∧ (θ : ℝ) < (life v).toReal ∧
        (∀ᶠ j in atTop, ∃ d z, entryAt c b i a (p.finite j ω) (p.scale j) m = some d ∧ requestState (p.finite j ω) l (f j) = some z ∧
          d.disk.cell = z.disk.cell) ∧
        (∀ e, Late c b i a p ω m e ↔ ∃ k ∈ K, Under (P873.child l k) e) ∧
        ∀ k, (k ∈ K → ∀ᶠ j in atTop, ∃ s ev ca, f j ≤ s ∧ (requestTrace (p.finite j ω) l)[s]? = some ev ∧ finiteCaller (p.finite j ω) l = some ca ∧
            finiteCaller (p.finite j ω) (P873.child l k) = some (detachedCaller (p.finite j ω).2.1 ca ev)) ∧
          (k ∉ K → ∀ᶠ j in atTop, ∃ s ev ca, s < f j ∧ (requestTrace (p.finite j ω) l)[s]? = some ev ∧ finiteCaller (p.finite j ω) l = some ca ∧
            finiteCaller (p.finite j ω) (P873.child l k) = some (detachedCaller (p.finite j ω).2.1 ca ev)) := by
  obtain ⟨N, hN⟩ := hR.line
  have L := hN fun j => (hR.chain.track.place _).some
  rcases stand L b i a with h | ⟨l, v, f, θ, S⟩
  · exact .inl ((shift_ev (Q := fun j => entryAt c b i a (p.finite j ω) (p.scale j) m = none) N).1 h)
  obtain ⟨f', h1, h2⟩ := end_back S.stop
  refine .inr ⟨l, v, f', θ, {k | Kept (fun j => p.finite (j + N) ω) l f k}, S.node, h1, S.early, ?_, fun e => ?_, fun k => ?_⟩
  · refine (shift_ev N).1 ?_
    filter_upwards [S.spot] with j ⟨d, z, q1, q2, _, q4⟩
    exact ⟨d, z, q1, by rw [h2]; exact q2, q4⟩
  · obtain ⟨r1, r2⟩ := S.region L.good e
    have r1 := fun h => (shift_ev (Q := fun j => P1822.Under c b i a (p.finite j ω) (p.scale j) m e) N).1 (r1 h)
    have r2 := fun h => (shift_ev (Q := fun j => ¬ P1822.Under c b i a (p.finite j ω) (p.scale j) m e) N).1 (r2 h)
    refine ⟨fun h => ?_, r1⟩
    by_contra hn
    obtain ⟨j, h3, h4⟩ := (h.and (r2 hn)).exists
    exact h4 h3
  · obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step L.good.base L.good.full S.node k
    refine ⟨fun hk => (shift_ev N).1 ?_, fun hk => (shift_ev N).1 ?_⟩
    · filter_upwards [hk I hI, hI] with j h3 ⟨ev, ca, q1, q2, q3⟩
      exact ⟨I j, ev, ca, by rw [h2]; exact h3, q1, q2, q3⟩
    · obtain ⟨h, -⟩ | ⟨-, h3⟩ := kept_or L.good S.node S.stop k hI
      · exact absurd h hk
      filter_upwards [h3, hI] with j h3 ⟨ev, ca, q1, q2, q3⟩
      exact ⟨I j, ev, ca, by rw [h2]; exact h3, q1, q2, q3⟩

theorem below_len {l e : S12.Address} : P1159.Under l (P598.below' l e) := by
  obtain ⟨s, l, rfl⟩ := P1587.side_address l
  have ho : ∀ side a, P661.sideOf (S48.sideAddress side a) = (side, a) := fun side a => by cases side <;> cases a <;> rfl
  rw [P1587.side_below, P1159.Under, ho, ho]
  exact ⟨rfl, List.prefix_append _ _⟩

/-- An address below another one is a continuation of it. -/
theorem below_of {l e : S12.Address} (h : P1159.Under l e) : ∃ u, P598.below' l u = e := by
  obtain ⟨h1, u, hu⟩ := h
  refine ⟨u, ?_⟩
  conv_lhs => rw [← P661.sideAddress_sideOf l]
  rw [P1587.side_below, hu, h1, P661.sideAddress_sideOf]

/-- What the late callers below the entry leave. -/
def late (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Set ST1.Sphere :=
  ⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Late c b i a p ω m e}, closure ((p.limit ω).cell e))

/-- The cell of the caller below the entry. -/
theorem refined_eq (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (x : PalmSample) (P : ℝ) :
    refinedCell c b x P m (.inl (i, a)) = ((entryAt c b i a x P m).map (·.disk.cell)).getD ∅ := rfl

/-- **First half**: what the late callers below leave is in the limit. -/
theorem late_subset (F : Spot p ω) (hR : Rope c p.scale (fun j => p.finite j ω) (p.limit ω).tree m) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) :
    late c b i a p ω m ⊆ spatialUpperLimit fun j => p.placement ω j '' refinedCell c b (p.finite j ω) (p.scale j) m (.inl (i, a)) := by
  intro z hz
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨A, hA⟩ := F.mesh (ε / 4) (by positivity)
  obtain ⟨n, hn⟩ := (A.finite_toSet.image (Encodable.encode (α := S12.Address))).bddAbove
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz (n + 1)) (ε / 4) (by positivity)
  obtain ⟨e, ⟨he, hs⟩, hwe⟩ := mem_iUnion₂.1 hw
  obtain ⟨y, hy, hwy⟩ := Metric.mem_closure_iff.1 hwe (ε / 4) (by positivity)
  have hnA : e ∉ A := fun h => by
    have := hn (mem_image_of_mem _ (show e ∈ (A : Set S12.Address) from h))
    omega
  have hsmall := hA e hnA (P1160.present_all F.fine.good e)
  rcases site_view hR b i a with h | ⟨l, v, f, θ, K, hv, hE, h1, h2, h3, h4⟩
  · obtain ⟨j, h1, d, d', h2, -⟩ := (h.and hs).exists
    rw [h1] at h2; cases h2
  obtain ⟨q, hq, hqe⟩ := (h3 e).1 hs
  obtain ⟨u, rfl⟩ := below_of hqe
  obtain ⟨n', hn'⟩ := P1640.name_exists (P1160.present_all F.fine.good) F.fine.requests l
  have hn' : ∀ᶠ j in atTop, mosaicCaller (p.finite j ω) n' = finiteCaller (p.finite j ω) l := hn'
  obtain ⟨j, hj, ⟨d, z', g1, g2, g3⟩, ⟨s, ev, ca, g4, g5, g6, g7⟩, g8, g9, d', g10, -⟩ :=
    ((eventually_ge_atTop k).and (h2.and (((h4 q).1 hq).and (hn'.and ((F.near _ (ε / 4) (by positivity)).and
      (F.fine.full (P598.below' (P873.child l q) u))))))).exists
  obtain ⟨r, hr⟩ := P1374.cell_nonempty d'.disk
  have g10 : finiteCaller (p.finite j ω) (P598.below' (P873.child l q) u) = some d' := g10
  have hr' : p.placement ω j r ∈ finitePrimaryCell p ω j (P598.below' (P873.child l q) u) := by
    unfold finitePrimaryCell; rw [g10]; exact mem_image_of_mem _ hr
  obtain ⟨x', hx', hd⟩ := g9 _ hr'
  refine ⟨p.placement ω j r, mem_iUnion₂.2 ⟨j, hj, ?_⟩, ?_⟩
  · have r1 := P1587.cell_below p ω j _ _ hr'
    rw [kid_cell g7] at r1
    obtain ⟨_, _, r2, r3⟩ := P1484.child_sub g8 g4 g2 g5
    beta_reduce
    rw [refined_eq, g1, Option.map_some, Option.getD_some, g3]
    exact image_mono (r2.trans r3) r1
  · have r1 := hsmall y hy x' hx'
    have r2 := dist_triangle4 z w y x'
    have r3 := dist_triangle z x' (p.placement ω j r)
    rw [dist_comm] at hd
    linarith

/-- **Second half**: limit points are left by the late callers below. -/
theorem subset_late (F : Spot p ω) (hR : Rope c p.scale (fun j => p.finite j ω) (p.limit ω).tree m) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) :
    (spatialUpperLimit fun j => p.placement ω j '' refinedCell c b (p.finite j ω) (p.scale j) m (.inl (i, a))) ⊆ late c b i a p ω m := by
  intro z hz
  refine mem_iInter.2 fun n => Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 : ∀ N : ℕ, ∃ j ≥ N, ∃ y ∈ p.placement ω j '' refinedCell c b (p.finite j ω) (p.scale j) m (.inl (i, a)), dist z y < 1 / ((N : ℝ) + 1) :=
    fun N => by
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz N) _ (Nat.one_div_pos_of_nat (n := N))
      obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
      exact ⟨j, hj, y, hy, hd⟩
  choose J hJ y hy hd using h1
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hJ' : Tendsto J V atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hV
  rcases site_view hR b i a with h | ⟨l, v, f, θ, K, hv, hE, early, h2, h3, h4⟩
  · obtain ⟨N, hN⟩ := (hJ'.eventually h).exists
    have := hy N
    rw [refined_eq, hN] at this
    obtain ⟨_, hq, -⟩ := this
    exact hq.elim
  -- one child, cut off after the stop
  have hG := P1160.node_good F.fine.good hv
  obtain ⟨n', hn'⟩ := P1640.name_exists (P1160.present_all F.fine.good) F.fine.requests l
  obtain ⟨A, hA⟩ := P1484.survivor_hit F.fine.base F.fine.flags F.fine.sweep F.fine.stop hv hn' (fun u τ h1 h2 => hG.jumps h1 h2) hE early
    (show 0 < ε / 4 by positivity) hJ' (z := y) (by
      filter_upwards [hJ'.eventually h2] with N ⟨d, w, q1, q2, q3⟩
      have := hy N
      rw [refined_eq, q1, Option.map_some, Option.getD_some, q3] at this
      exact ⟨w, q2, this⟩)
  have hkid : ∀ᶠ N in (V : Filter ℕ), ∃ i, A = P873.child l i := by
    filter_upwards [hA, hJ'.eventually (P1483.names_ev F.fine.full A)] with N ⟨_, e, c, _, h1, h2, h3, _⟩ h4
    obtain ⟨i, hi⟩ := P1483.kid_name h2 h1
    exact ⟨i, (h4 _ _ h3 hi).symm⟩
  obtain ⟨_, q, rfl⟩ := hkid.exists
  have hq : q ∈ K := by
    by_contra hq
    obtain ⟨N, ⟨s, e, ca, r1, r2, r3, r4, -⟩, ⟨s', e', ca', r1', r2', r3', r4'⟩, d, r5, r6⟩ :=
      (hA.and ((hJ'.eventually ((h4 q).2 hq)).and (hJ'.eventually (F.fine.full (P873.child l q))))).exists
    cases r3.symm.trans r3'
    have r7 : d.disk = e.child := by rw [Option.some.inj (r5.symm.trans r4), P505.detachedCaller_disk]
    have r8 : d.disk = e'.child := by rw [Option.some.inj (r5.symm.trans r4'), P505.detachedCaller_disk]
    have := step_eq r2 r2' r6 (by rw [r7]) (by rw [r8])
    omega
  -- down to a length which only late addresses have
  have hch : ∀ N, ∃ w, P1484.Hit p ω l (P873.child l q) (f (J N)) (ε / 4) (J N) (y N) →
      w ∈ finitePrimaryCell p ω (J N) (P873.child l q) ∧ dist (y N) w < ε / 4 := fun N => by
    by_cases h : P1484.Hit p ω l (P873.child l q) (f (J N)) (ε / 4) (J N) (y N)
    · obtain ⟨_, e, c, _, _, _, h3, u, hu, hd⟩ := h
      exact ⟨_, fun _ => ⟨by rw [kid_cell h3]; exact mem_image_of_mem _ hu, hd⟩⟩
    · exact ⟨y N, fun h' => absurd h' h⟩
  choose w hw using hch
  have hfin : {e : S12.Address | Encodable.encode (P598.below' (P873.child l q) e) < n}.Finite :=
    (finite_lt_nat n).preimage (Encodable.encode_injective.comp (P1587.below_injective _)).injOn
  obtain ⟨M, hM⟩ := (hfin.image List.length).bddAbove
  obtain ⟨e, he, hwe⟩ := F.fine.deep hJ' (M + 1) (P873.child l q) w (hA.mono fun N hN => (hw N hN).1) (ε / 4) (by positivity)
  have hen : n ≤ Encodable.encode (P598.below' (P873.child l q) e) := by
    by_contra h
    have := hM (mem_image_of_mem _ (show e ∈ {e : S12.Address | Encodable.encode (P598.below' (P873.child l q) e) < n} from not_le.1 h))
    omega
  obtain ⟨N, ⟨u, hu1, hu2⟩, h5, h6, h7⟩ := (hwe.and ((hJ'.eventually (F.near (P598.below' (P873.child l q) e) (ε / 4) (by positivity))).and
    (hA.and (hV ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (show (0:ℝ) < ε / 4 by positivity)))))).exists
  obtain ⟨u', hu', hd'⟩ := h5 u hu1
  refine ⟨u', mem_iUnion₂.2 ⟨_, ⟨hen, (h3 _).2 ⟨q, hq, below_len⟩⟩, subset_closure hu'⟩, ?_⟩
  linarith [dist_triangle4 z (y N) (w N) u, dist_triangle z u u', hd N, (hw N h6).2]

/-- **The limit of the placed cells.** -/
theorem cell_limit (F : Spot p ω) (hR : Rope c p.scale (fun j => p.finite j ω) (p.limit ω).tree m) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) :
    (spatialUpperLimit fun j => p.placement ω j '' refinedCell c b (p.finite j ω) (p.scale j) m (.inl (i, a))) = late c b i a p ω m :=
  (subset_late F hR b i a).antisymm (late_subset F hR b i a)

end CriticalFK.P1471
#print axioms CriticalFK.P1471.cell_limit
