import CriticalFK.P1839Count

/-! P1839: `P1830.Gap6`. The formula `colour` gives the blue sides along every sequence of maps which converges to a good label
(`blue_of`); almost every label is good (`fine_ae`), and `mainBlue` converges (`P1828.main_limit`). The hypotheses Gap5, Gap4 of `Gap6`
are not used: the argument stays in the chart of the marks and takes the colour from the number in the label. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1839
open I01 P704 P1830 ST3 S09 P539
open P1828 (Chosen Loops Map even between moved diam_near)

section Sequence
variable {b : ℕ → Bare} {v : Label}

/-- Loops of the maps which converge to the loop i are the chosen ones from some index on. -/
theorem is_chosen {c : ∀ j, Occurrence v.1.1.2 → Loops (pal (b j))} (hv : Fine v)
    (hc : Chosen (fun j => pal (b j)) (asSphere v) (fun j => chart (b j)) (fun j => tour (b j)) c) {i : Occurrence v.1.1.2}
    {e : ∀ j, Loops (pal (b j))} (he : Tendsto (fun j => loopOf (tour (b j) (e j))) atTop (𝓝 (occurrenceLoop i))) :
    ∀ᶠ j in atTop, e j = c j i := by
  have d0 : 0 < (occurrenceLoop i).diameter := i.val.1.property
  have hG := finite_large_occurrences v.1.1.2 ((occurrenceLoop i).diameter / 2 / 2) (by positivity)
  have h1 : ∀ᶠ j in atTop, ∀ k ∈ hG.toFinset, k ≠ i → loopOf (tour (b j) (e j)) ≠ loopOf (tour (b j) (c j k)) :=
    (Finset.eventually_all _).2 fun k _ => by
      by_cases hki : k = i
      · exact Eventually.of_forall fun _ h1 => (h1 hki).elim
      · exact (he.prodMk_nhds (hc.conv k)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
          (show (occurrenceLoop i, occurrenceLoop k) ∈ (diagonal Loop)ᶜ from fun h => hki (loop_inj hv (Eq.symm h)))) |>.mono fun j h1 _ => h1
  filter_upwards [h1, hc.large _ (half_pos d0),
    he.eventually (Metric.ball_mem_nhds _ (show 0 < (occurrenceLoop i).diameter / 4 by positivity))] with j h1 h2 h3
  have h4 := (abs_lt.1 (diam_near _ _ h3)).1
  obtain ⟨k, hk, h5⟩ := h2 (e j) (by linarith)
  by_cases hki : k = i
  · rw [h5, hki]
  · exact (h1 k (hG.mem_toFinset.2 hk) hki (by rw [h5])).elim

/-- **The formula gives the blue sides.** -/
theorem blue_of (h : Nears b v) (hv : Fine v) (i : Occurrence v.1.1.2) (e : ∀ j, P1830.Loops (b j))
    (he : Tendsto (fun j => ringAt (b j) (e j)) atTop (𝓝 (occurrenceLoop i))) :
    ∀ᶠ j in atTop, blueAt (b j) (e j) = S08.sideDomain (ringAt (b j) (e j)) (colour (v, occurrenceLoop i)) := by
  obtain ⟨c, hc⟩ := chosen h hv
  obtain ⟨m, s, top, hs, hm⟩ := main_settled h hv hc i
  suffices key : ∀ᶠ j in atTop, chart (b j) '' S03.blueSide (Map (pal (b j))) (c j i) =
      S08.sideDomain (loopOf (tour (b j) (c j i))) (colour (v, occurrenceLoop i)) by
    filter_upwards [key, is_chosen hv hc he] with j h1 h2
    have h3 : blueAt (b j) (e j) = chart (b j) '' S03.blueSide (Map (pal (b j))) (e j) := (chart_image (b j) _).symm
    rw [h3, h2]
    exact h1
  by_cases hi : i = m
  · subst hi
    have : colour (v, occurrenceLoop i) = s := by
      have := outside_main hv top hs
      cases s <;> simp_all [colour]
    rw [this]; exact hm
  obtain ⟨P, p, hP, p1, p2⟩ := hc.trace_seq m
  obtain ⟨Q, q, hQ, q1, q2⟩ := hc.trace_seq i
  obtain ⟨T, hT, hN⟩ := count hc hP hQ p1 q1 p2 q2
  have hO := outside_iff hv top hs hi hP hQ hT
  obtain ⟨t, ht⟩ := side_exists (hc.simple m) (hc.plane m) (disjoint_left.1 (hc.apart i m hi) hQ)
  obtain ⟨u, hu⟩ := side_exists (hc.simple i) (hc.plane i) (disjoint_left.1 (hc.apart m i (Ne.symm hi)) hP)
  have o1 : Q ∈ S08.sideDomain (occurrenceLoop m) false ↔ t = false := side_unique (hc.simple m) (hc.plane m) ht
  have o2 : P ∈ S08.sideDomain (occurrenceLoop i) false ↔ u = false := side_unique (hc.simple i) (hc.plane i) hu
  rw [o1, o2] at hO
  filter_upwards [hN, hm, hc.finite_plane m, hc.finite_plane i, hc.point m q2 ht, hc.point i p2 hu, hc.sides i, hc.ne (Ne.symm hi)]
    with j h1 h2 h3 h4 h5 h6 ⟨w, h7⟩ h8
  have h9 := P1828.pair_parity (P84.side_facts P70.U3_tutte_of (pal (b j)).2.1.1.1) (P1828.sides_exist (pal (b j)).2.1.1.1) h8 (p1 j) (q1 j)
  have a1 := (moved (chart (b j)) (c j m) (q j)).symm.trans ((iff_of_eq (congrArg (chart (b j) (q j) ∈ ·) h2)).trans
    (side_unique (c := s) ⟨_, rfl, (hc.tour j _).1⟩ h3 h5))
  have a2 := (moved (chart (b j)) (c j i) (p j)).symm.trans ((iff_of_eq (congrArg (chart (b j) (p j) ∈ ·) h7)).trans
    (side_unique (c := w) ⟨_, rfl, (hc.tour j _).1⟩ h4 h6))
  have a3 : Even T.card ↔ (t = s ↔ u = w) := (iff_of_eq (congrArg Even h1)).symm.trans (h9.trans (iff_congr a1 a2))
  have : colour (v, occurrenceLoop i) = w := by
    have h10 : (colour (v, occurrenceLoop i) = true) ↔ w = true := by
      unfold colour
      rw [decide_eq_true_iff, hO, a3]
      cases t <;> cases s <;> cases u <;> cases w <;> simp
    cases w
    · exact Bool.eq_false_iff.2 fun h => Bool.false_ne_true (h10.1 h)
    · exact h10.2 rfl
  rw [this]; exact h7

end Sequence

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- The label in the chart of the marks is good. -/
theorem fine_ae (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Fine (label .marks x ω) := by
  filter_upwards [good_ae hC h9 hx, sphere_ae hx (P705.good_marked hC h9),
    sphere_ae hx (P192.marked_of_sample (P705.DistinctAreas_of hC h9)), sphere_ae hx P705.no_atoms] with ω h1 ⟨hg, _, hf⟩ hA ha
  set S := (x.sphere ω).1
  set f := S16.prescribedNormalization S.2 with hfd
  set ν : Measure ST3.Sphere := (S.1.1.2 : Measure ST3.Sphere)
  obtain ⟨e, he⟩ := mapCollection_spec f S.1.2
  have hl : (label .marks x ω).1.1 = P513.normalized S := marks_state S
  have hm : (label .marks x ω).1.1.2 = mapCollection f S.1.2 := congrArg Prod.snd hl
  have h3 : ((label .marks x ω).1.1.1.2 : Measure ST3.Sphere) = ν.map f :=
    (congrArg (fun T : ST2.State × LoopCollection => (T.1.2 : Measure ST2.Sphere)) hl).trans (P49.reembeddedArea_exact _ _)
  have hpl := h1.planar
  have mass (A : Set ST3.Sphere) : ν.map f (f '' A) = ν A := by
    rw [f.measurableEmbedding.map_apply, f.injective.preimage_image]
  -- the names of the sides
  have names (i : Occurrence S.1.2) (hi : (OnePoint.infty : ST3.Sphere) ∉ ((occurrenceLoop i).map f).trace) :
      ∃ β : Bool, ∀ t, ν.map f (S08.sideDomain ((occurrenceLoop i).map f) t) = ν (S08.sideDomain (occurrenceLoop i) (xor t β)) := by
    have h4 : f.symm OnePoint.infty ∉ (occurrenceLoop i).trace := fun h => hi (by
      rw [P38.loop_map_trace]; exact ⟨_, h, f.apply_symm_apply _⟩)
    obtain ⟨t, ht⟩ := side_exists (hg.2 i).1 (hg.2 i).2.1 h4
    obtain ⟨h5, h6⟩ := P783.moved_sides (hg.2 i).1 (hg.2 i).2.1 f ht
    refine ⟨!t, fun r => ?_⟩
    cases r
    · rw [h6, mass, Bool.false_xor]
    · rw [h5, mass, Bool.true_xor, Bool.not_not]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [hm] at hpl ⊢
    rw [h3]
    intro i t
    obtain ⟨i, rfl⟩ := e.surjective i
    have h4 := hpl (e i)
    rw [he] at h4 ⊢
    obtain ⟨β, hβ⟩ := names i h4
    rw [hβ]; exact (hf i).2.1 _
  · rw [hm] at hpl ⊢
    rw [h3]
    intro i
    obtain ⟨i, rfl⟩ := e.surjective i
    have h4 := hpl (e i)
    rw [he] at h4 ⊢
    obtain ⟨β, hβ⟩ := names i h4
    rw [hβ, hβ]
    cases β
    · exact (hf i).2.2
    · exact (hf i).2.2.symm
  · rw [hm] at hpl ⊢
    rw [h3]
    intro i j t
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have h4 := hpl (e i)
    have h5 := hpl (e j)
    rw [he] at h4 h5 ⊢
    rw [he]
    obtain ⟨β, hβ⟩ := names i h4
    obtain ⟨γ, hγ⟩ := names j h5
    rw [hβ, hγ]
    intro h6
    refine congrArg (fun L : Loop => L.map f) ?_
    cases β
    · exact hA i j _ h6
    · refine hA i j (!(xor t γ)) ?_
      change ν _ = ν _
      rw [P705.sides_sum (hg.2 i).1 (hg.2 i).2.1 (hf i).1 false, P705.sides_sum (hg.2 j).1 (hg.2 j).2.1 (hf j).1 (!(xor t γ)), Bool.not_not]
      exact congrArg (1 - ·) h6
  · rw [h3]
    intro p
    have : ({p} : Set ST3.Sphere) = f '' {f.symm p} := by rw [image_singleton, f.apply_symm_apply]
    rw [this, mass]
    exact ha _

theorem blue_along (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) (hn : MarksNear x) :
    Along x fun r ω => BlueTo (fun j => bare x (r j) ω) (label .marks x ω) colour := by
  intro r hr
  obtain ⟨s, hs, h1⟩ := approach_along hx hn r hr
  refine ⟨s, hs, ?_⟩
  filter_upwards [h1, fine_ae hC h9 hx, P1828.main_limit hC h9 hx] with ω h1 h2 h3 i t ht e he
  have ht' := ht.tendsto_atTop
  exact blue_of (b := fun j => bare x ((r ∘ s) (t j)) ω) ⟨h1.area.comp ht', h1.loops.comp ht',
    h3.comp ((hr.comp hs).comp ht).tendsto_atTop⟩ h2 i e he

end Surface

/-- **`P1830.Gap6`**: the label tells the blue sides. -/
theorem Gap6_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1830.Gap6 :=
  fun _ _ _ _ _ _ hx hn => ⟨colour, colour_measurable, blue_along hC h9 hx hn⟩

end CriticalFK.P1839
#check @CriticalFK.P1839.Gap6_of
#print axioms CriticalFK.P1839.Gap6_of
