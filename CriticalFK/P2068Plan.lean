import CriticalFK.P2068Sample
import CriticalFK.P2068Borel
import CriticalFK.P1995Plan

/-! P2068: PLAN for `P1995.Gap3` (the marks of the block keep a density).
Proved: the exact cuts are a Borel set (`P2068Borel`); density from uniqueness and local affineness (`P2068Density`: F by Lusin separation, D is the complement of the singular sets of the laws of F (r,·), so nothing is
chosen); all shifts of the clocks lie in one countable set (`P2068Clock`); what a good chart shows (`P2068Seen`); one pair of samples (`P2068Sample`); the assembly.
Open: clocks are read from the pieces (1), pieces of rings are arcs of a rim (2), corresponding rims have proportional lengths in W (3); and `P1996.Gap1`, `P1996.Gap3`, pieces of the plan of P1996. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2068
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

/-- **Clocks are read from the pieces, one surface, for ALL marks** (`ClockRead`; also marks at which the cut falls on a jump). If the limit of a sweep is the span of a spot (a,s,s'), its marked ends are s and s'; if the limit of a
terminal is the rest of a spot, its mark is s. Idea. Countably many addresses: almost surely `mosaicCaller` at each address is from some size on one primary caller a', or there is none (`P1376.follow`, `P873.Follows`; no size is equal to a
cutoff). Let T, T' be the limit times of the two steps (a designated jump converges or is missing, `P1374.jump_selected`). For stops which are no jumps `P1996.Gap1` gives the limits; the finite cells are monotone in the steps, so
span a' (T,T') ⊆ limit ⊆ span a' (T-ε,T'+ε) for all small ε for which the ends are no jumps, also when T is a jump. Births are dense (`P1160.Good.dense`) and an inner point of the cell of a child lies in no other child and in no cell
which is not comparable (`P1587Barrier.Barrier.disjoint`, `P1587Limit`; the same facts prove `P1996.Gap3`): so a' = a, and a child born between two different times would lie in one set only. The same with `rest`. If T ≥ T', or the caller is
missing, or T is at least the life time, the limit is empty and no span is empty. Lean: `P1996Locate`, `P1866Ends`, `P1823Defs` (`Stop`, `FollowsWindow`), `P1374*`. You may prove it from `P1996.Gap1`, `S48.TreeExists`, `S48.FanTheorem`. -/
def Gap1 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → ∀ᵐ ω ∂x.primary.law, ClockRead x ω

/-- **Pieces of rings are arcs, one surface, for ALL marks** (`ShowsArcs`). A chunk or a central request between the positions T and T' shows the arc of the rim of the caller of the exploration, from T to min T' 1, by length, from the point
where the rim was touched. Idea. The finite slices run over the bases between T and T' (`P1867Arc.RingRun.arc`, `P1867Face.Seen.face_run`, `P1867Central.Seen.central_run`: `FollowsArc` for the interval of labels, mirrored by `ends left`); this
holds for every pair T < T', not only for typical marks. By `P1848.Gap7_of`, `P1848.rest_germ` the limit is the closure of the points of the labels between; the point of the label n lies at the place `labelAt` of the rim
(`P1860.fresh_label`, `P468.label_coord`, `P1888.rim_path` for the blue root; the visit V b of the tour in `K13.Realizes` gives n = (V b).caller and a = (V b).touch); labels are dense (`P1867.full_ae`) and the rim is continuous
(`P91.label_cont`), so the closure is the image of the closed interval. Cell of the child and of the root: `K13.Realizes.tour`. Without size (cutoff ≤ 0) the child has no inner point, so `RingShown` excludes it. If T ≥ min T' 1 the slice is
empty. Files: P1867*, P1848*, P1888Rim, P1860Visit, K13Defs. Named steps: S48.TreeExists, S48.FanTheorem, and those of `P1863.ae_fair`. -/
def Gap2 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → ∀ q, K13.IsExploration q (inputLaw x) →
  ∀ᵐ ω ∂x.primary.law, ∀ᵐ D ∂q (surfaceInput x ω), ∀ h l i r t t', (mosaicRequests h)[i]? = some r → CutsRing r t t' → RingShown x ω h l i r → ∃ b n a, ShowsArcs x ω D h l i r t t' b n a

/-- **Lengths of corresponding rings, two surfaces** (`RingsMatch`). Two callers whose cells correspond under the similarity: the places of a common arc in W correspond by one function g, which is locally affine with countably many pieces.
No charts, no requests. Idea. Equal closed cells, so equal regions (Jordan domains) and equal rims. `P1897.length_moved` with O = W: the image lengths on W have the ratio t (`P1992.real_moved` for the fields; it needs only equal regions, not the whole rim
in W). The place is the length from the base divided by the total length (`P1888.rim_path`, `S04.boundaryLabel`, `P91.label_cont`), so along an arc in W the place in y is c T + d, with one c ≠ 0 and d depending on the component of the rim
in W: countably many, take the ones which contain rational places. Same direction: both charts keep the orientation, and `leftOf` agrees, since `Rings` (in `RoutesAgree`) gives equal signs for a caller which meets W, and a loop in W has
one positive caller on each side. g T is the place of the same point; N holds 0, 1 and the place of the base of the other ring. Files: P1897Chart, P1992Rim, P1992Rings, P1863Start, P1888Rim. Named steps: those of `P1992.rings_of`. -/
def Gap3 : Prop := OnLinks fun x y z a _ W _ _ _ Γ => ∀ q q', K13.IsExploration q (inputLaw x) → K13.IsExploration q' (inputLaw y) →
  ∀ᵐ r ∂Γ, ∀ᵐ D ∂q (surfaceInput x r.1.1), ∀ᵐ D' ∂q' (surfaceInput y r.2.1), ∀ b n c b' n' c', RingOf (surfaceInput x r.1.1) D b n c → RingOf (surfaceInput y r.2.1) D' b' n' c' → (b' = [] ↔ b = []) →
    core .marks (surfaceInput y r.2.1) b' = affineSphere z a ⁻¹' core .marks (surfaceInput x r.1.1) b →
      ∃ g N B, RingsMatch z a (points (seen z a W)) (ringPath D n c (leftOf (surfaceInput x r.1.1) b)) (ringPath D' n' c' (leftOf (surfaceInput y r.2.1) b')) g N B

/-! ### Assembly -/

/-- Almost every sample, under the law with a wall sample. -/
theorem sample_ae (hi : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {A : Ω → Prop} (h : ∀ᵐ ω ∂x.primary.law, A ω) :
    ∀ᵐ s ∂surfaceLaw .marks x, A s.1 := by
  rw [← (hi _ _ x hx .marks (by decide)).2.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- **`P1995.Gap3` from three pieces.** -/
theorem Gap3_plan (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (p1 : CriticalFK.P1996.Gap1) (p3 : CriticalFK.P1996.Gap3)
    (g1 : CriticalFK.P2068.Gap1) (g2 : CriticalFK.P2068.Gap2) (g3 : CriticalFK.P2068.Gap3) : CriticalFK.P1995.Gap3 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl h' l'
  have sf := P599.marks_sfinite
  have fin := hΓ.finite
  obtain ⟨q,hq⟩ := id ex
  obtain ⟨q',hq'⟩ := id ey
  have := hq.markov
  have := hq'.markov
  have bm := (blockMarks_finite e).coe_toFinset
  let E : Set (((((Ω × S10.WallSample) × (Ω' × S10.WallSample)) × MosaicMarks)) × Seeds) := {p | (p.1.1.1.1,p.1.2) ∈ G ∧ Exact x y z a e (p.1.1.1.1,p.1.2) p.1.1.2.1 h' l' p.2}
  have hE : MeasurableSet E := by
    have m1 : Measurable fun p : ((((Ω × S10.WallSample) × (Ω' × S10.WallSample)) × MosaicMarks)) × Seeds => ((p.1.1.1.1,p.1.2) : Ω × MosaicMarks) :=
      measurable_fst.fst.fst.fst.prodMk measurable_fst.snd
    exact (m1 hG).inter (((m1.prodMk measurable_fst.fst.snd.fst).prodMk measurable_snd) (exact_measurable hx.1 hy.1 z ha e h' l'))
  have seen : ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, (r.1.1,u) ∈ G → Seen x e (points (seen z a W)) (r.1.1,u) := by
    filter_upwards [hΓ.fst_ae (null_at hi hx.1 (seen_ae hT hF p1 hx.1 (fun c bound => (hx.2.2.2.2.2.1.2.2 c bound).1) e ((fun w => z + a * w) '' K) (points (seen z a W))))] with r h
    filter_upwards [h] with u h hu using h (hg _ hu)
  -- one list of affine functions for each pair
  have timed : ∀ᵐ r ∂Γ, ∃ B : Set (ℝ × ℝ), B.Countable ∧ (∀ c ∈ B, c.1 ≠ 0) ∧ ∀ᵐ u ∂mosaicMarkLaw, (r.1.1,u) ∈ G → ∀ i ∈ e.1.groups.getD e.2.val [], Timed x y z a e h' l' (r.1.1,u) r.2.1 B i := by
    filter_upwards [hl,seen,hΓ.fst_ae (sample_ae hi hx.1 (g1 κ Ω x hx.1)),hΓ.snd_ae (sample_ae hi hy.1 (g1 κ' Ω' y hy.1)),hΓ.fst_ae (sample_ae hi hx.1 (P703.surface_marks hx.1)),
      hΓ.snd_ae (sample_ae hi hy.1 (p3 κ' Ω' y hy.1)),hΓ.fst_ae (sample_ae hi hx.1 (g2 κ Ω x hx.1 q hq)),hΓ.snd_ae (sample_ae hi hy.1 (g2 κ' Ω' y hy.1 q' hq')),
      g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl q q' hq hq'] with r a1 a2 a3 a4 a5 a6 a7 a8 a9
    obtain ⟨D,d1,d2⟩ := (a7.and a9).exists
    obtain ⟨D',d3,d4⟩ := (a8.and d2).exists
    choose Nn Bb c1 c2 c3 c4 using ring_timed (e := e) ha d1 d3 d4 h' l'
    refine ⟨(fun σ => (t⁻¹,σ)) '' shifts (seenBy t z a (surfaceInput x r.1.1)) (surfaceInput y r.2.1) ∪ ⋃ l, ⋃ i, Bb l i,
      ((shifts_countable _ _).image _).union (countable_iUnion fun l => countable_iUnion fun i => c2 l i),?_,?_⟩
    · rintro c (⟨σ,-,rfl⟩ | hc)
      · exact inv_ne_zero ht.ne'
      · obtain ⟨l,hc⟩ := mem_iUnion.1 hc
        obtain ⟨i,hc⟩ := mem_iUnion.1 hc
        exact c3 l i c hc
    · rw [marks_ae] at a2 ⊢
      intro l
      have free : ∀ᵐ s ∂seedsLaw, ∀ (i : ℕ) (c : ℚ × ℚ × ℕ), c.1 < c.2.1 → mosaicTime (s,l) (.mark c.1 c.2.1 c.2.2) ∉ Nn l i :=
        ae_all_iff.2 fun i => ae_all_iff.2 fun c => by
          by_cases h : c.1 < c.2.1
          · exact (mark_ae (c1 l i) l h c.2.2).mono fun _ hs _ => hs
          · exact .of_forall fun _ h' => absurd h' h
      filter_upwards [a2 l,free] with s b1 b2 hu i hi'
      by_cases hc : ∃ r t t', (mosaicRequests e.1.key.requests)[i]? = some r ∧ CutsRing r t t'
      · exact (c4 l i s (b1 hu) hi' (fun lo hi k h => b2 i (lo,hi,k) h) hc).mono (subset_union_of_subset_right (subset_iUnion_of_subset l (subset_iUnion _ i)) _)
      · exact (clock_timed (x := x) (p := (r.1.1,(s,l))) ht ha (show Function.Injective (surfaceInput x r.1.1).2.1.1.1.2 from a5) a1.link.routes a1.link.ends a6 a3 a4 (b1 hu) hi' fun r hr s s' h => hc ⟨r,s,s',hr,h⟩).mono subset_union_left
  -- the marks of the block
  have marks : ∀ {p : Ω × MosaicMarks} {ω' : Ω'} {B : Set (ℝ × ℝ)}, (∀ i ∈ e.1.groups.getD e.2.val [], Timed x y z a e h' l' p ω' B i) → ∀ w, Exact x y z a e p ω' h' l' w → ∀ k ∈ (blockMarks_finite e).toFinset,
      (∃ c ∈ lift B, w (4,[],k) = c.1 * p.2.1 (4,[],k) + c.2) ∧ ∀ w', Exact x y z a e p ω' h' l' w' → w (4,[],k) = w' (4,[],k) := by
    intro p ω' B H w X k hk
    obtain ⟨i,hi',r,hr,lo,hi1,hm⟩ := (blockMarks_finite e).mem_toFinset.1 hk
    obtain ⟨r',hr'⟩ : ∃ r', (mosaicRequests h')[i]? = some r' := ⟨_,List.getElem?_eq_getElem (by rw [X.form.length]; exact (List.getElem?_eq_some_iff.1 hr).1)⟩
    obtain ⟨lo',hi2,hm'⟩ := same_marks (SameRequest.symm (X.form.form i r r' hr hr').1) hm
    have hb := band (X.bands r' (List.mem_of_getElem? hr') _ hm')
    obtain ⟨u1,u2,u3,V,⟨c,c1,c2⟩,u4⟩ := H i hi' w X r' hr' lo' hi2 k hm'
    refine ⟨mem_lift c1 u3 hb ((u4 w X).trans c2),fun w' X' => ?_⟩
    have h1 : (lo' : ℝ) + ((hi2 : ℝ) - lo') * w (4,[],k) = lo' + ((hi2 : ℝ) - lo') * w' (4,[],k) := (u4 w X).trans (u4 w' X').symm
    exact mul_left_cancel₀ (sub_pos.2 (by exact_mod_cast hb : (lo' : ℝ) < hi2)).ne' (add_left_cancel h1)
  obtain ⟨J,D,hJ,hD,o1,o2⟩ := density Γ (blockMarks_finite e).toFinset hE (fun p w h => h.2.cube) (by
      filter_upwards [timed] with r ⟨B,b1,b2,b3⟩
      filter_upwards [b3] with u H w w' h1 h2 k hk
      exact (marks (H h1.1) w h1.2 k hk).2 w' h2.2) (fun _ _ => True) (by
      filter_upwards [timed] with r ⟨B,b1,b2,b3⟩
      refine ⟨lift B,lift_countable b1,lift_slope b2,?_⟩
      filter_upwards [b3] with u H _ w h1 k hk
      exact (marks (H h1.1) w h1.2 k hk).1)
  refine ⟨J,D,hJ,hD,?_,fun M hM h0 => ?_⟩
  · filter_upwards [o1] with r o1
    filter_upwards [o1] with u o1 hu _ w X
    obtain ⟨c1,c2⟩ := o1 trivial w ⟨hu,X⟩
    exact ⟨c1,fun k hk => c2 k ((blockMarks_finite e).mem_toFinset.2 hk)⟩
  · filter_upwards [hΓ.snd_ae (Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h0))] with r hr
    have hs : Measurable fun w : Seeds => ((r.2,(w,l')) : Pt Ω') := measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have := o2 _ (hs hM) (measure_eq_zero_iff_ae_notMem.2 (marks_ae.1 hr l')) r
    rwa [bm] at this

end CriticalFK.P2068
#print axioms CriticalFK.P2068.Gap3_plan
