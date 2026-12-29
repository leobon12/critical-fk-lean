import CriticalFK.P1948Window
import CriticalFK.P1948Rooms

/-! P1948: **certificates**. If the limit cells of the first N members of a piece lie in the closed place v, the star of the piece lies in every
larger place U, at all large sizes. Points of the piece are near one member (`piece_hit`); an ultrafilter gives the uniform statement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1948
open S08 I01 P1153 P1374 P1484

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem caller_below {x : PalmSample} {a : S12.Address} {d} (hd : finiteCaller x a = some d) (e : S12.Address) :
    finiteCaller x (P598.below' a e) = descendCaller x.2.1 d e := by
  have h : P598.below' a e = P560.below a e := by unfold P598.below' P560.below; rfl
  rw [h, P560.finiteCaller_below, hd]; rfl

theorem state_before {x : PalmSample} {a : S12.Address} {d} (hd : finiteCaller x a = some d) (l : ℕ) :
    requestState x a l = P872.before (P872.start x.2.1 d) (callerTrace x.2.1 d) l := by
  simp only [requestState, hd, P872.before, P872.start]; rfl

/-- Everything which the steps from l on take off lies in the state at l. -/
theorem window_state {x : PalmSample} {n a : S12.Address} (hs : mosaicCaller x n = finiteCaller x a) {d} (hd : finiteCaller x a = some d)
    {l : ℕ} {y} (hy : requestState x a l = some y) {i : Option ℕ} (hp : ∀ m, Past x.2.1 d i m → l ≤ m) :
    windowCell x.2.1 d i none ⊆ y.disk.cell := by
  have ht : requestTrace x a = callerTrace x.2.1 d := by simp [requestTrace, hd]
  rintro q (⟨m,e,h1,h2,-,h3⟩ | ⟨-,h2,h3⟩)
  · obtain ⟨z,hz,h4,h5⟩ := child_sub hs (hp m h2) hy (ht ▸ h1)
    rcases h3 with h3 | ⟨z',hz',h3⟩
    · exact h5 (h4 h3)
    · rw [state_before hd] at hz
      cases hz.symm.trans hz'
      obtain ⟨h6,h7⟩ := P872.callerTrace_step (P872.exact_caller x a hd) h1 hz'
      exact h5 (exposed_sub h7 h6 h3)
  · have hz : ∃ z, requestState x a (callerTrace x.2.1 d).length = some z ∧ z.disk = lastDisk x.2.1 d := by
      rw [state_before hd]
      unfold P872.before lastDisk
      by_cases h0 : (callerTrace x.2.1 d).length = 0
      · rw [ite_eq_left h0, List.length_eq_zero_iff.1 h0]
        exact ⟨_,rfl,rfl⟩
      · rw [ite_eq_right h0]
        have h1 : (callerTrace x.2.1 d)[(callerTrace x.2.1 d).length - 1]? = (callerTrace x.2.1 d).getLast? := by rw [List.getLast?_eq_getElem?]
        rw [h1]
        cases hl : (callerTrace x.2.1 d).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 hl) (fun h => h0 (by rw [h]; rfl))
        | some e => exact ⟨_,rfl,rfl⟩
    obtain ⟨z,hz,he⟩ := hz
    rw [← he] at h3
    exact (state_cover hs (hp _ h2) hy hz).1 h3

/-- **Points of a piece are near one member.** -/
theorem piece_hit (H : P1587.Fine p ω) {a : S12.Address} (ha : a ≠ []) (w : Piece) {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {y : ℕ → ST1.Sphere} (hy : ∀ N, ∃ d, finiteCaller (p.finite (J N) ω) a = some d ∧
      y N ∈ p.placement ω (J N) '' pieceCell (p.finite (J N) ω).2.1 d w) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ᶠ N in (V : Filter ℕ), (∀ d, finiteCaller (p.finite (J N) ω) a = some d → Member (p.finite (J N) ω).2.1 d w n) ∧
      ∃ u ∈ finitePrimaryCell p ω (J N) (P598.below' a (memberAddress w n)), dist (y N) u < ε := by
  obtain ⟨b,k⟩ := w
  set D := P598.below' a b with hD
  have hD0 : D ≠ [] := by rw [hD]; unfold P598.below'; rw [ite_eq_right ha]; simp [ha]
  cases k with
  | none =>
    refine ⟨0,.of_forall fun N => ⟨fun d _ => rfl,y N,?_,by rwa [dist_self]⟩⟩
    obtain ⟨d,hd,h1⟩ := hy N
    change y N ∈ finitePrimaryCell p ω (J N) D
    unfold finitePrimaryCell
    rw [hD, caller_below hd]
    unfold pieceCell at h1
    dsimp only at h1
    cases hb : descendCaller (p.finite (J N) ω).2.1 d b with
    | none => rw [hb] at h1; simp at h1
    | some d' => rw [hb] at h1; exact h1
  | some k =>
    obtain ⟨i,i'⟩ := k
    obtain ⟨v,hv⟩ := P1160.present_all H.good D
    have hG := P1160.node_good H.good hv
    obtain ⟨f,s,hf,hs,hfe⟩ := past_end H hv i
    -- the window in terms of the caller D
    have hy' : ∀ N, ∃ d d', finiteCaller (p.finite (J N) ω) a = some d ∧ finiteCaller (p.finite (J N) ω) D = some d' ∧
        y N ∈ p.placement ω (J N) '' windowCell (p.finite (J N) ω).2.1 d' i i' := by
      intro N
      obtain ⟨d,hd,h1⟩ := hy N
      unfold pieceCell at h1
      dsimp only at h1
      cases hb : descendCaller (p.finite (J N) ω).2.1 d b with
      | none => rw [hb] at h1; simp at h1
      | some d' => rw [hb] at h1; exact ⟨d,d',hd,(caller_below hd b).trans hb,h1⟩
    -- one child, detached in the window
    have key : ∃ A, ∀ᶠ N in (V : Filter ℕ), ∃ l e c, f (J N) ≤ l ∧ Ahead (p.finite (J N) ω).2.1 c i' l ∧
        (requestTrace (p.finite (J N) ω) D)[l]? = some e ∧ finiteCaller (p.finite (J N) ω) D = some c ∧
        finiteCaller (p.finite (J N) ω) A = some (detachedCaller (p.finite (J N) ω).2.1 c e) ∧
        ∃ q ∈ e.child.cell, dist (y N) (p.placement ω (J N) q) < ε := by
      cases i' with
      | some n' =>
        obtain ⟨h,t,hh,ht,hhe⟩ := ahead_end H hv n'
        have hz : ∀ᶠ N in (V : Filter ℕ), y N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) D (f (J N)) (h (J N)) := by
          filter_upwards [hJ.eventually hfe, hJ.eventually hhe] with N h1 h2
          obtain ⟨d,d',hd,hd',q,hq,hqy⟩ := hy' N
          refine ⟨q,?_,hqy⟩
          rcases hq with ⟨l,e,h3,h4,h5,h6⟩ | ⟨h3,-⟩
          · refine ⟨l,e,(h1 d' hd' l).1 h4,(h2 d' hd' l).1 h5,by simpa [requestTrace, hd'] using h3,h6.imp_right ?_⟩
            rintro ⟨z,hz,hz'⟩
            exact ⟨z,by rw [state_before hd']; exact hz,hz'⟩
          · cases h3
        obtain ⟨A,hA⟩ := window_in H.base H.flags H.sweep hv hf hh (life_top v ht)
          (fun u τ h1 h2 => hG.jumps h1 ((NNReal.coe_le_coe.2 h2).trans ht.le)) hε hJ hz
        refine ⟨A,?_⟩
        filter_upwards [hA, hJ.eventually hhe] with N ⟨l,e,c,h1,h2,h3,h4,h5,h6⟩ h7
        exact ⟨l,e,c,h1,(h7 c h4 l).2 h2,h3,h4,h5,h6⟩
      | none =>
        obtain ⟨n,hn⟩ := P1640.name_exists (P1160.present_all H.good) H.requests D
        have hz : ∀ᶠ N in (V : Filter ℕ), ∃ r, requestState (p.finite (J N) ω) D (f (J N)) = some r ∧
            y N ∈ p.placement ω (J N) '' r.disk.cell := by
          filter_upwards [hJ.eventually hfe, hJ.eventually hn] with N h1 h2
          obtain ⟨d,d',hd,hd',q,hq,hqy⟩ := hy' N
          have hle : f (J N) ≤ (callerTrace (p.finite (J N) ω).2.1 d').length := by
            rcases hq with ⟨l,e,h3,h4,-⟩ | ⟨-,h4,-⟩
            · exact ((h1 d' hd' l).1 h4).trans (List.getElem?_eq_some_iff.1 h3).1.le
            · exact (h1 d' hd' _).1 h4
          have hst : ∃ r, requestState (p.finite (J N) ω) D (f (J N)) = some r := by
            rw [state_before hd']
            unfold P872.before
            split_ifs with h0
            · exact ⟨_,rfl⟩
            · have h5 : f (J N) - 1 < (callerTrace (p.finite (J N) ω).2.1 d').length := by omega
              rw [List.getElem?_eq_getElem h5]
              exact ⟨_,rfl⟩
          obtain ⟨r,hr⟩ := hst
          exact ⟨r,hr,q,window_state h2 hd' hr (fun m => (h1 d' hd' m).1) hq,hqy⟩
        obtain ⟨A,hA⟩ := survivor_hit H.base H.flags H.sweep H.stop hv hn (fun u τ h1 h2 => hG.jumps h1 h2) hf hs hε hJ hz
        refine ⟨A,hA.mono ?_⟩
        rintro N ⟨l,e,c,h1,h3,h4,h5,h6⟩
        exact ⟨l,e,c,h1,(fun n hn => by cases hn),h3,h4,h5,h6⟩
    obtain ⟨A,hA⟩ := key
    -- the address is one of a child
    have hkid : ∀ᶠ N in (V : Filter ℕ), ∃ n, A = P873.child D n := by
      filter_upwards [hA, hJ.eventually (P1483.names_ev H.full A)] with N ⟨l,e,c,_,_,h1,h2,h3,_⟩ h4
      obtain ⟨n,hn⟩ := P1483.kid_name h2 h1
      exact ⟨n,(h4 _ _ h3 hn).symm⟩
    obtain ⟨_,n,rfl⟩ := hkid.exists
    have hch : P598.below' a (b ++ [n]) = P873.child D n := by
      unfold P873.child
      rw [ite_eq_right hD0, hD]
      unfold P598.below'
      rw [ite_eq_right ha, ite_eq_right ha, List.append_assoc]
    refine ⟨n,?_⟩
    filter_upwards [hA, hJ.eventually hfe] with N ⟨l,e,c,h1,h2,h3,h4,h5,q,hq,hdist⟩ h7
    refine ⟨fun d hd => ⟨c,(caller_below hd b).symm.trans h4,l,⟨e,?_,?_⟩,(h7 c h4 l).2 h1,h2⟩,p.placement ω (J N) q,?_,hdist⟩
    · simpa [requestTrace, h4] using h3
    · rwa [P873.finiteCaller_child, h4] at h5
    · change _ ∈ finitePrimaryCell p ω (J N) (P598.below' a (b ++ [n]))
      rw [hch, kid_cell h5]
      exact mem_image_of_mem _ hq

/-- A limit of points of the sets A along an ultrafilter lies in the upper limit. -/
theorem lim_upper {A : ℕ → Set ST1.Sphere} {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {u : ℕ → ST1.Sphere} {ζ : ST1.Sphere}
    (hu : ∀ᶠ N in (V : Filter ℕ), u N ∈ A (J N)) (h : Tendsto u V (𝓝 ζ)) : ζ ∈ spatialUpperLimit A := by
  refine mem_iInter.2 fun k => mem_closure_of_tendsto h ?_
  filter_upwards [hu, hJ.eventually (eventually_ge_atTop k)] with N h1 h2
  exact mem_iUnion₂.2 ⟨J N,h2,h1⟩

/-- A point of the star is near a point of the set. -/
theorem star_near {k : ℕ} (x : FiniteSample k) (D : EmbeddedDisk (ST1.representative x.1.1)) (A) {f : _ → ST1.Sphere} {ε : ℝ}
    (hf : ∀ t q q', dist (f (ST1.flagInclusion (ST1.representative x.1.1).1.val t q)) (f (ST1.flagInclusion _ t q')) < ε) {q} (hq : q ∈ star x D A) :
    ∃ q' ∈ A, dist (f q) (f q') < 2 * ε := by
  obtain ⟨t,⟨-,_,⟨r,rfl⟩,ht⟩,s,rfl⟩ := mem_iUnion₂.1 hq
  obtain ⟨t',⟨-,_,⟨r',rfl⟩,ht'⟩,s',hs'⟩ := mem_iUnion₂.1 ht
  refine ⟨_,ht',?_⟩
  have h1 := hf t s r
  rw [← hs'] at h1
  linarith [dist_triangle (f (ST1.flagInclusion _ t s)) (f (ST1.flagInclusion _ t' s')) (f (ST1.flagInclusion _ t' r')), hf t' s' r']

/-- **Certificates.** -/
theorem certificates (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (x : RawSurfaceData Ω) (hx : IsSurface .free x) :
    ∀ᵐ ω ∂x.primary.law, ∀ a : S12.Address, a ≠ [] →
    ∀ (w : Piece) (v U : ℕ), closure (ballUnion v) ⊆ ballUnion U → ∃ N, ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
      (∀ n < N, Member (x.primary.finite j ω).2.1 d w n →
        P598.core .marks (surfaceInput x ω) (P598.below' a (memberAddress w n)) ⊆ closure (ballUnion v)) →
      gaugePlacement .marks x ω j '' star (x.primary.finite j ω).2.1 d.disk (pieceCell (x.primary.finite j ω).2.1 d w) ⊆ ballUnion U := by
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
  filter_upwards [P1587.fine_ae h1 h3 hp, P1587.limitCells h1 h3 Ω x hx] with ω H hcell a ha w v U hU
  let g := gaugeMap .marks (x.sphere ω).1
  by_contra hc
  push Not at hc
  have hc' : ∀ N : ℕ, ∃ j ≥ N, ∃ d, finiteCaller (x.primary.finite j ω) a = some d ∧ (∀ n < N, Member (x.primary.finite j ω).2.1 d w n →
      P598.core .marks (surfaceInput x ω) (P598.below' a (memberAddress w n)) ⊆ closure (ballUnion v)) ∧
      ∃ q ∈ star (x.primary.finite j ω).2.1 d.disk (pieceCell (x.primary.finite j ω).2.1 d w), g (x.primary.placement ω j q) ∉ ballUnion U := fun N => by
    obtain ⟨j,hj,d,h4,h5,h6⟩ := frequently_atTop.1 (hc N) N
    obtain ⟨_,⟨q,hq,rfl⟩,h7⟩ := not_subset.1 h6
    exact ⟨j,hj,d,h4,h5,q,hq,h7⟩
  choose J hJ d hd hcert q hq hqU using hc'
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hJ' : Tendsto J V atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hV
  -- points of the piece near the points of the star
  have hnear : ∀ N, ∃ r ∈ pieceCell (x.primary.finite (J N) ω).2.1 (d N) w, ∀ ε : ℝ,
      (∀ t s s', dist (x.primary.placement ω (J N) (ST1.flagInclusion _ t s)) (x.primary.placement ω (J N) (ST1.flagInclusion _ t s')) < ε) →
        dist (x.primary.placement ω (J N) (q N)) (x.primary.placement ω (J N) r) < 2 * ε := by
    intro N
    obtain ⟨t,⟨-,_,⟨r,rfl⟩,ht⟩,s,hs⟩ := mem_iUnion₂.1 (hq N)
    obtain ⟨t',⟨-,_,⟨r',rfl⟩,ht'⟩,s',hs'⟩ := mem_iUnion₂.1 ht
    refine ⟨_,ht',fun ε hf => ?_⟩
    have h4 := hf t s r
    rw [← hs', hs] at h4
    linarith [dist_triangle (x.primary.placement ω (J N) (q N)) (x.primary.placement ω (J N) (ST1.flagInclusion _ t' s'))
      (x.primary.placement ω (J N) (ST1.flagInclusion _ t' r')), hf t' s' r']
  choose r hr hnear using hnear
  let z : ℕ → ST1.Sphere := fun N => x.primary.placement ω (J N) (q N)
  let y : ℕ → ST1.Sphere := fun N => x.primary.placement ω (J N) (r N)
  obtain ⟨ζ,hζ⟩ : ∃ ζ, Tendsto z V (𝓝 ζ) := by
    obtain ⟨ζ,-,h⟩ := isCompact_univ.ultrafilter_le_nhds (V.map z) (by simp)
    exact ⟨ζ,h⟩
  have hζv : g ζ ∈ closure (ballUnion v) := by
    have hcl : IsClosed (g ⁻¹' closure (ballUnion v)) := isClosed_closure.preimage g.continuous
    change ζ ∈ g ⁻¹' closure (ballUnion v)
    rw [← hcl.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n,hn⟩ := piece_hit H ha w hJ' (y := y) (fun N => ⟨d N,hd N,mem_image_of_mem _ (hr N)⟩) (show 0 < ε/8 by positivity)
    have hch : ∀ N, ∃ u, (∃ u ∈ finitePrimaryCell x.primary ω (J N) (P598.below' a (memberAddress w n)), dist (y N) u < ε/8) →
        u ∈ finitePrimaryCell x.primary ω (J N) (P598.below' a (memberAddress w n)) ∧ dist (y N) u < ε/8 := fun N => by
      by_cases h : ∃ u ∈ finitePrimaryCell x.primary ω (J N) (P598.below' a (memberAddress w n)), dist (y N) u < ε/8
      · obtain ⟨u,hu⟩ := h; exact ⟨u,fun _ => hu⟩
      · exact ⟨y N,fun h' => absurd h' h⟩
    choose u hu using hch
    obtain ⟨η,-,hη⟩ := isCompact_univ.ultrafilter_le_nhds (V.map u) (by simp)
    have hη : Tendsto u V (𝓝 η) := hη
    have h5 : η ∈ P1587.rawCore (surfaceInput x ω) (P598.below' a (memberAddress w n)) :=
      hcell _ (lim_upper hJ' (hn.mono fun N h => (hu N h.2).1) hη)
    refine ⟨η,?_,?_⟩
    · obtain ⟨N,h6,h7⟩ := (hn.and (hV (eventually_gt_atTop n))).exists
      exact hcert N n h7 (h6.1 _ (hd N)) (mem_image_of_mem g h5)
    · have h8 : dist ζ η ≤ ε/2 := by
        refine le_of_tendsto (hζ.dist hη) ?_
        filter_upwards [hn, hJ'.eventually (H.flags (ε/8) (by positivity))] with N h6 h7
        have h9 := hnear N _ h7
        change dist (z N) (y N) < _ at h9
        linarith [dist_triangle (z N) (y N) (u N), (hu N h6.2).2]
      linarith
  have h4 : ∀ᶠ N in (V : Filter ℕ), g (z N) ∈ ballUnion U :=
    (g.continuous.tendsto ζ).comp hζ ((P591.ballUnion_open U).mem_nhds (hU hζv))
  obtain ⟨N,hN⟩ := h4.exists
  exact hqU N hN

end CriticalFK.P1948
#print axioms CriticalFK.P1948.certificates
