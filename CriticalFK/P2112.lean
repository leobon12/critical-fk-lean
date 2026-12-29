import CriticalFK.P2112Exact
import CriticalFK.P2112Adm
import CriticalFK.P2112Free
import CriticalFK.P1755Late
import CriticalFK.P1926Limit
import CriticalFK.P1926Red
import CriticalFK.P1755Link
import CriticalFK.P1341Neutral
import CriticalFK.P1179Marks
import CriticalFK.P1160Quiet
import CriticalFK.P1819Kind
import CriticalFK.P1787Times

/-! P2112: **`P2069.Gap3`** (`Gap3_of`), the chart of y is admissible near an exact cut. The null set is empty, V keeps the marks in their bands and the marks of terminals before the end of the life. Then the late stages of x and y are a `Pair`, and the finite lemma `Pair.admissible` gives the
chart of y. Its hypothesis `Free` is the clause `free` of `P1995.Exact`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Stage
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2112
open I01 P701 P1621 P1622 P598 P1998 P1995 P2067 P2069
open P2111 (Ok ok_ae ev_list)
open P1153 (life path G)
open P2036 (nd)

/-- The seeds of every finite sample are strictly between 0 and 1, for both kinds of surfaces (inner step of `P1819.kind_ae`). -/
theorem seeds_ioo (h1 : S48.TreeExists) (h3 : S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, ∀ j (q : SeedKey), (x.primary.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1 := by
  cases κ with
  | free =>
    have X := P964.ext_raw h1 h3 hx.1.1
    refine P1513.seeds_ae X.finite fun j => ?_
    rw [(hx.1.1.1.2.1 j).2.2]
    exact P562.pairLaw_tape_ac _
  | unit n =>
    have X := P964.ext_exact h1 h3 hx.1
    refine P1513.seeds_ae X.finite fun j => ?_
    rw [(hx.1.2.2.1 j).2]
    exact ((P1164.exact_ac_pair (n j) (X.pos j)).map P562.palmTape_measurable).trans (P562.pairLaw_tape_ac _)

/-- The marks of a valid piece lie in their bands. -/
theorem valid_mark {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest} (h : (readMosaicPiece x P q m i r).Valid P q m) {lo hi : ℚ} {k : ℕ} (hk : MosaicTime.mark lo hi k ∈ r.times) :
    MosaicTime.Interior m (.mark lo hi k) := by
  obtain ⟨-,-,-,h⟩ := h
  rw [P562.readMosaicPiece_request] at h
  cases r <;> simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at hk
  all_goals first
    | (subst hk; exact h.1.1)
    | (rcases hk with rfl | rfl; exacts [h.1.1,h.2.1.1])
    | (rcases hk with rfl | rfl; exacts [h.1,h.2.1])
    | (rcases hk with rfl | rfl; exacts [h.2.1,h.2.2.1])

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {e : LocalChartType} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ w : Seeds}
  {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0}

/-- The terminals of y do not stop after the end of the trace. -/
theorem stop_ev (Oy : Ok y ω') (hband : ∀ r ∈ mosaicRequests h', ∀ t ∈ r.times, t.Interior (w,l'))
    (hlife : ∀ (i : ℕ) (A' : S12.Address) (lo hi : ℚ) (k : ℕ), (mosaicRequests h')[i]? = some (.terminal A' (.mark lo hi k)) →
      ∃ b', P873.Follows y.primary ω' A' b' ∧ mosaicTime (w,l') (.mark lo hi k) < (life (nd (surfaceInput y ω') b')).toReal) {i : ℕ} {r' : MosaicRequest} (h1 : (mosaicRequests h')[i]? = some r') :
    ∀ᶠ j in atTop, ∀ (A : S12.Address) (t : MosaicTime), r' = .terminal A t → requestStep (y.primary.finite j ω') (y.primary.scale j) (mosaicRequests h') (w,l') A t ≤ (mosaicTrace (y.primary.finite j ω') A).length := by
  have gy := Oy.fit.sam.fine.base
  cases r' with
  | terminal A t =>
    suffices H : ∀ᶠ j in atTop, requestStep (y.primary.finite j ω') (y.primary.scale j) (mosaicRequests h') (w,l') A t ≤ (mosaicTrace (y.primary.finite j ω') A).length from
      H.mono fun j hj A' t' he => by cases he; exact hj
    cases t with
    | start => exact .of_forall fun j => Nat.zero_le _
    | stop => exact .of_forall fun j => le_rfl
    | beforeJump n =>
      refine .of_forall fun j => ?_
      simp only [requestStep]
      cases hd : designatedStep (y.primary.finite j ω') (y.primary.scale j) (mosaicRequests h') (w,l') A n with
      | none => exact Nat.zero_le _
      | some s => exact (P1787.designated_lt (c := ⟨⟨h',[]⟩,[],[],[],[]⟩) hd).le
    | afterJump n =>
      refine .of_forall fun j => ?_
      simp only [requestStep]
      cases hd : designatedStep (y.primary.finite j ω') (y.primary.scale j) (mosaicRequests h') (w,l') A n with
      | none => exact Nat.zero_le _
      | some s => exact P1787.designated_lt (c := ⟨⟨h',[]⟩,[],[],[],[]⟩) hd
    | mark lo hi k =>
      obtain ⟨b,hf,hlt⟩ := hlife i A lo hi k h1
      have hT := P1153.T_atTop (p := y.primary) gy.scale
      have hb := P2111.tree_at Oy b
      have hlen := (P1153.node_parts gy.scale hb (gy.node b) (gy.life b _ hb)).2.1
      have h0 := P1983.nonneg (hband _ (List.mem_of_getElem? h1) (.mark lo hi k) (by simp [MosaicRequest.times]))
      filter_upwards [(P2110.floor_limit hT h0).eventually_lt hlen hlt, hT.eventually_gt_atTop 0, hf] with j h2 h3 h4
      have h5 := (div_lt_div_iff_of_pos_right h3).1 h2
      rw [P1374.trace_same h4]
      exact_mod_cast h5.le
  | _ => exact .of_forall fun j A t h => by cases h

/-- **The late stages of x and y are a `Pair`.** -/
theorem pair_ev (Ox : Ok x ω) (Oy : Ok y ω') (Fv : TreeFine (surfaceInput x ω)) (ha : a ≠ 0) (hinj : Function.Injective (surfaceInput x ω).2.1.1.1.2) (P : Partners m (reframe z a (surfaceInput x ω)) (surfaceInput y ω') φ θ)
    (hB : Below m (surfaceInput x ω) (mosaicRequests e.1.key.requests) u) (hE : Exact x y z a e (ω,u) ω' h' l' w₀) (hQ : P1160.Quiet (x.primary.limit ω) u) (hA : P1755.Apart u)
    (hone : ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime u (.mark lo hi k) ≠ 1) (hs : ∀ j (q : SeedKey), (y.primary.finite j ω').2.1.2 q ∈ Ioo (0:ℝ) 1)
    (hR : ∀ᶠ j in atTop, e.1.Realized (x.primary.finite j ω) (x.primary.scale j) u)
    (hcl : ∀ᶠ j in atTop, SameClock (stages x e.1.key.requests (ω,u) j) (stages y h' (ω',(w,l')) j))
    (hwk : Walk (stages x e.1.key.requests (ω,u)) (stages y h' (ω',(w,l'))))
    (hband : ∀ r ∈ mosaicRequests h', ∀ t ∈ r.times, t.Interior (w,l'))
    (hlife : ∀ (i : ℕ) (A' : S12.Address) (lo hi : ℚ) (k : ℕ), (mosaicRequests h')[i]? = some (.terminal A' (.mark lo hi k)) →
      ∃ b', P873.Follows y.primary ω' A' b' ∧ mosaicTime (w,l') (.mark lo hi k) < (life (nd (surfaceInput y ω') b')).toReal) :
    ∀ᶠ j in atTop, Pair e.1 (x.primary.scale j) u (x.primary.finite j ω) ⟨⟨h',[]⟩,[],[],[],[]⟩ (y.primary.scale j) (w,l') (y.primary.finite j ω') := by
  have gx := Ox.fit.sam.fine.base
  have hG := Ox.fit.sam.fine.good
  have gy := Oy.fit.sam.fine.base
  have legal : P1311.Legal x.primary ω u e.1.key.requests := hR.mono fun j hj => hj.1.2.1
  have len : ∀ {i : ℕ} {r r' : MosaicRequest}, (mosaicRequests e.1.key.requests)[i]? = some r → (mosaicRequests h')[i]? = some r' → r'.address.length = r.address.length := fun h h1 => (hE.form.form _ _ _ h h1).2.2
  have back : ∀ {i : ℕ} {r' : MosaicRequest}, (mosaicRequests h')[i]? = some r' → ∃ r, (mosaicRequests e.1.key.requests)[i]? = some r := fun {i r'} h => by
    have hlt : i < (mosaicRequests e.1.key.requests).length := by rw [← hE.form.length]; exact (List.getElem?_eq_some_iff.1 h).1
    exact ⟨_,List.getElem?_eq_getElem hlt⟩
  have live : ∀ᶠ j in atTop, ∀ (i : ℕ) (r' : MosaicRequest), (mosaicRequests h')[i]? = some r' → ∀ n ≤ r'.address.length, P873.Live (y.primary.finite j ω') (r'.address.take n) := by
    refine ev_list fun i r' h1 => P2111.ev_le fun n hn => ?_
    obtain ⟨r,h⟩ := back h1
    obtain ⟨b,-,-,-,-,hf⟩ := names_of Ox Oy Fv ha hinj P hB hE hcl h h1 (hn.trans_eq (len h h1))
    filter_upwards [hf, Oy.fit.sam.fine.full (φ b)] with j g1 ⟨c,g2,g3⟩
    exact ⟨c,g1.trans g2,g3⟩
  have stop := ev_list fun i r' h1 => stop_ev Oy hband hlife h1
  have pos : P1374.Positive (mosaicRequests h') := by
    intro r' hr' b ε hk
    obtain ⟨i,h1⟩ := List.mem_iff_getElem?.1 hr'
    obtain ⟨r,h⟩ := back h1
    have : ∃ f, jumpOf r' = some (f,ε) := by rcases hk with rfl | rfl | ⟨_,_,rfl⟩ <;> exact ⟨_,rfl⟩
    exact pos_of Ox Oy Fv ha hinj P hB hE hcl legal.positive h h1 this.choose_spec
  have bx : ∀ᶠ j in atTop, 0 < palmBlue (x.primary.finite j ω) := by
    filter_upwards [gx.blue.eventually (lt_mem_nhds gx.len)] with j h1
    exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
  have by' : ∀ᶠ j in atTop, 0 < palmBlue (y.primary.finite j ω') := by
    filter_upwards [gy.blue.eventually (lt_mem_nhds gy.len)] with j h1
    exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
  change ∀ᶠ j in atTop, TwinWalk _ _ _ _ _ _ _ _ at hwk
  filter_upwards [hR, hcl, hwk, live, stop, bx, by', gy.scale.eventually_gt_atTop 1, P1755.noGap_ev gx hG hQ e.1, P1926.closed_ev gx hG hQ e.1, P1926.red_ev gx hG (m := u) e.1, P1755.linked_ev gx hG hQ hA e.1]
    with j k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
  exact
    { form := hE.form
      root := fun i r r' h h1 => root_of P (len h h1) fun n hn => by
        obtain ⟨b,b1,b2,-,b3,-⟩ := names_of Ox Oy Fv ha hinj P hB hE hcl h h1 hn
        exact ⟨b,b1,b2,b3⟩
      clock := k2
      fresh := fun i r r' h h1 => by
        have h2 := k3.fresh i r r' r.address.length h h1 le_rfl
        rwa [List.take_length, ← len h h1, List.take_length] at h2
      st := ⟨k1,k12 k1,k9 k1,k10 k1⟩
      redx := k11 k1
      bluex := k6
      one := fun r hr lo hi k hk => by
        obtain ⟨i,h⟩ := List.mem_iff_getElem?.1 hr
        exact hone lo hi k (valid_mark ((P865.adm_of k1.1).valid i r h) hk).2.1
      scale := k8
      shape := hE.shape
      inter := hband
      pos := pos
      seeds := hs j
      live := fun b hb => by
        obtain ⟨i,r',n,h1,hn,rfl,-⟩ := mem_take hb
        exact k4 i r' h1 n hn
      stop := fun i A t h1 => k5 i _ h1 A t rfl
      blue := k7 }

/-- **The set V**: near the exact seeds the marks stay in their bands, and those of terminals before the end of the life. -/
theorem open_ev (K : Set ℕ) {q : MosaicRequests} (hband : ∀ r ∈ q, ∀ t ∈ r.times, t.Interior (w₀,l'))
    (hlife : ∀ (i : ℕ) (A' : S12.Address) (lo hi : ℚ) (k : ℕ), q[i]? = some (.terminal A' (.mark lo hi k)) →
      ∃ b', P873.Follows y.primary ω' A' b' ∧ mosaicTime (w₀,l') (.mark lo hi k) < (life (nd (surfaceInput y ω') b')).toReal) :
    ∀ᶠ w in 𝓝 w₀, (∀ r ∈ q, ∀ t ∈ r.times, t.Interior (mix K w₀ w,l')) ∧ ∀ (i : ℕ) (A' : S12.Address) (lo hi : ℚ) (k : ℕ), q[i]? = some (.terminal A' (.mark lo hi k)) →
      ∃ b', P873.Follows y.primary ω' A' b' ∧ mosaicTime (mix K w₀ w,l') (.mark lo hi k) < (life (nd (surfaceInput y ω') b')).toReal := by
  have tm : ∀ t, Tendsto (fun w => mosaicTime (mix K w₀ w,l') t) (𝓝 w₀) (𝓝 (mosaicTime (w₀,l') t)) := fun t => by
    have := (P2110.time_continuous K w₀ l' t).tendsto w₀
    rwa [P2110.mix_self] at this
  refine Filter.Eventually.and ?_ ?_
  · refine (Filter.eventually_all_finite q.finite_toSet).2 fun r hr => (Filter.eventually_all_finite r.times.finite_toSet).2 fun t ht => ?_
    have h0 := hband r hr t ht
    cases t with
    | mark lo hi k => exact ((tm _).eventually (lt_mem_nhds h0.2.2.1)).and ((tm _).eventually (gt_mem_nhds h0.2.2.2)) |>.mono fun w h => ⟨h0.1,h0.2.1,h.1,h.2⟩
    | _ => exact .of_forall fun _ => h0
  · have : ∀ᶠ w in 𝓝 w₀, ∀ r ∈ q, ∀ (A' : S12.Address) (lo hi : ℚ) (k : ℕ), r = .terminal A' (.mark lo hi k) →
        ∃ b', P873.Follows y.primary ω' A' b' ∧ mosaicTime (mix K w₀ w,l') (.mark lo hi k) < (life (nd (surfaceInput y ω') b')).toReal := by
      refine (Filter.eventually_all_finite q.finite_toSet).2 fun r hr => ?_
      obtain ⟨i,h1⟩ := List.mem_iff_getElem?.1 hr
      by_cases hh : ∃ (A' : S12.Address) (lo hi : ℚ) (k : ℕ), r = .terminal A' (.mark lo hi k)
      · obtain ⟨A',lo,hi,k,rfl⟩ := hh
        obtain ⟨b',h2,h3⟩ := hlife i A' lo hi k h1
        filter_upwards [(tm _).eventually (gt_mem_nhds h3)] with w hw A lo₁ hi₁ k₁ he
        cases he
        exact ⟨b',h2,hw⟩
      · exact .of_forall fun w A lo hi k he => absurd ⟨A,lo,hi,k,he⟩ hh
    exact this.mono fun w hw i A lo hi k h1 => hw _ (List.mem_of_getElem? h1) A lo hi k rfl

end

/-- **The chart of y is admissible near an exact cut, if its list is free.** -/
theorem Gap3New_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P2112.Gap3New := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  refine ⟨∅, .empty, measure_empty, ?_⟩
  have : IsProbabilityMeasure x.primary.law := (P589.surface_core _ x hx.1).1
  have qx := Measure.ae_ae_of_ae_prod (P1160.quiet_ae (P1819.tree_measurable hx.1) ((ok_ae hT hF hC h9 hx.1).mono fun ω O => O.fit.sam.fine.good))
  have fx := hΓ.fst_ae (sample_ae hi hx.1 ((ok_ae hT hF hC h9 hx.1).and ((live_ae hT hF hx.1).and ((P703.surface_marks hx.1).and qx))))
  have fy := hΓ.snd_ae (sample_ae hi hy.1 ((ok_ae hT hF hC h9 hy.1).and (seeds_ioo hT hF hy.1)))
  filter_upwards [fx,fy,hl] with r ⟨Ox,x2,x3,x4⟩ ⟨Oy,y2⟩ hr
  filter_upwards [x4, P1341.marks_apart, P1179.marks_avoid_countable (countable_singleton 1)] with u hQ hA hone hGu hB h' l' w₀ hE
  have hR : ∀ᶠ j in atTop, e.1.Realized (x.primary.finite j r.1.1) (x.primary.scale j) u := by
    obtain ⟨bound,hb⟩ := (hg _ hGu).1.2.1
    exact Eventually.mono hb fun j hj => hj.2
  have Fx := P2066.facts_of Ox.fit
  obtain ⟨D,D',R,-,N1,-,-⟩ := hr.start
  obtain ⟨V,TV⟩ := toured R N1
  have Fv : TreeFine (surfaceInput x r.1.1) := tree_fine Fx.tree TV x2
  obtain ⟨φ,θ,s1,s2,s3,s4⟩ := hr.link.skeleton
  have Pr : Partners m (reframe z a (surfaceInput x r.1.1)) (surfaceInput y r.2.1) φ θ := ⟨s1,s2,s3,s4⟩
  have hlife : ∀ (i : ℕ) (A' : S12.Address) (lo hi : ℚ) (k : ℕ), (mosaicRequests h')[i]? = some (.terminal A' (.mark lo hi k)) →
      ∃ b', P873.Follows y.primary r.2.1 A' b' ∧ mosaicTime (w₀,l') (.mark lo hi k) < (life (nd (surfaceInput y r.2.1) b')).toReal := by
    intro i A' lo hi k h1
    have hlt : i < (mosaicRequests e.1.key.requests).length := by rw [← hE.form.length]; exact (List.getElem?_eq_some_iff.1 h1).1
    obtain ⟨r₀,h⟩ : ∃ r₀, (mosaicRequests e.1.key.requests)[i]? = some r₀ := ⟨_,List.getElem?_eq_getElem hlt⟩
    have hs := (hE.form.form i _ _ h h1).1
    obtain ⟨A,lo',hi',k',rfl⟩ : ∃ (A : S12.Address) (lo' hi' : ℚ) (k' : ℕ), r₀ = .terminal A (.mark lo' hi' k') := by
      cases r₀ <;> first | exact hs.elim | skip
      rename_i A t
      cases t <;> first | exact ⟨_,_,_,_,rfl⟩ | cases hs
    exact mark_before Ox Oy ha hE hQ (hR.mono fun j hj => hj.1) h h1
  refine ⟨_, open_ev (blockMarks e) hE.bands hlife, fun w hw _ hc => ?_⟩
  obtain ⟨⟨hcl,hwk⟩,hfree⟩ := hc
  have hf : Free (mosaicRequests h') := hfree.exists.choose_spec
  filter_upwards [pair_ev Ox Oy Fv ha x3 Pr hB hE hQ hA (fun lo hi k h => (hone lo hi k h).2.2) y2 hR hcl hwk hw.1 hw.2] with j hj
  exact hj.admissible hf

/-- **`P2069.Gap3`**, the chart of y is admissible: the clause `free` of `P1995.Exact` says that the list of y is free. -/
theorem Gap3_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P2069.Gap3 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N₁,m1,n1,b1⟩ := Gap3New_of hi hT hF hC h9 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  refine ⟨N₁,m1,n1,?_⟩
  filter_upwards [b1] with r c1
  filter_upwards [c1] with u d1 hu hB h' l' w₀ hE
  obtain ⟨V₁,v1,g1⟩ := d1 hu hB h' l' w₀ hE
  exact ⟨V₁,v1,fun w hw hn hc => g1 w hw hn ⟨hc,.of_forall fun _ => hE.free⟩⟩

end CriticalFK.P2112
#print axioms CriticalFK.P2112.Gap3_of
#check (CriticalFK.P2112.Gap3_of : CriticalFK.I01.FieldInputMeasurable → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S02.T1_1 → CriticalFK.S08.P5_9 → CriticalFK.P2069.Gap3)
