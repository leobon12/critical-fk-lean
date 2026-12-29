import CriticalFK.P2114Plan
import CriticalFK.P2113Defs

/-! P2113: `FarOrder` near an exact cut, from the pieces of the plan `P2114Plan`. The proof is the assembly of `P2114.Gap5_plan` with another end: places which are far apart in x have different limits there, hence limits in the same order in y. `Rigid` and
the piece `P2114.Gap5` are not used. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2113
open I01 P701 P1621 P1622 P1998 P1995 P598 P2067 P2069 P2110 P1645 P2114

/-- **Places far apart in x are in the same strict order in y.** -/
theorem far_near (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (g1 : CriticalFK.P2114.Gap1) (g2 : CriticalFK.P2114.Gap2) (g3 : CriticalFK.P2114.Gap3) (g4 : CriticalFK.P2114.Gap4) (g6 : CriticalFK.P2114.Gap6) (g7 : CriticalFK.P2114.Gap7)
    (g8 : CriticalFK.P2114.Gap8) : Near (Clock ⊗ Walk ⊗ Adm) FarOrder := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  have hN := ae_all_iff.2 fun h' : ℕ => g4 κ' Ω' y hy.1 ey h'
  obtain ⟨N₀,s0,m0,n0⟩ := exists_measurable_superset_of_null (ae_iff.1 hN)
  refine ⟨N₀,m0,n0,?_⟩
  have mx := Measure.ae_ae_of_ae_prod ((g4 κ Ω x hx.1 ex e.1.key.requests).and (g6 κ Ω x hx.1 ex e.1.key.requests))
  have fx := hΓ.fst_ae (sample_ae hi hx.1 ((P2036.facts_sample hT hF hx.1).and ((live_ae hT hF hx.1).and ((P703.surface_marks hx.1).and ((P2135.Gap1_of hT hF κ Ω x hx.1 ex e.1 m).and
    ((P2136.Gap2_of hT hF κ Ω x hx.1 ex).and ((P2137.Gap3_of hT hF κ Ω x hx.1 ex).and ((P1860.fit_ae hT hF hx.1).and ((P2080.Gap3_of hT hF hC h9 κ Ω x hx.1).and
      ((g1 κ Ω x hx.1 ex).and ((g2 κ Ω x hx.1 ex).and ((g3 κ Ω x hx.1 ex).and mx))))))))))))
  have fy := hΓ.snd_ae (sample_ae hi hy.1 ((P2036.facts_sample hT hF hy.1).and ((live_ae hT hF hy.1).and ((P2136.Gap2_of hT hF κ' Ω' y hy.1 ey).and ((P2137.Gap3_of hT hF κ' Ω' y hy.1 ey).and ((P1860.fit_ae hT hF hy.1).and
    ((P2080.Gap3_of hT hF hC h9 κ' Ω' y hy.1).and ((P2078.Gap1_of hT hF κ' Ω' y hy.1).and ((busy_ae hT hF (P1621.kind_of_surface hy.1)).and ((P2103.Gap1_of hT hF hC h9 κ' Ω' y hy.1).and
      ((g1 κ' Ω' y hy.1 ey).and ((g2 κ' Ω' y hy.1 ey).and (g3 κ' Ω' y hy.1 ey)))))))))))))
  filter_upwards [fx,fy,hl] with r ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12⟩ ⟨y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12⟩ hr
  filter_upwards [x4,P1867.fair_ae,x12] with u hu hfair ⟨u1,u3⟩ hGu hB h' l' w₀ X
  obtain ⟨bound,hb⟩ := (hg _ hGu).1.2.1
  have hbd : ∀ᶠ j in atTop, (r.1.1,u) ∈ finiteChartEvent x.primary e.1 bound j := hb
  have admx : eventuallyAdmissible x.primary r.1.1 e.1.key.requests u := hbd.mono fun j hj => hj.2.1
  replace u1 := u1 admx
  obtain ⟨δ,hδ,u3⟩ := u3 admx
  replace hu := hu (hg _ hGu).1.2.1 hB
  obtain ⟨D,D',R,R',N1,N2,hroot⟩ := hr.start
  obtain ⟨V,TV⟩ := toured R N1
  obtain ⟨V',TV'⟩ := toured R' N2
  change Toured (surfaceInput x r.1.1) D V at TV
  change Toured (surfaceInput y r.2.1) D' V' at TV'
  obtain ⟨φ,θ,s1,s2,s3,s4⟩ := hr.link.skeleton
  have P : Partners m (reframe z a (surfaceInput x r.1.1)) (surfaceInput y r.2.1) φ θ := ⟨s1,s2,s3,s4⟩
  obtain ⟨j₀,hj₀⟩ := hbd.exists
  have hchart : ∀ k lo hi, Band (mosaicRequests e.1.key.requests) k lo hi → lo < hi := fun k lo hi h => chart_bands hj₀.2.1 h
  have hinj : Function.Injective (surfaceInput x r.1.1).2.1.1.1.2 := x3
  have fine := tree_fine x1 TV x2
  have fine' := tree_fine y1 TV' y2
  have E : Env x y z a e.1.key.requests r.1.1 u r.2.1 h' l' w₀ m φ θ :=
    ⟨ha,hinj,x7.1,y5.1,fine,fine',P,hB,X.form,hj₀.1.1,X.shape,X.bands,X.pieces,X.jumps,X.callers,⟨x5.1,x5.2⟩,⟨y3.1,y3.2⟩,hu,y6,y7,y8,y9,
      fun k k' lo hi lo' hi' h _ e => fair_apart hfair (hchart _ _ _ h) e⟩
  -- an admissible chart has a request, whose caller has a number below m
  have hm : 0 < m := by
    have h0 := List.getElem?_eq_getElem (requests_ne ⟨(x.primary.placement r.1.1 j₀).symm (OnePoint.infty : OnePoint ℂ)⟩ hj₀.2.1)
    obtain ⟨r₀',h0'⟩ := E.partner h0
    obtain ⟨b,h1,-⟩ := E.caller h0 h0' (Nat.zero_le _)
    exact (Nat.zero_le _).trans_lt h1
  obtain ⟨g,TW⟩ := g7 _ _ D D' V V' z a ha m φ θ ⟨x1,fine,TV,x9 D V TV,x10 D V TV,x11⟩ ⟨y1,fine',TV',y10 D' V' TV',y11 D' V' TV',y12⟩ hinj hroot P hm
  have match_ : ∀ d, Encodable.encode d < m → Whole' (surfaceInput x r.1.1) m d → _ := fun d h1 h2 => TW.ring d (φ d) (pair_whole P h1 h2)
  have Q : Rims x y z a e.1.key.requests r.1.1 u r.2.1 m φ (ringPath (surfaceInput x r.1.1) D V) (ringPath (surfaceInput y r.2.1) D' V') g := by
    refine ⟨fun d h1 h2 => ⟨(match_ d h1 h2).1.zero,(match_ d h1 h2).1.one,(match_ d h1 h2).1.mono⟩,fun d h1 h2 c hc c' hc' hcc => ?_,fun d hd => rim_once y1 TV' hd,x6 D V TV _ u,y4 D' V' TV'⟩
    rw [(match_ d h1 h2).1.arcs c hc c' hc' hcc, ← P1991.move_coe ha]
    ext p
    simp only [mem_image, mem_preimage]
    exact exists_congr fun s => and_congr_right fun _ => (P1991.move z a ha).toEquiv.symm_apply_eq
  -- different addresses have different partners
  have inj : Inj m φ := fun b d hb hd hbd => by
    have e1 := E.left0 hb
    have e2 := E.left0 hd
    rw [hbd] at e1
    refine rest_zero x7.1 x8 fine ?_
    have := e1.symm.trans e2
    rw [← P1991.move_coe ha] at this
    exact (P1991.move z a ha).surjective.preimage_injective this
  obtain ⟨V₀,hV,hV'⟩ := (cuts_near E Q (fun d h1 h2 => (match_ d h1 h2).2) inj (blockMarks e) hδ).exists_mem
  refine ⟨V₀,hV,fun w hw hwN ⟨_,_,adm⟩ => ?_⟩
  obtain ⟨C,c1,c2⟩ := hV' w hw
  have yy : ∀ h₁ : ℕ, eventuallyAdmissible y.primary r.2.1 h₁ (mix (blockMarks e) w₀ w,l') → LimitsAt y h₁ (mixed e r.2.1 l' w₀ w) := by
    by_contra hh
    exact hwN (s0 hh)
  have yh := yy h' adm
  have hne : 0 < (mosaicRequests h').length := by
    obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop, finiteMosaicAdmissible (y.primary.finite j r.2.1) (y.primary.scale j) h' (mix (blockMarks e) w₀ w,l') from adm).exists
    exact requests_ne ⟨(y.primary.placement r.2.1 j).symm (OnePoint.infty : OnePoint ℂ)⟩ hj
  have hne' : 0 < (mosaicRequests e.1.key.requests).length := by rwa [← E.form.length]
  -- the caller (i,n) of y is the partner of the caller (i,n) of x
  have names : ∀ i n, ∃ b, Encodable.encode b < m ∧ TreeName (surfaceInput x r.1.1) ((stages x e.1.key.requests (r.1.1,u) 0).addr i n) b ∧
      TreeName (surfaceInput y r.2.1) ((stages y h' (mixed e r.2.1 l' w₀ w) 0).addr i n) (φ b) := fun i n => by
    cases hri : (mosaicRequests e.1.key.requests)[i]? with
    | none =>
      have hri' : (mosaicRequests h')[i]? = none := by
        rw [List.getElem?_eq_none_iff] at hri ⊢
        rwa [E.form.length]
      have a1 : (stages x e.1.key.requests (r.1.1,u) 0).addr i n = [] := by unfold Stage.addr Stage.req; show ((mosaicRequests e.1.key.requests)[i]?.map _).getD [] = []; rw [hri]; rfl
      have a2 : (stages y h' (mixed e r.2.1 l' w₀ w) 0).addr i n = [] := by unfold Stage.addr Stage.req; show ((mosaicRequests h')[i]?.map _).getD [] = []; rw [hri']; rfl
      have h0 := List.getElem?_eq_getElem hne'
      obtain ⟨r₀',h0'⟩ := E.partner h0
      obtain ⟨b,h1,h2,-⟩ := E.caller h0 h0' (Nat.zero_le _)
      rw [List.take_zero] at h2
      obtain rfl : b = [] := h2
      exact ⟨[],h1,by rw [a1]; exact (rfl : ([] : S12.Address) = []),by rw [a2]; exact s1⟩
    | some q =>
      obtain ⟨q',hq'⟩ := E.partner hri
      have hlen := (E.form.form i q q' hri hq').2.2
      rw [addr_eq (S := stages x e.1.key.requests (r.1.1,u) 0) hri,addr_eq (S := stages y h' (mixed e r.2.1 l' w₀ w) 0) hq']
      obtain ⟨b,h1,h2,-,h3,-⟩ := E.caller hri hq' (min_le_right n q.address.length)
      refine ⟨b,h1,?_,?_⟩
      · rcases le_total n q.address.length with hn | hn
        · rwa [min_eq_left hn] at h2
        · rw [min_eq_right hn, List.take_length] at h2; rwa [List.take_of_length_le hn]
      · rcases le_total n q.address.length with hn | hn
        · rwa [min_eq_left hn] at h3
        · rw [min_eq_right hn, ← hlen, List.take_length] at h3; rwa [List.take_of_length_le (hlen ▸ hn)]
  intro i n f f' l _ _ η hη H
  by_contra hno
  have often := not_eventually.1 hno
  simp only [not_forall] at often
  obtain ⟨b,hbm,b1,b2⟩ := names i n
  obtain ⟨b₁,V₁,d1,d2,d3⟩ := u1 i n f l (often.mono fun j ⟨v,_,_,_,h,_⟩ => ⟨v,h.1⟩)
  obtain ⟨b₂,V₂,e1,e2,e3⟩ := u1 i n f' l (often.mono fun j ⟨_,v,_,_,h,_⟩ => ⟨v,h.2.1⟩)
  obtain ⟨b₃,W₁,f1,f2,f3⟩ := yh i n f l (often.mono fun j ⟨_,_,v,_,h,_⟩ => ⟨v,h.2.2.1⟩)
  obtain ⟨b₄,W₂,k1,k2,k3⟩ := yh i n f' l (often.mono fun j ⟨_,_,_,v,h,_⟩ => ⟨v,h.2.2.2⟩)
  obtain rfl := name_unique fine _ b1 d1
  obtain rfl := name_unique fine _ b1 e1
  obtain rfl := name_unique fine' _ b2 f1
  obtain rfl := name_unique fine' _ b2 k1
  obtain ⟨V₃,V₄,j1,j2,j3,-⟩ := g8 _ _ _ _ z a m φ θ g _ u C _ _ _ fine fine' x11 y12 P TW c2 b l f f' W₁ W₂ hbm f2 k2
  have hsx := x7.1.sam.fine.base.scale
  have hsy := y5.1.sam.fine.base.scale
  -- the limits in x are different
  have lt : V₁ < V₂ := by
    obtain ⟨j,⟨v,v',w₁,w₂,F,-⟩,c3,c4,c5,c6⟩ := (often.and_eventually (H.and ((d3 (η / 3) (by linarith)).and ((e3 (η / 3) (by linarith)).and (hsx.eventually_gt_atTop 0))))).exists
    have q1 := (abs_le.1 (c4 v F.1)).1
    have q2 := (abs_le.1 (c5 v' F.2.1)).2
    have q3 : (v : ℝ) + η * x.primary.scale j ≤ v' := c3 v v' w₁ w₂ F
    have q4 : (v : ℝ) / x.primary.scale j + η ≤ v' / x.primary.scale j := by
      rw [← sub_nonneg]
      have : (v' : ℝ) / x.primary.scale j - (v / x.primary.scale j + η) = (v' - (v + η * x.primary.scale j)) / x.primary.scale j := by field_simp
      rw [this]; exact div_nonneg (sub_nonneg.2 q3) c6.le
    linarith
  have lt' : W₁ < W₂ := j3 (u3 C c1 f f' b l _ _ _ _ d2 e2 j1 j2 lt)
  refine hno ?_
  filter_upwards [f3 ((W₂ - W₁) / 3) (by linarith),k3 ((W₂ - W₁) / 3) (by linarith),hsy.eventually_gt_atTop 0] with j c3 c4 c5 v v' w₁ w₂ F
  have q1 := (abs_le.1 (c3 w₁ F.2.2.1)).2
  have q2 := (abs_le.1 (c4 w₂ F.2.2.2)).1
  have : (w₁ : ℝ) / y.primary.scale j < w₂ / y.primary.scale j := by linarith
  exact_mod_cast (div_lt_div_iff_of_pos_right c5).1 this

end CriticalFK.P2113
#print axioms CriticalFK.P2113.far_near
