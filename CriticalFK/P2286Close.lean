import CriticalFK.P2286Carry
import CriticalFK.P2286Same
import CriticalFK.P2187
import CriticalFK.P2113Good

/-! P2286: **at an exact cut the transports of a settled code are those of e** (`links_transports`), for two surfaces whose trees are `Tied`: the same nodes with one factor, the same cells, the same rings with the same fractions. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2286
open I01 P701 P1621 P1622 P1998 P1995 P598 P2067 P2069 P2110 P2114
open P1160 (val)

/-- What `P1899.FirstAlike` and `P2030.SameRings` give, for a similarity z + a w and a factor t. -/
structure Tied (t : ℝ) (z a : ℂ) (m : ℕ) (v v' : SurfaceInput) : Prop where
  nodes : Shrunk t m v v'
  places : ∃ D D' V V', Toured v D V ∧ Toured v' D' V' ∧ SamePlaces z a m v v' (ringPath v D V) (ringPath v' D' V')

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {h : ℕ} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds} {m : ℕ}
  {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0}

/-- The caller (i,n) of y is the partner of the caller (i,n) of x (text of `P2114.Gap5_plan`). -/
theorem names_of (E : P2110.Env x y z a h ω u ω' h' l' w₀ m φ θ) (h0 : φ [] = []) (hne' : 0 < (mosaicRequests h).length) (p' : MosaicMarks) (i n : ℕ) : ∃ b, Encodable.encode b < m ∧
    TreeName (surfaceInput x ω) ((stages x h (ω,u) 0).addr i n) b ∧ TreeName (surfaceInput y ω') ((stages y h' (ω',p') 0).addr i n) (φ b) := by
  cases hri : (mosaicRequests h)[i]? with
  | none =>
    have hri' : (mosaicRequests h')[i]? = none := by
      rw [List.getElem?_eq_none_iff] at hri ⊢
      rwa [E.form.length]
    have a1 : (stages x h (ω,u) 0).addr i n = [] := by unfold Stage.addr Stage.req; show ((mosaicRequests h)[i]?.map _).getD [] = []; rw [hri]; rfl
    have a2 : (stages y h' (ω',p') 0).addr i n = [] := by unfold Stage.addr Stage.req; show ((mosaicRequests h')[i]?.map _).getD [] = []; rw [hri']; rfl
    have h1 := List.getElem?_eq_getElem hne'
    obtain ⟨r₀',h1'⟩ := E.partner h1
    obtain ⟨b,h2,h3,-⟩ := E.caller h1 h1' (Nat.zero_le _)
    rw [List.take_zero] at h3
    obtain rfl : b = [] := h3
    exact ⟨[],h2,by rw [a1]; exact (rfl : ([] : S12.Address) = []),by rw [a2]; exact h0⟩
  | some q =>
    obtain ⟨q',hq'⟩ := E.partner hri
    have hlen := (E.form.form i q q' hri hq').2.2
    rw [addr_eq (S := stages x h (ω,u) 0) hri,addr_eq (S := stages y h' (ω',p') 0) hq']
    obtain ⟨b,h1,h2,-,h3,-⟩ := E.caller hri hq' (min_le_right n q.address.length)
    refine ⟨b,h1,?_,?_⟩
    · rcases le_total n q.address.length with hn | hn
      · rwa [min_eq_left hn] at h2
      · rw [min_eq_right hn, List.take_length] at h2; rwa [List.take_of_length_le hn]
    · rcases le_total n q.address.length with hn | hn
      · rwa [min_eq_left hn] at h3
      · rw [min_eq_right hn, ← hlen, List.take_length] at h3; rwa [List.take_of_length_le (hlen ▸ hn)]
end

/-- The marks of one sample which are typical for the list h. -/
structure Typical {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (h : ℕ) (p : Ω × MosaicMarks) : Prop where
  fit : P2116.Fit x.primary p.1 p.2 h
  pt : P2113.Pt x.primary p h
  limits : LimitsAt x h p

theorem typical_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) (ex : K13.HasExploration (inputLaw x)) (h : ℕ) : ∀ᵐ q ∂(x.primary.law.prod mosaicMarkLaw), eventuallyAdmissible x.primary q.1 h q.2 → Typical x h q := by
  filter_upwards [P2116.fit_ae hT hF hx h, P2113.pt_ae hT hF hC h9 hx h, P2187.Gap4_of hT hF κ Ω x hx ex h] with q a b c hq
  exact ⟨a hq, b hq, c hq⟩

/-- **At an exact cut of tied surfaces a settled code has the transports of e.** -/
theorem links_transports (ev : EvenLimits1) (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (n1 : CriticalFK.P2069.Gap1) (n2 : CriticalFK.P2069.Gap2) (n4 : CriticalFK.P2069.Gap4) (n5 : CriticalFK.P2069.Gap5) :
    ForPairs fun x y _ _ t => ∀ (z a : ℂ) (Z : Finset ℂ), a ≠ 0 → ∀ U W : Window, Inside W U → ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
      ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), MeasurableSet G → (∀ p ∈ G, Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e p) →
      ∀ ρ, 0 < ρ → (∀ s ∈ Z, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) →
      ∀ m Γ, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, P1995.RootedLink t z a U W Z ρ m (fieldInput x r.1) (fieldInput y r.2)) →
      (∀ᵐ r ∂Γ, Tied t z a m (surfaceInput x r.1.1) (surfaceInput y r.2.1)) →
      ∃ N : Set (_ × MosaicMarks), MeasurableSet N ∧ (y.primary.law.prod mosaicMarkLaw) N = 0 ∧
        AtExact x y z a e G m Γ fun p ω' h' l' w₀ => (ω',(w₀,l')) ∉ N → ∀ c', Settled x y e.1 h' c' p (ω',(w₀,l')) → c'.transports = e.1.transports := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl hB
  obtain ⟨N1,m1,z1,a1⟩ := n1 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N2,m2,z2,a2⟩ := n2 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N4,m4,z4,a4⟩ := n4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N5,m5,z5,a5⟩ := n5 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N₀,s0,m0,z0⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_all_iff.2 fun h' : ℕ => typical_ae hT hF hC h9 hy.1 ey h'))
  refine ⟨N1 ∪ N2 ∪ N4 ∪ N5 ∪ N₀,(((m1.union m2).union m4).union m5).union m0,measure_union_null (measure_union_null (measure_union_null (measure_union_null z1 z2) z4) z5) z0,?_⟩
  have mx := Measure.ae_ae_of_ae_prod (typical_ae hT hF hC h9 hx.1 ex e.1.key.requests)
  have fx := hΓ.fst_ae (sample_ae hi hx.1 ((P2036.facts_sample hT hF hx.1).and ((live_ae hT hF hx.1).and ((P703.surface_marks hx.1).and ((P2135.Gap1_of hT hF κ Ω x hx.1 ex e.1 m).and
    ((P2136.Gap2_of hT hF κ Ω x hx.1 ex).and ((P2137.Gap3_of hT hF κ Ω x hx.1 ex).and ((P1860.fit_ae hT hF hx.1).and mx))))))))
  have fy := hΓ.snd_ae (sample_ae hi hy.1 ((P2036.facts_sample hT hF hy.1).and ((live_ae hT hF hy.1).and ((P2136.Gap2_of hT hF κ' Ω' y hy.1 ey).and ((P2137.Gap3_of hT hF κ' Ω' y hy.1 ey).and ((P1860.fit_ae hT hF hy.1).and
    ((P2080.Gap3_of hT hF hC h9 κ' Ω' y hy.1).and ((P2078.Gap1_of hT hF κ' Ω' y hy.1).and ((busy_ae hT hF (P1621.kind_of_surface hy.1)).and (P2103.Gap1_of hT hF hC h9 κ' Ω' y hy.1))))))))))
  filter_upwards [a1,a2,a4,a5,fx,fy,hl,hB] with r a1 a2 a4 a5 ⟨x1,x2,x3,x4,x5,x6,x7,x8⟩ ⟨y1,y2,y3,y4,y5,y6,y7,y8,y9⟩ hr ⟨B1,D,D',V,V',TV,TV',B2⟩
  filter_upwards [a1,a2,a4,a5,x4,P1867.fair_ae,x8] with u a1 a2 a4 a5 hu hfair u1 hGu hBl h' l' w₀ X hN c' S
  simp only [mem_union, not_or] at hN
  obtain ⟨⟨⟨⟨k1,k2⟩,k4⟩,k5⟩,k0⟩ := hN
  -- the point of x
  obtain ⟨bound,hb⟩ := (hg _ hGu).1.2.1
  have hbd : ∀ᶠ j in atTop, (r.1.1,u) ∈ finiteChartEvent x.primary e.1 bound j := hb
  have admx : eventuallyAdmissible x.primary r.1.1 e.1.key.requests u := hbd.mono fun j hj => hj.2.1
  replace u1 := u1 admx
  replace hu := hu (hg _ hGu).1.2.1 hBl
  -- the point of y
  obtain ⟨bound',hb'⟩ := S.stable
  have hbd' : ∀ᶠ j in atTop, (r.2.1,(w₀,l')) ∈ finiteChartEvent y.primary c' bound' j := hb'
  have hreq := S.requests
  have adm : eventuallyAdmissible y.primary r.2.1 h' (w₀,l') := hreq ▸ hbd'.mono fun j hj => hj.2.1
  have u1' : Typical y h' (r.2.1,(w₀,l')) := by
    by_contra hh
    exact k0 (s0 fun k => hh (k h' adm))
  have mw : mixed e r.2.1 l' w₀ w₀ = (r.2.1,(w₀,l')) := by
    unfold mixed
    have : mix (blockMarks e) w₀ w₀ = w₀ := by funext key; unfold mix; split_ifs <;> rfl
    rw [this]
  -- clocks, walks, rigid arcs, order
  obtain ⟨V1,q1,o1⟩ := a1 hGu hBl h' l' w₀ X
  obtain ⟨V2,q2,o2⟩ := a2 hGu hBl h' l' w₀ X
  obtain ⟨V4,q4,o4⟩ := a4 hGu hBl h' l' w₀ X
  obtain ⟨V5,q5,o5⟩ := a5 hGu hBl h' l' w₀ X
  replace o1 := o1 _ (mem_of_mem_nhds q1)
  replace o2 := o2 _ (mem_of_mem_nhds q2)
  replace o4 := o4 _ (mem_of_mem_nhds q4)
  replace o5 := o5 _ (mem_of_mem_nhds q5)
  rw [mw] at o1 o2 o4 o5
  have b1 := o1 k1 trivial
  have b2 := o2 k2 b1
  have b4 := o4 k4 ⟨b1,b2,adm⟩
  have b5 := o5 k5 ⟨b1,b2,adm,b4⟩
  have TT : Two x y e.1 h' (r.1.1,u) (r.2.1,(w₀,l')) := ⟨u1.fit,u1'.fit,hbd.mono fun j hj => hj.2,X.form,b1,b2,b4,b5,u1.pt,u1'.pt⟩
  -- the skeleton of the link
  obtain ⟨φ,θ,s1,s2,s3,s4⟩ := hr.link.skeleton
  have P : Partners m (reframe z a (surfaceInput x r.1.1)) (surfaceInput y r.2.1) φ θ := ⟨s1,s2,s3,s4⟩
  obtain ⟨j₀,hj₀⟩ := hbd.exists
  have hchart : ∀ k lo hi, Band (mosaicRequests e.1.key.requests) k lo hi → lo < hi := fun k lo hi h => chart_bands hj₀.2.1 h
  have hinj : Function.Injective (surfaceInput x r.1.1).2.1.1.1.2 := x3
  have fine := tree_fine x1 TV x2
  have fine' := tree_fine y1 TV' y2
  have E : P2110.Env x y z a e.1.key.requests r.1.1 u r.2.1 h' l' w₀ m φ θ :=
    ⟨ha,hinj,x7.1,y5.1,fine,fine',P,hBl,X.form,hj₀.1.1,X.shape,X.bands,X.pieces,X.jumps,X.callers,⟨x5.1,x5.2⟩,⟨y3.1,y3.2⟩,hu,y6,y7,y8,y9,
      fun k k' lo hi lo' hi' h _ e => fair_apart hfair (hchart _ _ _ h) e⟩
  have hφ : ∀ b, Encodable.encode b < m → φ b = b := fun b hb => partner_id E B2.cell hb
  have Q : Rims x y z a e.1.key.requests r.1.1 u r.2.1 m φ (ringPath (surfaceInput x r.1.1) D V) (ringPath (surfaceInput y r.2.1) D' V') (fun _ => id) := by
    refine ⟨fun d h1 h2 => ⟨rfl,rfl,strictMono_id.strictMonoOn _⟩,fun d h1 h2 c hc c' hc' hcc => ?_,fun d hd => rim_once y1 TV' hd,x6 D V TV _ u,y4 D' V' TV'⟩
    rw [hφ d h1]
    refine (pull E ?_).symm
    rw [image_image]
    refine image_congr fun s hs => (B2.ring d h1 ?_ s ⟨hc.1.trans hs.1,hs.2.trans hc'.2⟩).symm
    rcases h2 with rfl | ⟨b,n,k,τ,p,-,-,-,h3,h4⟩
    · exact .inl rfl
    · exact .inr ⟨p,h3,h4⟩
  have cl := clock_scaled E ht B1 B2.cell B2.kid
  have cp := cuts_same E Q B2.cell
  have hne : 0 < (mosaicRequests e.1.key.requests).length := requests_ne ⟨(x.primary.placement r.1.1 j₀).symm (OnePoint.infty : OnePoint ℂ)⟩ hj₀.2.1
  have names : ∀ i n, ∃ b, Encodable.encode b < m ∧ TreeName (surfaceInput x r.1.1) ((stages x e.1.key.requests (r.1.1,u) 0).addr i n) b ∧
      TreeName (surfaceInput y r.2.1) ((stages y h' (r.2.1,(w₀,l')) 0).addr i n) b := fun i n => by
    obtain ⟨b,h1,h2,h3⟩ := names_of E s1 hne (w₀,l') i n
    rw [hφ b h1] at h3; exact ⟨b,h1,h2,h3⟩
  have even := even_of TT x7.1 fine' u1.limits u1'.limits names fun f b l W hbm hW => ev t _ _ m θ _ _ _ _ _ _ ht fine fine' B1 cl cp f b l W hbm hW
  exact transports_eq TT (inv_pos.2 ht) even hreq (hbd'.mono fun j hj => hj.2)

end CriticalFK.P2286
#print axioms CriticalFK.P2286.links_transports
