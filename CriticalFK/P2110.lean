import CriticalFK.P2110Clock
import CriticalFK.P2110Fall
import CriticalFK.P2069Plan
import CriticalFK.P2078Limits
import CriticalFK.P2135
import CriticalFK.P2137

/-! P2110: **`P2069.Gap1`** (order of the cuts, limit): for almost every pair of samples there is an environment (`Env`, `Rims`) at every exact cut; then `Env.clock`. The null set is empty. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P701 P1621 P1622 P598 P1998 P1995 P2067 P2069

/-- Bands of a chart. -/
theorem chart_bands {X : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} (H : finiteMosaicAdmissible X P h m) {k : ℕ} {lo hi : ℚ} (hb : Band (mosaicRequests h) k lo hi) : lo < hi := by
  obtain ⟨i,r,hr,ht⟩ := hb
  have hv := H.2.1 _ (List.mem_of_getElem? (P1159.piece_at (x := X) (P := P) (m := m) hr))
  suffices h : (MosaicTime.mark lo hi k).Interior m from h.2.1
  unfold MosaicPiece.Valid at hv
  rw [P562.readMosaicPiece_request] at hv
  obtain ⟨-,-,-,hv⟩ := hv
  cases r <;> simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
  · rcases ht with rfl | rfl
    · exact hv.1.1
    · exact hv.2.1.1
  · rcases ht with rfl | rfl
    · exact hv.2.1
    · exact hv.2.2.1
  · rcases ht with rfl | rfl
    · exact hv.1
    · exact hv.2.1
  · subst ht; exact hv.1.1

/-- Fair marks have different places. -/
theorem fair_apart {u : MosaicMarks} (hf : P1867.Fair u) {k k' : ℕ} {lo hi lo' hi' : ℚ} (h : lo < hi) (e : mosaicTime u (.mark lo hi k) = mosaicTime u (.mark lo' hi' k')) : k = k' := by
  by_contra hk
  refine hf k k' hk ((lo' - lo) / (hi - lo)) ((hi' - lo') / (hi - lo)) ?_
  have h0 : (hi : ℝ) - lo ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h.ne')
  have e' : (lo:ℝ) + ((hi:ℝ)-(lo:ℝ)) * u.1 (4, [], k) = (lo':ℝ) + ((hi':ℝ)-(lo':ℝ)) * u.1 (4, [], k') := e
  push_cast
  field_simp
  linarith

/-- **`P2069.Gap1`** from the three pieces about one surface. -/
theorem clock_near (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (g1 : CriticalFK.P2067.Gap2) (g2 : CriticalFK.P1996.Gap3) (g3 : CriticalFK.P2068.Gap1) : CriticalFK.P2069.Gap1 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  refine ⟨∅,.empty,measure_empty,?_⟩
  have fx := hΓ.fst_ae (sample_ae hi hx.1 ((P2036.facts_sample hT hF hx.1).and ((live_ae hT hF hx.1).and ((P703.surface_marks hx.1).and ((P2135.Gap1_of hT hF κ Ω x hx.1 ex e.1 m).and
    ((g1 κ Ω x hx.1 ex).and ((P2137.Gap3_of hT hF κ Ω x hx.1 ex).and (P1860.fit_ae hT hF hx.1))))))))
  have fy := hΓ.snd_ae (sample_ae hi hy.1 ((P2036.facts_sample hT hF hy.1).and ((live_ae hT hF hy.1).and ((g1 κ' Ω' y hy.1 ey).and ((P2137.Gap3_of hT hF κ' Ω' y hy.1 ey).and ((P1860.fit_ae hT hF hy.1).and
    ((g2 κ' Ω' y hy.1).and ((P2078.Gap1_of hT hF κ' Ω' y hy.1).and ((busy_ae hT hF (P1621.kind_of_surface hy.1)).and (g3 κ' Ω' y hy.1))))))))))
  filter_upwards [fx,fy,hl] with r ⟨x1,x2,x3,x4,x5,x6,x7⟩ ⟨y1,y2,y3,y4,y5,y6,y7,y8,y9⟩ hr
  filter_upwards [x4,P1867.fair_ae] with u hu hfair hGu hB h' l' w₀ X
  replace hu := hu (hg _ hGu).1.2.1 hB
  obtain ⟨D,D',R,R',N1,N2,hroot⟩ := hr.start
  obtain ⟨V,TV⟩ := toured R N1
  obtain ⟨V',TV'⟩ := toured R' N2
  change Toured (surfaceInput x r.1.1) D V at TV
  change Toured (surfaceInput y r.2.1) D' V' at TV'
  obtain ⟨φ,θ,s1,s2,s3,s4⟩ := hr.link.skeleton
  have P : Partners m (reframe z a (surfaceInput x r.1.1)) (surfaceInput y r.2.1) φ θ := ⟨s1,s2,s3,s4⟩
  have hchart : marksHaveShape (mosaicRequests e.1.key.requests) u ∧ ∀ k lo hi, Band (mosaicRequests e.1.key.requests) k lo hi → lo < hi := by
    obtain ⟨bound,hb⟩ := (hg _ hGu).1.2.1
    obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop, (r.1.1,u) ∈ finiteChartEvent x.primary e.1 bound j from hb).exists
    exact ⟨hj.1.1,fun k lo hi h => chart_bands hj.2.1 h⟩
  have hinj : Function.Injective (surfaceInput x r.1.1).2.1.1.1.2 := x3
  have E : Env x y z a e.1.key.requests r.1.1 u r.2.1 h' l' w₀ m φ θ :=
    ⟨ha,hinj,x7.1,y5.1,tree_fine x1 TV x2,tree_fine y1 TV' y2,P,hB,X.form,hchart.1,X.shape,X.bands,X.pieces,X.jumps,X.callers,⟨x5.1,x5.2⟩,⟨y3.1,y3.2⟩,hu,y6,y7,y8,y9,
      fun k k' lo hi lo' hi' h _ e => fair_apart hfair (hchart.2 _ _ _ h) e⟩
  have rims : ∀ d, ∃ g, Encodable.encode d < m → Whole' (surfaceInput x r.1.1) m d → RingMatch (fun c => (P1991.move z a ha).symm (ringPath (surfaceInput x r.1.1) D V d c)) (ringPath (surfaceInput y r.2.1) D' V' (φ d)) g := fun d => by
    by_cases h : Encodable.encode d < m ∧ Whole' (surfaceInput x r.1.1) m d
    · obtain ⟨g,hg⟩ := rings_match x1 y1 TV TV' ha hinj hroot P d h.1 h.2
      exact ⟨g,fun _ _ => hg⟩
    · exact ⟨id,fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
  choose H hH using rims
  have Q : Rims x y z a e.1.key.requests r.1.1 u r.2.1 m φ (ringPath (surfaceInput x r.1.1) D V) (ringPath (surfaceInput y r.2.1) D' V') H := by
    refine ⟨fun d h1 h2 => ⟨(hH d h1 h2).zero,(hH d h1 h2).one,(hH d h1 h2).mono⟩,fun d h1 h2 c hc c' hc' hcc => ?_,fun d hd => rim_once y1 TV' hd,x6 D V TV _ u,y4 D' V' TV'⟩
    rw [(hH d h1 h2).arcs c hc c' hc' hcc, ← P1991.move_coe ha]
    ext p
    simp only [mem_image, mem_preimage]
    exact exists_congr fun s => and_congr_right fun _ => (P1991.move z a ha).toEquiv.symm_apply_eq
  obtain ⟨V₀,hV,hV'⟩ := (E.clock Q (blockMarks e)).exists_mem
  exact ⟨V₀,hV,fun w hw _ _ => hV' w hw⟩

end CriticalFK.P2110
#print axioms CriticalFK.P2110.clock_near
