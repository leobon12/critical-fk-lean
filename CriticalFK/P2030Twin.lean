import CriticalFK.P2030Defs
import CriticalFK.P2066
import CriticalFK.P1995Use
import CriticalFK.P204

/-! P2030: **one chart for both surfaces, from its pieces** (`tied_from`). `P1995.Gap1` gives the sets E m, `Cuts` the common list of requests and the new marks; `P1995.Gap4`, `Gap5`, `Gap6`, used for (x,x) and for (x,y), give codes
c₁, c₂ which are normal, separable and good; `SameKeys` and `SameTransports` give c₁ = c₂. The coupling Λ is the sum over chart types and ranks of the images of Γ × marks, on the Borel sets where the chart is common. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2030
open S15 I01 P701 P557 P598 P1899
open P1602 hiding Full SliceAlike SharedSlices PooledShells
open P1622 (Couples samples)
open P1995 (Exact Settled SameForm mixed mix blockMarks)

theorem mix_self (K : Set ℕ) (w : Seeds) : mix K w w = w := by funext key; unfold mix; split_ifs <;> rfl

theorem image_id_one (K : Set ℂ) : (fun w : ℂ => 0 + 1 * w) '' K = K := by simp

section Pair
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c : GridCode}

/-- **Pairs of points with a common chart are a Borel set.** -/
theorem chart_measurable (hx : IsSurface .free x) (hy : IsSurface .free y) (e : LocalChartType) : MeasurableSet {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) | OneChart c x y e q} := by
  have h1 := P1994.good_measurable hx .marks (band_compact c) (points (shellInner c)) e
  have h2 := P1994.good_measurable hy .marks protoBand_compact (points innerWindow) e
  have ha := size_ne c
  obtain ⟨B,hB⟩ := P1625.affine_homeo (shellShift c) ha
  have h3 : ∀ (b : Fin e.1.blocks) k, MeasurableSet {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) | wholePiece y e.1 b q.2 k = affineSphere (shellShift c) (size c) ⁻¹' wholePiece x e.1 b q.1 k} := fun b k => by
    have m1 : Measurable fun q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) => P591.placesOf (wholePiece y e.1 b q.2 k) := (P1995.whole_places hy e.1 b k).comp measurable_snd
    have m2 : Measurable fun q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) => P591.placesOf (affineSphere (shellShift c) (size c) ⁻¹' wholePiece x e.1 b q.1 k) := by
      refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
      have m3 : Measurable fun q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) => P591.placesOf (wholePiece x e.1 b q.1 k) := (P1995.whole_places hx e.1 b k).comp measurable_fst
      have : (fun q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) => P591.placesOf (affineSphere (shellShift c) (size c) ⁻¹' wholePiece x e.1 b q.1 k) i) ⁻¹' {true} =
          ⋃ i', {q | ballUnion i' ⊆ affineSphere (shellShift c) (size c) '' ballUnion i} ∩ {q | P591.placesOf (wholePiece x e.1 b q.1 k) i' = true} := by
        ext q
        simp only [mem_preimage, mem_singleton_iff, P591.placesOf, decide_eq_true_eq, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact P1625.meets_moved _ ha _ i
      rw [this]
      exact .iUnion fun i' => (MeasurableSet.const _).inter (((measurable_pi_apply i').comp m3) (measurableSet_singleton true))
    convert measurableSet_eq_fun m1 m2 using 1
    ext q
    refine ⟨fun h => congrArg _ h,fun h => P1995.places_inj (P1995.limit_closed _) ?_ h⟩
    rw [← hB]; exact (P1995.limit_closed _).preimage B.continuous
  have : {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks) | OneChart c x y e q} = (Prod.fst ⁻¹' {p | Good .marks x (shellBandOf c) (points (shellInner c)) e p}) ∩
      ((Prod.snd ⁻¹' {p | Good .marks y protoBand (points innerWindow) e p}) ∩ ⋂ b, ⋂ k, {q | wholePiece y e.1 b q.2 k = affineSphere (shellShift c) (size c) ⁻¹' wholePiece x e.1 b q.1 k}) := by
    ext q; simp only [OneChart, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [this]
  exact (measurable_fst h1).inter ((measurable_snd h2).inter (.iInter fun b => .iInter fun k => h3 b k))

/-- The chart settled at an exact cut is good. -/
theorem good_of {z a : ℂ} {K : Set ℂ} {W : Window} {e : LocalChartType} {p : Ω × MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds} {c' : FiniteChartCode} {b' : Fin c'.blocks}
    (hp : Good .marks x ((fun w => z + a * w) '' K) (points (P1998.seen z a W)) e p) (hE : Exact x y z a e p ω' h' l' w₀) (hS : Settled x y e.1 h' c' p (ω',(w₀,l')))
    (h1 : c'.Separable) (h3 : BlockProtects .marks y c' b' K (ω',(w₀,l'))) (h4 : PlacesInside (points W) (blockPlaces .marks y c' b' (ω',(w₀,l')))) : Good .marks y K (points W) ⟨c',b'⟩ (ω',(w₀,l')) := by
  obtain rfl := hS.requests
  exact ⟨⟨h1,hS.stable,h3⟩,P1995.reservoir_of hE.form hS.groups hp.2.1,h4⟩

/-- **The common chart at a common cut.** -/
theorem chart_of {e : LocalChartType} {p : Ω × MosaicMarks} {ω' : Ω'} {h' : ℕ} {l l' : List ℕ} {w w' : Seeds} {c₁ c₂ : FiniteChartCode} (hB : BothCut c x y e p ω' h' l w l' w')
    (h1 : Settled x x e.1 h' c₁ p (p.1,(w,l))) (h2 : Settled x y e.1 h' c₂ p (ω',(w',l'))) (hk : c₁.key.marks = c₂.key.marks) (ht : c₁.transports = c₂.transports) :
    c₂ = c₁ ∧ ∀ (b : Fin c₁.blocks) (k : ℕ), wholePiece y c₁ b (ω',(w',l')) k = affineSphere (shellShift c) (size c) ⁻¹' wholePiece x c₁ b (p.1,(w,l)) k := by
  have e1 : c₂ = c₁ := by
    obtain ⟨⟨q₁,k₁⟩,g₁,p₁,t₁,r₁⟩ := c₁
    obtain ⟨⟨q₂,k₂⟩,g₂,p₂,t₂,r₂⟩ := c₂
    obtain rfl : k₁ = k₂ := hk
    obtain rfl : t₁ = t₂ := ht
    obtain rfl : q₁ = q₂ := h1.requests.trans h2.requests.symm
    obtain rfl : g₁ = g₂ := h1.groups.trans h2.groups.symm
    obtain rfl : p₁ = p₂ := h1.ports.trans h2.ports.symm
    obtain rfl : r₁ = r₂ := h1.rows.trans h2.rows.symm
    rfl
  refine ⟨e1,fun b k => ?_⟩
  rw [P1995.whole_piece, P1995.whole_piece, h1.requests]
  cases (c₁.groups.getD b.val [])[k]? with
  | none => rfl
  | some j =>
    simp only [Option.map_some, Option.getD_some]
    rw [hB.two.pieces j, hB.one.pieces j, affine_id, preimage_id]

/-- Marks which keep a density avoid null sets of points. -/
theorem keep_null {f : Seeds → Seeds} (hf : Keeps f) {N : Set (Pt Ω)} (hN : MeasurableSet N) (h : ptLaw x N = 0) : ∀ᵐ s ∂surfaceLaw .marks x, ∀ l, ∀ᵐ w ∂seedsLaw,
    (∀ key, f w key ∈ Ioo (0 : ℝ) 1) → (s,(f w,l)) ∉ N := by
  have := P599.marks_sfinite
  filter_upwards [Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h)] with s hs l
  exact hf.null {w | (s,(w,l)) ∈ N} ((by fun_prop : Measurable fun w : Seeds => (s,(w,l))) hN) (measure_eq_zero_iff_ae_notMem.2 (P2068.marks_ae.1 hs l))

end Pair

/-- **Almost every sample is linked with itself.** -/
theorem self_ae (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (H : P1860.CutInputs) {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} (hx : IsSurface .free x) (ex : K13.HasExploration (I01.inputLaw x)) (U W : Window) (m : ℕ) :
    ∀ᵐ s ∂surfaceLaw .marks x, P1995.RootedLink 1 0 1 U W ∅ 1 m (fieldInput x s) (fieldInput x s) := by
  obtain ⟨q,hq⟩ := ex
  have iq := hq.markov
  have p3 := (hi _ Ω x hx .marks (by decide)).2.2.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 (hi _ Ω x hx .marks (by decide)).1
  have h1 : ∀ᵐ v ∂fieldInputLaw .marks x, ∃ D, K13.Realizes v.1 D ∧ ∀ n, K13.Met D.1 n → P1860.NiceFan D.1 n := by
    have h2 := (P1995.joint_shown hi hx hq).and (P1995.joint_nice H hi hx hq)
    filter_upwards [Measure.ae_ae_of_ae_compProd h2] with v h3
    obtain ⟨D,hD⟩ := h3.exists
    exact ⟨D,hD⟩
  filter_upwards [ae_of_ae_map p3 h1,P2067.sample_ae hi hx (P2067.live_ae hT hF hx)] with s ⟨D,h2,h3⟩ h4
  exact link_refl (fun a => (h4 a).imp fun _ h => h.1) h2 h3

theorem pt_ae (hi : CriticalFK.I01.FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x) {A : Ω → Prop} (h : ∀ᵐ ω ∂x.primary.law, A ω) :
    ∀ᵐ p ∂ptLaw x, A p.1.1 := by
  have := P599.marks_sfinite
  exact Measure.quasiMeasurePreserving_fst.ae (P2067.sample_ae hi hx h)

theorem cube_measurable {f : Seeds → Seeds} (hf : Measurable f) : MeasurableSet {w | ∀ key, f w key ∈ Ioo (0 : ℝ) 1} := by
  have : {w | ∀ key, f w key ∈ Ioo (0 : ℝ) 1} = ⋂ key, (fun w => f w key) ⁻¹' Ioo 0 1 := by ext w; simp
  rw [this]
  exact .iInter fun key => ((measurable_pi_apply key).comp hf) measurableSet_Ioo

/-- **`TiedGap5` from its pieces.** -/
theorem tied_from (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (H : P1860.CutInputs)
    (g1 : CriticalFK.P1995.Gap1) (g4 : CriticalFK.P1995.Gap4) (g5 : CriticalFK.P1995.Gap5) (g6 : CriticalFK.P1995.Gap6)
    (k1 : Cuts) (k2 : SameKeys) (k3 : SameTransports) : TiedGap5 := by
  intro Ω Ω' _ _ _ _ x y T T' F F' L N hx hy s ex hv c i hc hl hs e G he hG hg
  rcases G.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅,fun _ => ⟨.empty,subset_rfl⟩,.of_forall fun _ h => h.elim,fun S ρ _ m Γ _ _ => ⟨0,⟨inferInstance,?_,?_⟩,?_,?_,by simp⟩⟩
    · rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _
    · rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _
    · rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _
    · simp
  replace he := he hne
  have sf := P599.marks_sfinite
  have ey : K13.HasExploration (I01.inputLaw y) := by
    obtain ⟨q,hq⟩ := ex
    exact ⟨q,by rw [show I01.inputLaw y = I01.inputLaw x from s]; exact hq⟩
  obtain ⟨E,e1,e2,e3⟩ := g1 .free Ω x T F L hx ex e.1 G hG fun p hp => (hg p hp).1.2.1
  obtain ⟨f,g,hfg,cuts⟩ := k1 e i he
  refine ⟨E,e1,e2,fun S ρ hS m Γ hΓ hR => ?_⟩
  have fin := hΓ.finite
  -- the two uses of the finished pieces
  have hscale := P1836.scale_atTop hx.1
  have rx : Tendsto (fun j => x.primary.scale j / x.primary.scale j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((hscale.eventually_gt_atTop 0).mono fun j hj => (div_self hj.ne').symm)
  have ry : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 (ratio i)) :=
    tendsto_const_nhds.congr' ((hscale.eventually_gt_atTop 0).mono fun j hj => by dsimp only; rw [hs j]; unfold ratio; field_simp)
  have vx : ∃ V : P1621.ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads x L := hv.imp fun V h => ⟨h.1,h.2.1,h.2.1⟩
  have good1 : ∀ p ∈ G, Good .marks x ((fun w : ℂ => 0 + 1 * w) '' shellBandOf c) (points (P1998.seen 0 1 (shellInner c))) e p := by
    rw [image_id_one, P1998.seen_one]; exact hg
  have good2 : ∀ p ∈ G, Good .marks x ((fun w : ℂ => shellShift c + size c * w) '' protoBand) (points (P1998.seen (shellShift c) (size c) innerWindow)) e p := by
    rw [seen_inner]; exact hg
  have inU : Inside (shellInner c) ⊤ := ⟨shell_compact c,fun _ _ => trivial⟩
  let Γ₁ : Measure ((Ω × S10.WallSample) × (Ω × S10.WallSample)) := Γ.map fun r => (r.1,r.1)
  have mΓ : Measurable fun r : (Ω × S10.WallSample) × (Ω' × S10.WallSample) => (r.1,r.1) := measurable_fst.prodMk measurable_fst
  have hΓ₁ : Couples (surfaceLaw .marks x) (surfaceLaw .marks x) Γ₁ := by
    refine ⟨Measure.isFiniteMeasure_map _ _,?_,?_⟩
    · rw [Measure.map_map measurable_fst mΓ]; exact hΓ.left
    · rw [Measure.map_map measurable_snd mΓ]; exact hΓ.left
  have hl₁ : ∀ᵐ r ∂Γ₁, P1995.RootedLink 1 0 1 ⊤ (shellInner c) ∅ 1 m (fieldInput x r.1) (fieldInput x r.2) := by
    have := P1622.walls_standard
    have hd : MeasurableEmbedding fun s : Ω × S10.WallSample => (s,s) := P204.measurableEmbedding_graph fun ⦃t⦄ a => a
    have h0 : Γ₁ = (Γ.map Prod.fst).map fun s => (s,s) := (Measure.map_map hd.measurable measurable_fst).symm
    rw [h0, hd.ae_map_iff]
    exact hΓ.left.ae_le (self_ae hi hT hF H hx.1 ex ⊤ (shellInner c) m)
  have hl₂ : ∀ᵐ r ∂Γ, P1995.RootedLink (ratio i) (shellShift c) (size c) (disk 4) innerWindow S ρ m (fieldInput x r.1) (fieldInput y r.2) := hR.mono fun _ h => h.rooted
  have one : (0 : ℝ) < 1 := one_pos
  have ht : 0 < ratio i := by positivity
  obtain ⟨N4,m4,n4,o4⟩ := g4 .free .free Ω Ω x x T T F F L L 1 hx hx ex ex vx one rx 0 1 ∅ one_ne_zero ⊤ (shellInner c) inU _ (band_compact c) (band_sub c) e G hG good1 1 one (by simp) m Γ₁ hΓ₁ hl₁
  obtain ⟨N5,m5,n5,o5⟩ := g5 .free .free Ω Ω x x T T F F L L 1 hx hx ex ex vx one rx 0 1 ∅ one_ne_zero ⊤ (shellInner c) inU _ (band_compact c) (band_sub c) e G hG good1 1 one (by simp) m Γ₁ hΓ₁ hl₁ he
  obtain ⟨N6,m6,n6,o6⟩ := g6 .free .free Ω Ω x x T T F F L L 1 hx hx ex ex vx one rx 0 1 ∅ one_ne_zero ⊤ (shellInner c) inU _ (band_compact c) (band_sub c) e G hG good1 1 one (by simp) m Γ₁ hΓ₁ hl₁
  obtain ⟨M4,m4',n4',o4'⟩ := g4 .free .free Ω Ω' x y T T' F F' L N (ratio i) hx hy ex ey hv ht ry (shellShift c) (size c) S (size_ne c) (disk 4) innerWindow inner_inside _ protoBand_compact band_inner e G hG good2 ρ hS.1 hS.2 m Γ hΓ hl₂
  obtain ⟨M5,m5',n5',o5'⟩ := g5 .free .free Ω Ω' x y T T' F F' L N (ratio i) hx hy ex ey hv ht ry (shellShift c) (size c) S (size_ne c) (disk 4) innerWindow inner_inside _ protoBand_compact band_inner e G hG good2 ρ hS.1 hS.2 m Γ hΓ hl₂ he
  obtain ⟨M6,m6',n6',o6'⟩ := g6 .free .free Ω Ω' x y T T' F F' L N (ratio i) hx hy ex ey hv ht ry (shellShift c) (size c) S (size_ne c) (disk 4) innerWindow inner_inside _ protoBand_compact band_inner e G hG good2 ρ hS.1 hS.2 m Γ hΓ hl₂
  obtain ⟨N7,M7,⟨m7,n7⟩,⟨m7',n7'⟩,o7⟩ := k2 Ω Ω' x y T T' F F' L N hx hy s ex hv c i hc hl hs e G he hG hg S ρ hS m Γ hΓ hR
  obtain ⟨N8,M8,⟨m8,n8⟩,⟨m8',n8'⟩,o8⟩ := k3 Ω Ω' x y T T' F F' L N hx hy s ex hv c i hc hl hs e G he hG hg S ρ hS m Γ hΓ hR
  have o1 := cuts Ω Ω' x y T T' F F' L N hx hy s ex hv c i hc hl hs e G he hG hg S ρ hS m Γ hΓ hR rfl rfl
  unfold P1995.AtExact at o4 o5 o6 o4' o5' o6'
  replace o4 := ae_of_ae_map mΓ.aemeasurable o4
  replace o5 := ae_of_ae_map mΓ.aemeasurable o5
  replace o6 := ae_of_ae_map mΓ.aemeasurable o6
  dsimp only at o4 o5 o6
  let NN := N4 ∪ N5 ∪ N6 ∪ N7 ∪ N8
  let MM := M4 ∪ M5 ∪ M6 ∪ M7 ∪ M8
  have mN : MeasurableSet NN := (((m4.union m5).union m6).union m7).union m8
  have mM : MeasurableSet MM := (((m4'.union m5').union m6').union m7').union m8'
  have nN : (x.primary.law.prod mosaicMarkLaw) NN = 0 := measure_union_null (measure_union_null (measure_union_null (measure_union_null n4 n5) n6) n7) n8
  have nM : (y.primary.law.prod mosaicMarkLaw) MM = 0 := measure_union_null (measure_union_null (measure_union_null (measure_union_null n4' n5') n6') n7') n8'
  -- the coupling
  let R := (Ω × S10.WallSample) × (Ω' × S10.WallSample)
  let Ψ : LocalChartType × List ℕ → R × MosaicMarks → Pt Ω × Pt Ω' := fun j q =>
    ((q.1.1,(f j.1.1.key.requests q.2.1,q.2.2)),(q.1.2,(g j.1.1.key.requests q.2.1,j.2)))
  have hΨ : ∀ j, Measurable (Ψ j) := fun j => by
    have h1 := (hfg j.1.1.key.requests).1.measurable
    have h2 := (hfg j.1.1.key.requests).2.measurable
    exact (measurable_fst.fst.prodMk ((h1.comp measurable_snd.fst).prodMk measurable_snd.snd)).prodMk (measurable_fst.snd.prodMk ((h2.comp measurable_snd.fst).prodMk measurable_const))
  let C : LocalChartType → Set (Pt Ω × Pt Ω') := fun e' => {q | (P1629.Normal e'.1 ∧ SameNames e.1.key.requests e'.1.key.requests) ∧ OneChart c x y e' (ptChart q.1,ptChart q.2)}
  have hC : ∀ e', MeasurableSet (C e') := fun e' => by
    have h1 : Measurable fun q : Pt Ω × Pt Ω' => (ptChart q.1,ptChart q.2) :=
      (measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd)
    exact (MeasurableSet.const _).inter (h1 (chart_measurable hx.1 hy.1 e'))
  let A : LocalChartType × List ℕ → Set (R × MosaicMarks) := fun j =>
    ({q | (q.1.1.1,q.2) ∈ E m} ∩ {q | (∀ key, f j.1.1.key.requests q.2.1 key ∈ Ioo (0 : ℝ) 1) ∧ ∀ key, g j.1.1.key.requests q.2.1 key ∈ Ioo (0 : ℝ) 1}) ∩ Ψ j ⁻¹' C j.1
  have hA : ∀ j, MeasurableSet (A j) := fun j => by
    have h1 : Measurable fun q : R × MosaicMarks => (q.1.1.1,q.2) := measurable_fst.fst.fst.prodMk measurable_snd
    have h2 : Measurable fun q : R × MosaicMarks => q.2.1 := measurable_snd.fst
    exact ((h1 (e1 m).1).inter (h2 ((cube_measurable (hfg j.1.1.key.requests).1.measurable).inter (cube_measurable (hfg j.1.1.key.requests).2.measurable)))).inter (hΨ j (hC j.1))
  let Λ₀ : Measure (Pt Ω × Pt Ω') := Measure.sum fun j => ((Γ.prod mosaicMarkLaw).restrict (A j)).map (Ψ j)
  have null : ∀ M, MeasurableSet M → (Λ₀ M = 0 ↔ ∀ j, ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, (r,u) ∉ Ψ j ⁻¹' M ∩ A j) := fun M hM => by
    rw [Measure.sum_apply_eq_zero' hM]
    refine forall_congr' fun j => ?_
    rw [Measure.map_apply (hΨ j) hM, Measure.restrict_apply (hΨ j hM), Measure.measure_prod_null ((hΨ j hM).inter (hA j))]
    exact eventually_congr (.of_forall fun r => measure_eq_zero_iff_ae_notMem)
  have t1 : Λ₀.toFinite ≪ Λ₀ := toFinite_absolutelyContinuous _
  have t2 : Λ₀ ≪ Λ₀.toFinite := absolutelyContinuous_toFinite _
  have ms : Measurable (samples (Ω := Ω) (Ω' := Ω')) := measurable_fst.fst.prodMk measurable_snd.fst
  -- points of x
  have acx : Λ₀.map Prod.fst ≪ ptLaw x := by
    refine Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_
    rw [Measure.map_apply measurable_fst hM, null _ (measurable_fst hM)]
    intro j
    filter_upwards [hΓ.fst_ae (keep_null (hfg j.1.1.key.requests).1 hM h0)] with r h
    exact P2068.marks_ae.2 fun l => (h l).mono fun w hw hq => hw hq.2.1.2.1 hq.1
  refine ⟨Λ₀.toFinite,⟨inferInstance,(t1.map measurable_fst).trans acx,(t1.map measurable_snd).trans ?_⟩,(t1.map ms).trans ?_,?_,?_⟩
  · -- points of y
    refine Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_
    rw [Measure.map_apply measurable_snd hM, null _ (measurable_snd hM)]
    intro j
    filter_upwards [hΓ.snd_ae (keep_null (hfg j.1.1.key.requests).2 hM h0)] with r h
    exact P2068.marks_ae.2 fun l => (h j.2).mono fun w hw hq => hw hq.2.1.2.2 hq.1
  · -- samples
    refine Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_
    rw [Measure.map_apply ms hM, null _ (ms hM)]
    intro j
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with r h
    exact .of_forall fun u hq => h hq.1
  · -- every good sample is reached
    refine Measure.AbsolutelyContinuous.trans ?_ (t2.map ms)
    refine Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_
    rw [Measure.map_apply ms hM, null _ (ms hM)] at h0
    rw [Measure.restrict_apply hM, measure_eq_zero_iff_ae_notMem]
    have h1 : Measurable (ptChart (Ω := Ω)) := measurable_fst.fst.prodMk measurable_snd
    have h1' : Measurable (ptChart (Ω := Ω')) := measurable_fst.fst.prodMk measurable_snd
    have v1 : ∀ᵐ r ∂Γ, ∀ h' : ℕ, ∀ l, ∀ᵐ w ∂seedsLaw, (∀ key, f h' w key ∈ Ioo (0 : ℝ) 1) → (r.1.1,(f h' w,l)) ∉ NN :=
      ae_all_iff.2 fun h' => hΓ.fst_ae (keep_null (hfg h').1 (h1 mN) (P1995.null_pt hi hx.1 mN nN))
    have v2 : ∀ᵐ r ∂Γ, ∀ h' : ℕ, ∀ l, ∀ᵐ w ∂seedsLaw, (∀ key, g h' w key ∈ Ioo (0 : ℝ) 1) → (r.2.1,(g h' w,l)) ∉ MM :=
      ae_all_iff.2 fun h' => hΓ.snd_ae (keep_null (hfg h').2 (h1' mM) (P1995.null_pt hi hy.1 mM nM))
    filter_upwards [o1,o4,o5,o6,o4',o5',o6',o7,o8,v1,v2,ae_all_iff.2 h0,hΓ.fst_ae (P1995.null_at hi hx.1 (e3 m))] with r o1 o4 o5 o6 o4' o5' o6' o7 o8 v1 v2 h0 b1
    rintro ⟨hr,hu⟩
    refine hu (measure_eq_zero_iff_ae_notMem.2 ?_)
    have w1 : ∀ᵐ u ∂mosaicMarkLaw, ∀ h' : ℕ, (∀ key, f h' u.1 key ∈ Ioo (0 : ℝ) 1) → (r.1.1,(f h' u.1,u.2)) ∉ NN :=
      P2068.marks_ae.2 fun l => ae_all_iff.2 fun h' => v1 h' l
    have w2 : ∀ᵐ u ∂mosaicMarkLaw, ∀ (h' : ℕ) (l' : List ℕ), (∀ key, g h' u.1 key ∈ Ioo (0 : ℝ) 1) → (r.2.1,(g h' u.1,l')) ∉ MM :=
      P2068.marks_ae.2 fun l => ae_all_iff.2 fun h' => ae_all_iff.2 fun l' => v2 h' l'
    filter_upwards [o1,o4,o5,o6,o4',o5',o6',o7,o8,w1,w2,ae_all_iff.2 h0,b1] with u o1 o4 o5 o6 o4' o5' o6' o7 o8 w1 w2 h0 b1 hE
    have hG' : (r.1.1,u) ∈ G := (e1 m).2 hE
    have hb := b1 hE
    obtain ⟨h',l',B⟩ := o1 hG' hb
    have a1 := w1 h' B.one.cube
    have a2 := w2 h' l' B.two.cube
    simp only [NN, MM, mem_union, not_or] at a1 a2
    obtain ⟨⟨⟨⟨a4,a5⟩,a6⟩,a7⟩,a8⟩ := a1
    obtain ⟨⟨⟨⟨b4,b5⟩,b6⟩,b7⟩,b8⟩ := a2
    have sx : ∀ l w, mixed e r.1.1 l w w = (r.1.1,(w,l)) := fun l w => by unfold mixed; rw [mix_self]
    have sy : ∀ l w, mixed e r.2.1 l w w = (r.2.1,(w,l)) := fun l w => by unfold mixed; rw [mix_self]
    obtain ⟨V4,q4,s4⟩ := o4 hG' hb h' u.2 _ B.one
    obtain ⟨V6,q6,s6⟩ := o6 hG' hb h' u.2 _ B.one
    obtain ⟨V4',q4',s4'⟩ := o4' hG' hb h' l' _ B.two
    obtain ⟨V6',q6',s6'⟩ := o6' hG' hb h' l' _ B.two
    replace s4 := s4 _ (mem_of_mem_nhds q4)
    replace s6 := s6 _ (mem_of_mem_nhds q6)
    replace s4' := s4' _ (mem_of_mem_nhds q4')
    replace s6' := s6' _ (mem_of_mem_nhds q6')
    have s5 := o5 hG' hb h' u.2 _ B.one (f h' u.1)
    have s5' := o5' hG' hb h' l' _ B.two (g h' u.1)
    rw [sx] at s4 s5 s6
    rw [sy] at s4' s5' s6'
    obtain ⟨c₁,S1⟩ := s4 a4
    obtain ⟨c₂,S2⟩ := s4' b4
    obtain ⟨rfl,whole⟩ := chart_of B S1 S2 (o7 hG' hb h' _ _ _ _ B a7 b7 c₁ c₂ S1 S2) (o8 hG' hb h' _ _ _ _ B a8 b8 c₁ c₂ S1 S2)
    have hbl : e.2.val < c₂.blocks := by unfold FiniteChartCode.blocks; rw [S1.rows]; exact e.2.isLt
    obtain ⟨p0,p1,-⟩ := s5 a5 c₂ S1
    obtain ⟨p3,p4⟩ := s6 a6 c₂ S1 ⟨e.2.val,hbl⟩ rfl
    obtain ⟨p3',p4'⟩ := s6' b6 c₂ S2 ⟨e.2.val,hbl⟩ rfl
    have G1 := good_of (good1 _ hG') B.one S1 p1 p3 p4
    have G2 := good_of (good2 _ hG') B.two S2 p1 p3' p4'
    refine h0 (⟨c₂,⟨e.2.val,hbl⟩⟩,l') ⟨hr,⟨hE,?_⟩,?_⟩
    · change (∀ key, f c₂.key.requests u.1 key ∈ Ioo (0 : ℝ) 1) ∧ ∀ key, g c₂.key.requests u.1 key ∈ Ioo (0 : ℝ) 1
      rw [S1.requests]; exact ⟨B.one.cube,B.two.cube⟩
    · change (P1629.Normal c₂ ∧ SameNames e.1.key.requests c₂.key.requests) ∧ OneChart c x y ⟨c₂,⟨e.2.val,hbl⟩⟩ ((r.1.1,(f c₂.key.requests u.1,u.2)),(r.2.1,(g c₂.key.requests u.1,l')))
      rw [S1.requests]; exact ⟨⟨p0,B.names⟩,G1,G2,whole⟩
  · -- common charts
    have h1 : ∀ᵐ q ∂Λ₀, ∃ e', q ∈ C e' := by
      have mC : MeasurableSet (⋃ e', C e') := .iUnion hC
      have h1 : Λ₀ (⋃ e', C e')ᶜ = 0 := by
        rw [null _ mC.compl]
        exact fun j => .of_forall fun r => .of_forall fun u hw => hw.1 (mem_iUnion.2 ⟨j.1,hw.2.2⟩)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with q hq using mem_iUnion.1 (not_not.1 hq)
    have h2 : ∀ᵐ q ∂Λ₀, ∃ u : MosaicMarks, P1995.Below m (surfaceInput x q.1.1.1) (mosaicRequests e.1.key.requests) u := by
      have mm : Measurable fun q : Pt Ω × Pt Ω' => mosaicMarkLaw {u | (q.1.1.1,u) ∈ E m} := (measurable_measure_prodMk_left (e1 m).1).comp measurable_fst.fst.fst
      have h3 : ∀ᵐ q ∂Λ₀, mosaicMarkLaw {u | (q.1.1.1,u) ∈ E m} ≠ 0 := by
        have mM : MeasurableSet {q : Pt Ω × Pt Ω' | mosaicMarkLaw {u | (q.1.1.1,u) ∈ E m} = 0} := mm (measurableSet_singleton 0)
        refine measure_eq_zero_iff_ae_notMem.1 ((null _ mM).2 fun j => .of_forall fun r => ?_)
        by_cases h0 : mosaicMarkLaw {u | (r.1.1,u) ∈ E m} = 0
        · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu hq using hu hq.2.1.1
        · exact .of_forall fun u hq => h0 hq.1
      have h4 : ∀ᵐ ω ∂x.primary.law, mosaicMarkLaw {u | (ω,u) ∈ E m} ≠ 0 → ∃ u : MosaicMarks, P1995.Below m (surfaceInput x ω) (mosaicRequests e.1.key.requests) u := by
        filter_upwards [Measure.ae_ae_of_ae_prod (e3 m)] with ω h5 h6
        by_contra hn
        push Not at hn
        exact h6 (measure_eq_zero_iff_ae_notMem.2 (h5.mono fun u hu hE => hn u (hu hE)))
      filter_upwards [h3,ae_of_ae_map measurable_fst.aemeasurable (acx.ae_le (pt_ae hi hx.1 h4))] with q h5 h6 using h6 h5
    have h3 : ∀ᵐ q ∂Λ₀, P1860.Fit x q.1.1.1 := ae_of_ae_map measurable_fst.aemeasurable (acx.ae_le (pt_ae hi hx.1 (P2078.fit hT hF hx.1)))
    filter_upwards [t1.ae_le h1,t1.ae_le h2,t1.ae_le h3] with q ⟨e',⟨h4,h5⟩,h6⟩ ⟨u,h7⟩ h8
    exact ⟨e',h4,h6,below_of h8 h5 h7 rfl _⟩

end CriticalFK.P2030
#print axioms CriticalFK.P2030.tied_from
