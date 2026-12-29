import CriticalFK.P1767Glue
import CriticalFK.P1767Disk
import CriticalFK.P1586Defs

/-! P1767: **the turned content of an isolated disk is drawn from the fields on U alone** (`interior_core`), for one surface with its exploration, from
fair directions (`P1855.FairBits`), the dictionary, the good set and local loops. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 K13 P1832 S10 P1855 P1586

/-- Both fields of a cast. -/
def fieldsOf (X : Cast) : P701.Fields := inputFields .marks (((fun _ => .inl ()),(X.1,fun _ _ => false)),X.2)

theorem fieldsOf_measurable : Measurable fieldsOf :=
  P1761.fields_measurable.comp (by fun_prop : Measurable fun X : Cast => ((((fun _ => .inl ()),(X.1,fun _ _ => false)),X.2) : FieldInput))

theorem fieldsOf_input (s : FieldInput) : fieldsOf (castOfInput s) = inputFields .marks s := by
  unfold fieldsOf castOfInput; simp only [inputFields]

/-- The fields do not see the central loop. -/
theorem fieldsOf_same {X X' : Cast} (h1 : X'.2 = X.2) (h2 : X'.1.1.1 = X.1.1.1) (h3 : X'.1.2 = X.1.2) : fieldsOf X' = fieldsOf X := by
  unfold fieldsOf inputFields
  dsimp only
  rw [h1, h2, h3]

theorem centre_eq (s : S09.SphereMarked) (b : ℝ) : centre (s,b) = (gaugeLoop .marks s).trace := by
  unfold centre gaugeLoop
  rw [P38.loop_map_trace, P705.gaugeMap_marks]; rfl

section core
variable {T : Kernel (Cast × Coins) Base} [IsMarkovKernel T] {N : Base → ℕ} (hN : Measurable N) {g : Sphered × Data → Input} {S : Set Tour}

/-- The good casts: good for the trees, for the loops in U, and with a disk at every loop. -/
def Fine (T : Kernel (Cast × Coins) Base) [IsMarkovKernel T] {N : Base → ℕ} (hN : Measurable N) (g : Sphered × Data → Input) (S : Set Tour) (G : Set Cast) : Set Cast :=
  {X | GoodCast T (N := N) g S X ∧ X ∈ G ∧ ∀ᵐ v ∂inputK T hN g X, Rims X v}

/-- What `recentre` gives. -/
def Moves (G0 : Set Cast) (X : Cast) : Prop :=
  ∀ n : ℕ, ∃ X' ∈ G0, X'.2 = X.2 ∧ X'.1.1.1 = X.1.1.1 ∧ X'.1.2 = X.1.2 ∧ Around X.2.1 n (centre X'.1)

/-- **Domination.** What no recentred cast shows is not shown by another cast with the same fields on U. -/
theorem local_null (hg : Measurable g) (hS : GoodSet S) {K : Set ℂ} (hK : IsCompact K) {U : Window} {G : Set Cast}
    (hL : ∀ X ∈ G, ∀ X1 ∈ G, nearOf U X = nearOf U X1 → SameLocalWalls (onSphere U) (wallsOf X) (wallsOf X1))
    {G0 : Set Cast} {X X1 : Cast} (hM : Moves (G0 ∩ Fine T hN g S G) X) (h1 : X1 ∈ Fine T hN g S G) (hl : nearOf U X1 = nearOf U X)
    {B : Set Content} (hB : MeasurableSet B) (h0 : ∀ X' ∈ G0, fieldsOf X' = fieldsOf X → ∀ a, inputK T hN g X' {v | P1432.DiskAround K U v a ∧ turned (content v a) ∈ B} = 0)
    (a : S12.Address) : inputK T hN g X1 {v | P1432.DiskAround K U v a ∧ turned (content v a) ∈ B} = 0 := by
  have key : ∀ c ∈ codes X1 U, inputK T hN g X1 {v | P1432.DiskAround K U v a ∧ coreCode v a = c ∧ turned (content v a) ∈ B} = 0 := by
    rintro c ⟨Q,m,t,hQ,hU,hr,rfl⟩
    by_contra hne
    obtain ⟨v,hv,hc,-⟩ := nonempty_of_measure_ne_zero hne
    have hb : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, pt '' Metric.closedBall y δ ⊆ closure Q := by
      obtain ⟨-,-,p,-,-,-,-,-,h⟩ := hv
      rwa [show P598.core .marks v a = closure Q from code_inj (core_closed _ _ _) isClosed_closure hc] at h
    obtain ⟨n,hn⟩ := in_ball isClosed_closure hU
    obtain ⟨X',⟨k0,kF⟩,k1,k2,k3,k4⟩ := hM n
    obtain ⟨d1,d2⟩ := far_side k4 hn (root_nonempty kF.1)
    have e : fieldsOf X' = fieldsOf X := fieldsOf_same k1 k2 k3
    have hm : nearOf U X' = nearOf U X1 := (congrArg (S16.localFields U) e).trans hl.symm
    obtain ⟨m',hQ'⟩ := Flank.transfer (rooted_of h1.1) (rooted_of kF.1) (hL X1 h1.2.1 X' kF.2.1 hm.symm) hQ hU (d1.symm.mono_right subset_closure)
    have hE := ex_disk hN hg hS kF.1 kF.2.2 (K := K) hQ' d1 hU hb
    exact hne (dominate hN hg hS kF.1 h1.1 ⟨congrArg Prod.fst hm,hL X' kF.2.1 X1 h1.2.1 hm⟩ hQ' hQ hU d2 hr hK (both_ways hN hg hS kF.1 hK hQ' hE) hB
      (h0 X' k0 e) a)
  have h2 := places_ae hN hg hS h1.1 hK U
  refine measure_mono_null (t := {v | ¬∀ a, P1432.DiskAround K U v a → coreCode v a ∈ codes X1 U} ∪
    ⋃ c ∈ codes X1 U, {v | P1432.DiskAround K U v a ∧ coreCode v a = c ∧ turned (content v a) ∈ B}) (fun v ⟨hv,hv'⟩ => ?_)
    (measure_union_null (ae_iff.1 h2) ((measure_biUnion_null_iff (codes_countable X1 U)).2 key))
  by_cases h : ∀ a, P1432.DiskAround K U v a → coreCode v a ∈ codes X1 U
  · exact .inr (mem_iUnion₂.2 ⟨_,h a hv,hv,rfl,hv'⟩)
  · exact .inl h

/-- **Mass.** A wall around K in U is the rim of a disk over some recentred cast. -/
theorem local_mass (hg : Measurable g) (hS : GoodSet S) {K : Set ℂ} {U : Window} {G : Set Cast}
    {G0 : Set Cast} {X : Cast} (hM : Moves (G0 ∩ Fine T hN g S G) X) (hW : HasWall K U (fieldsOf X)) :
    ∃ X' ∈ G0, fieldsOf X' = fieldsOf X ∧ ∃ a, inputK T hN g X' {v | P1432.DiskAround K U v a} ≠ 0 := by
  obtain ⟨W,sd,⟨m,h1⟩,-,-,h2,δ,h3,h4⟩ := hW
  let t : Side := if sd then .left else .right
  have hU : closure (W.side t) ⊆ onSphere U := subset_union_left.trans h2
  obtain ⟨n,hn⟩ := in_ball isClosed_closure hU
  obtain ⟨X',⟨k0,kF⟩,k1,k2,k3,k4⟩ := hM n
  obtain ⟨d1,-⟩ := far_side k4 hn (root_nonempty kF.1)
  have hQ : Side0 X' (W.side t) m t := ⟨W,by unfold wallsOf; rw [k1]; exact h1,rfl,d1.symm.mono_right subset_closure⟩
  refine ⟨X',k0,fieldsOf_same k1 k2 k3,by_contra fun hn => ?_⟩
  push Not at hn
  have hE := ex_disk hN hg hS kF.1 kF.2.2 (K := K) hQ d1 hU ⟨δ,h3,fun y hy => (h4 y hy).trans subset_closure⟩
  have iK := inputK_markov T hN hg
  have h5 : ∀ᵐ v ∂inputK T hN g X', ∀ a, ¬P1432.DiskAround K U v a := ae_all_iff.2 fun a => measure_eq_zero_iff_ae_notMem.1 (hn a)
  obtain ⟨v,⟨a,h6,-⟩,h7⟩ := (hE.and h5).exists
  exact h7 a h6
end core

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem interior_core (H : P1761.WallInputs) (hX : I01.WholeWallExhaustion) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hT : S02.T1_1)
    (h9 : S08.P5_9) (hx : IsSurface .free x) {q : Kernel Input Data} (hE : IsExploration q (inputLaw x)) {S : Set Tour} (hG : GoodSet S)
    (hS : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), r ∈ S) (hF : FairBits (inputLaw x) q) (hD : Worded (inputLaw x) q) (hL : LoopsNear (inputLaw x))
    {K : Set ℂ} (hK : IsCompact K) (U : Window) :
    ∃ ι : Kernel (S15.LocalPair U) Content, IsFiniteKernel ι ∧
      (∀ᵐ F ∂P701.fieldsLaw x, HasWall K U F → ι (S16.localFields U F) ≠ 0) ∧
      P701.fieldsLaw x ⊗ₘ ι.comap (S16.localFields U) (P589.localFields_measurable U) ≪ (contentLaw x K U).map fun r => (r.1,turned r.2) := by
  have h6 := H.six.1
  have iC : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of H.cle h6).1
  have iΛ : IsProbabilityMeasure (inputLaw x) := K13.surface_finite hx
  have iP : IsMarkovKernel (P705.paintedKernel .marks) := inferInstance
  have hq := hE.markov
  have iμ : IsProbabilityMeasure (trial (inputLaw x) q) := trial_prob hq
  obtain ⟨S,g,-,hG,hS,hg,hg'⟩ := exists_reader hG hS
  obtain ⟨N,hN,hN'⟩ := exists_root hE
  let μ := trial (inputLaw x) q
  let ν : Measure Cast := μ.map castOf
  have iν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff castOf_measurable.aemeasurable).2 iμ
  obtain ⟨hF1,hF2⟩ := hF
  let R : (FieldInput × Data) × Coins → (Cast × Coins) × Base := fun p => (hF1.mk _ p,baseOf p.1)
  have hR : Measurable R := hF1.measurable_mk.prodMk (baseOf_measurable.comp measurable_fst)
  have hRe : ∀ᵐ p ∂μ.prod P1759.coins, R p = ((castOf p.1,bitsOf p),baseOf p.1) := hF1.ae_eq_mk.mono fun p hp => Prod.ext hp.symm rfl
  let ρ := (μ.prod P1759.coins).map R
  have iρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  let T : Kernel (Cast × Coins) Base := ρ.condKernel
  have eρ : ρ = (ν.prod P1759.coins) ⊗ₘ T := by
    have h1 : ρ.fst = ν.prod P1759.coins := by
      rw [Measure.fst, Measure.map_map measurable_fst hR, ← hF2]
      exact Measure.map_congr hF1.ae_eq_mk.symm
    rw [← h1]; exact (ρ.disintegrate ρ.condKernel).symm
  have g1 : ∀ᵐ p ∂ρ, Dict p.1.1 p.1.2 p.2 ∧ Full S g (p.1.1.1,p.2) ∧ N p.2 = rootCaller (withBase p.2) true := by
    refine P192.ae_map_push hR ?_
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := P1759.coins)).ae (trial_ae hq ((full_ae hE hS hg').and hN'))
    filter_upwards [hRe, hD, h2] with p e a b
    rw [e]; exact ⟨a,b⟩
  have gC : ∀ᵐ X ∂ν, GoodCast T (N := N) g S X := by
    rw [eρ] at g1
    exact Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_compProd g1)
  let ψ : FieldInput → Cast × Input := fun s => (castOfInput s,s.1)
  have hψ : Measurable ψ := castOfInput_measurable.prodMk measurable_fst
  have iK := inputK_markov T hN hg
  have law : (P1761.painted (inputLaw x)).map ψ = ν ⊗ₘ inputK T hN g := trial_draw hE hN hN' hg (hS.mono hg') hR hRe T eρ
  have eν : ν = castLaw x := by
    have := congrArg (Measure.map Prod.fst) law
    rw [Measure.map_map measurable_fst hψ, ← Measure.fst, Measure.fst_compProd] at this
    exact this.symm
  obtain ⟨G,hG1,hG2⟩ := hL U
  have gG : ∀ᵐ X ∂ν, X ∈ G := by rw [eν]; exact cast_ae H.cle h6 hx hG1
  have gR : ∀ᵐ X ∂ν, ∀ᵐ v ∂inputK T hN g X, Rims X v := by
    refine Measure.ae_ae_of_ae_compProd (p := fun p : Cast × Input => Rims p.1 p.2) ?_
    rw [← law]
    refine P192.ae_map_push hψ ((found_ae H h1 h3 hT h9 hx).mono fun s hs => ⟨rfl,fun W hW hn => hs W hW fun h => hn ?_⟩)
    exact h.trans (centre_eq _ _).symm
  have gF : ∀ᵐ X ∂ν, X ∈ Fine T hN g S G := by filter_upwards [gC, gG, gR] with X a b c using ⟨a,b,c⟩
  have gM : ∀ G0 : Set Cast, (∀ᵐ X ∂ν, X ∈ G0) → ∀ᵐ X ∂ν, Moves (G0 ∩ Fine T hN g S G) X := fun G0 h0 => by
    have := h0.and gF
    rw [eν] at this ⊢
    exact recentre H h9 hX hx this
  have iL : StandardBorelSpace (S15.LocalPair U) := P589.localPair_standardBorel U
  have iN : Nonempty Cast := ν.nonempty_of_neZero
  let τ : S12.Address → Input → Content := fun a v => turned (content v a)
  have hτ : ∀ a, Measurable (τ a) := fun a => turned_measurable.comp (content_measurable a)
  obtain ⟨ι,a1,a2,a3⟩ := local_kernel (ν := ν) (inputK T hN g) (D := fun a => {v | P1432.DiskAround K U v a}) (disk_measurable hK U) hτ
    fieldsOf_measurable (P589.localFields_measurable U) gF
    (fun G0 h0 => (gM G0 h0).mono fun X hM X1 h1 hl B hB h2 a => local_null hN hg hG hK hG2 hM h1 hl hB h2 a)
    (W := HasWall K U) (fun G0 h0 => (gM G0 h0).mono fun X hM hW => local_mass hN hg hG hM hW)
  have ef : P701.fieldsLaw x = ν.map fieldsOf := by
    rw [eν, castLaw, Measure.map_map fieldsOf_measurable castOfInput_measurable, P701.fieldsLaw, P1761.painted_eq H.cle h6 hx]
    exact congrArg (fun f => Measure.map f _) (funext fun s => (fieldsOf_input s).symm)
  refine ⟨ι,a1,?_,?_⟩
  · rw [ef]; exact P192.ae_map_push fieldsOf_measurable a2
  · refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    rw [ef]
    refine a3 B hB fun a => ?_
    have mt : Measurable fun r : P701.Fields × Content => (r.1,turned r.2) := measurable_fst.prodMk (turned_measurable.comp measurable_snd)
    have mr : Measurable fun v : FieldInput => (inputFields .marks v,content v.1 a) := P1761.fields_measurable.prodMk ((content_measurable a).comp measurable_fst)
    rw [Measure.map_apply mt hB, contentLaw, Measure.sum_apply _ (mt hB), ENNReal.tsum_eq_zero] at h0
    have h2 := h0 a
    rw [Measure.map_apply mr (mt hB), Measure.restrict_apply (mr (mt hB)), P1761.painted_eq H.cle h6 hx] at h2
    have mA : MeasurableSet {p : Cast × Input | p.2 ∈ {v | P1432.DiskAround K U v a} ∧ (fieldsOf p.1,τ a p.2) ∈ B} :=
      (measurable_snd (disk_measurable hK U a)).inter (((fieldsOf_measurable.comp measurable_fst).prodMk ((hτ a).comp measurable_snd)) hB)
    rw [← law, Measure.map_apply hψ mA]
    refine measure_mono_null (fun s hs => ?_) h2
    obtain ⟨b1,b2⟩ := hs
    refine ⟨?_,b1⟩
    change (fieldsOf (castOfInput s),turned (content s.1 a)) ∈ B at b2
    rw [fieldsOf_input] at b2
    exact b2

end CriticalFK.P1767
#print axioms CriticalFK.P1767.interior_core
