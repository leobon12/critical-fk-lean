import CriticalFK.P1733Chain
import CriticalFK.P1682Plan

/-! P1733: the piece `P1682.Gap1` (`P1682.FanOthers`) of the plan of P1682. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1733
open S48 S07 P660 P1678

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- What is free in the fan of one side is free given also the length and the fan of the other side. -/
theorem pair_free {Φ : FanSpace T Z} [IsProbabilityMeasure Φ.law] {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : Z → X} {g : Z → Y}
    {ν : Measure Y} [SFinite ν] (hf : Measurable f) (hg : Measurable g) (h : Free Φ.law f g ν) (s : Bool) :
    Free (pairFanLaw Φ) (fun q => ((q.1, q.2 (!s)), f (q.2 s))) (fun q => g (q.2 s)) ν := by
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have me : ∀ t, Measurable fun q : ℝ × (Bool → Z) => q.2 t := fun t => (measurable_pi_apply t).comp measurable_snd
  have mk : Measurable fun q : ℝ × (Bool → Z) => ((q.1, q.2 (!s)), f (q.2 s)) := (measurable_fst.prodMk (me _)).prodMk (hf.comp (me s))
  refine (free_iff mk (hg.comp (me s))).2 fun N hN h0 => ?_
  have hu := P660.measurable_update (X := Z) s
  let P : Measure (Bool → Z) := Measure.pi fun _ => Φ.law
  have mA : Measurable fun p : (ℝ × (Bool → Z)) × Z => (p.1.1, Function.update p.1.2 s p.2) :=
    measurable_fst.fst.prodMk (hu.comp (measurable_fst.snd.prodMk measurable_snd))
  have e : ((mixedLength.prod P).prod Φ.law).map (fun p => (p.1.1, Function.update p.1.2 s p.2)) = pairFanLaw Φ := by
    have e1 := (measurePreserving_prodAssoc mixedLength P Φ.law).map_eq
    have e2 : (mixedLength.prod (P.prod Φ.law)).map (Prod.map id fun p : (Bool → Z) × Z => Function.update p.1 s p.2) = mixedLength.prod P := by
      rw [← Measure.map_prod_map _ _ measurable_id hu, Measure.map_id, resample]
    rw [← e1, Measure.map_map (measurable_id.prodMap hu) (MeasurableEquiv.measurable _)] at e2
    exact e2
  have mM : MeasurableSet {q : ℝ × (Bool → Z) | (((q.1, q.2 (!s)), f (q.2 s)), g (q.2 s)) ∈ N} := (mk.prodMk (hg.comp (me s))) hN
  have mN0 : MeasurableSet {x : (ℝ × Z) × X | ν {y | (x, y) ∈ N} = 0} := (measurable_measure_prodMk_left hN) (measurableSet_singleton 0)
  have hne : (!s) ≠ s := by cases s <;> decide
  rw [← e] at h0 ⊢
  have h2 : ∀ᵐ p ∂(mixedLength.prod P).prod Φ.law, ν {y | (((p.1.1, p.1.2 (!s)), f p.2), y) ∈ N} = 0 := by
    filter_upwards [(ae_map_iff mA.aemeasurable (mk mN0)).1 h0] with p hp
    have hp : ν {y | (((p.1.1, Function.update p.1.2 s p.2 (!s)), f (Function.update p.1.2 s p.2 s)), y) ∈ N} = 0 := hp
    rwa [Function.update_self, Function.update_of_ne hne] at hp
  refine (ae_map_iff mA.aemeasurable mM.compl).2 ?_
  suffices goal : ∀ᵐ p ∂(mixedLength.prod P).prod Φ.law, (((p.1.1, p.1.2 (!s)), f p.2), g p.2) ∉ N by
    filter_upwards [goal] with p hp
    rwa [Function.update_self, Function.update_of_ne hne]
  have h1 := Measure.ae_ae_of_ae_prod h2
  refine (Measure.ae_prod_iff_ae_ae ?_).2 ?_
  · have m : Measurable fun p : (ℝ × (Bool → Z)) × Z => (((p.1.1, p.1.2 (!s)), f p.2), g p.2) :=
      ((measurable_fst.fst.prodMk ((measurable_pi_apply _).comp measurable_fst.snd)).prodMk (hf.comp measurable_snd)).prodMk (hg.comp measurable_snd)
    exact m hN.compl
  filter_upwards [h1] with p hp
  exact (free_iff hf hg).1 h {x | (((p.1, p.2 (!s)), x.1), x.2) ∈ N} (((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hN) hp

/-- The past of `FanOthers` from what is known. -/
def pst (Φ : FanSpace T Z) (s : Bool) (a : List ℕ) {N : ℕ} (bs : Fin N → Bool × List ℕ) (K : (ℝ × Z) × Info') : (Fin N → CornerPath × ℝ) × ℝ × ℝ :=
  (fun i => if (bs i).1 = s then (K.2.1 (bs i).2, K.2.2 (bs i).2) else (Φ.path K.1.2 (bs i).2, Φ.marks K.1.2 (bs i).2 0), K.1.1,
    P1679.sz a a.length fun i => K.2.1 (a.take i))

theorem measurable_pst {Φ : FanSpace T Z} (h : IsFan Φ) (s : Bool) (a : List ℕ) {N : ℕ} (bs : Fin N → Bool × List ℕ) : Measurable (pst Φ s a bs) := by
  have m1 : ∀ b, Measurable fun K : (ℝ × Z) × Info' => K.2.1 b := fun b => (measurable_pi_apply b).comp measurable_snd.fst
  have m2 : ∀ b, Measurable fun K : (ℝ × Z) × Info' => K.2.2 b := fun b => (measurable_pi_apply b).comp measurable_snd.snd
  have m3 : ∀ b, Measurable fun z => Φ.path z b := fun b => h.1.2.2.1.comp (h.2.2.2.2.1 b)
  have m4 : ∀ b, Measurable fun z => Φ.marks z b 0 := fun b => (measurable_pi_apply 0).comp ((measurable_pi_apply b).comp h.2.2.2.2.2.1)
  refine (Measurable.of_eval fun i => ?_).prodMk (measurable_fst.fst.prodMk ((P1679.sz_measurable a _).comp (Measurable.of_eval fun i => m1 _)))
  by_cases hi : (bs i).1 = s
  · simp only [hi, ite_true]; exact (m1 _).prodMk (m2 _)
  · simp only [hi, ite_false]; exact ((m3 _).comp measurable_fst.snd).prodMk ((m4 _).comp measurable_fst.snd)

theorem fanOthers : P1682.FanOthers := by
  intro Ω Z _ _ T Φ h h0 s a N bs hbs past
  have hT := h.1
  have hpT := hT.1
  have hp := h.2.2.2.1
  have hs := split_prob hT
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  let c : CornerPath := T.path ω0
  let F : Finset (List ℕ) := a.inits.toFinset ∪ Finset.univ.biUnion fun i => (bs i).2.inits.toFinset
  have hmF : ∀ b, b ∈ F ↔ b <+: a ∨ ∃ i, b <+: (bs i).2 := fun b => by simp [F, List.mem_inits]
  have hF : Closed F := fun b hb i => by
    rw [hmF] at hb ⊢
    exact hb.imp (fun h => (List.take_prefix i b).trans h) fun ⟨j, h⟩ => ⟨j, (List.take_prefix i b).trans h⟩
  have haF : a ∈ F := (hmF a).2 (.inl List.prefix_rfl)
  have hbF : ∀ i, (bs i).2 ∈ F := fun i => (hmF _).2 (.inr ⟨i, List.prefix_rfl⟩)
  let n : ℕ := F.sup List.length
  let D : ℕ := a.length + 1 + n
  have hD : ∀ b ∈ F, b.length < D := fun b hb => by have : b.length ≤ n := Finset.le_sup (f := List.length) hb; omega
  have mk := measurable_kno h F ω0 D
  have mpa : Measurable fun z => Φ.path z a := hT.2.2.1.comp (h.2.2.2.2.1 a)
  have msa : Measurable fun z => Φ.marks z a 0 := (measurable_pi_apply 0).comp ((measurable_pi_apply a).comp h.2.2.2.2.2.1)
  have me : ∀ t, Measurable fun q : ℝ × (Bool → Z) => q.2 t := fun t => (measurable_pi_apply t).comp measurable_snd
  let f1 : Z → Info' := fun z => dropP a c (dropS a (kno Φ F ω0 D z))
  let f2 : Z → Info' := fun z => dropP a c (kno Φ F ω0 D z)
  have mf1 : Measurable f1 := (measurable_dropP a c).comp ((measurable_dropS a).comp mk)
  have mf2 : Measurable f2 := (measurable_dropP a c).comp mk
  have r1 : Free Φ.law f1 (fun z => Φ.marks z a 0) I01.seedLaw :=
    (source_free h hF ω0 a D).less ((measurable_dropS a).comp mk) msa (measurable_dropP a c)
  have r2 : Free Φ.law f2 (fun z => Φ.path z a) (uniformSplitLaw 1) := path_free h hF ω0 haF c n
  let K1 : ℝ × (Bool → Z) → (ℝ × Z) × Info' := fun q => ((q.1, q.2 (!s)), f1 (q.2 s))
  let K2 : ℝ × (Bool → Z) → (ℝ × Z) × Info' := fun q => ((q.1, q.2 (!s)), f2 (q.2 s))
  have mK1 : Measurable K1 := (measurable_fst.prodMk (me _)).prodMk (mf1.comp (me s))
  have mK2 : Measurable K2 := (measurable_fst.prodMk (me _)).prodMk (mf2.comp (me s))
  have mp := measurable_pst h s a bs
  have hne : ∀ i, (bs i).1 = s → (bs i).2 ≠ a := fun i hi e => hbs i ⟨hi, e ▸ List.prefix_rfl⟩
  have kp : ∀ z, ∀ b ∈ F, b ≠ a → (f2 z).1 b = Φ.path z b := fun z b hb hn => by
    change Function.update (kno Φ F ω0 D z).1 a c b = _
    rw [Function.update_of_ne hn]
    exact congrArg T.path (allP_eq Φ ω0 z hb (hD b hb))
  have hsz : ∀ i : Fin a.length, a.take i ∈ F ∧ a.take i ≠ a := fun i =>
    ⟨hF a haF i, fun e => by have := congrArg List.length e; rw [len_take i.2] at this; exact absurd this i.2.ne⟩
  have same : ∀ q, pst Φ s a bs (K1 q) = pst Φ s a bs (K2 q) := fun q => by
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases hi : (bs i).1 = s
    · simp only [pst, hi, ite_true]
      refine Prod.ext rfl ?_
      change Function.update (kno Φ F ω0 D (q.2 s)).2 a (0 : ℝ) (bs i).2 = _
      rw [Function.update_of_ne (hne i hi)]; rfl
    · simp only [pst, hi, ite_false]; rfl
  have nice : ∀ᵐ q ∂pairFanLaw Φ, ∀ b, Φ.path (q.2 s) b ∈ P660.RankSet := by
    have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
    exact Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (P910.ranks_ae h))
  have hpast : ∀ᵐ q ∂pairFanLaw Φ, past q = pst Φ s a bs (K2 q) := by
    filter_upwards [nice] with q hq
    refine Prod.ext (funext fun i => ?_) (Prod.ext rfl ?_)
    · by_cases hi : (bs i).1 = s
      · simp only [past, pst, hi, ite_true]
        exact Prod.ext (kp _ _ (hbF i) (hne i hi)).symm rfl
      · have hi' : (bs i).1 = !s := by
          revert hi; cases (bs i).1 <;> cases s <;> simp
        have : (!s) ≠ s := by cases s <;> decide
        simp only [past, pst, hi', this, ite_false]; rfl
    · change Φ.size (q.2 s) a = P1679.sz a a.length fun i => (f2 (q.2 s)).1 (a.take i)
      have e : (fun i : Fin a.length => (f2 (q.2 s)).1 (a.take i)) = fun i : Fin a.length => Φ.path (q.2 s) (a.take i) :=
        funext fun i => kp _ _ (hsz i).1 (hsz i).2
      rw [e, P1679.sz_eq Φ _ a hq a.length le_rfl, List.take_length]
  have s1 := (pair_free mf1 msa r1 s).less mK1 (msa.comp (me s)) mp
  have s2 := (pair_free mf2 mpa r2 s).less mK2 (mpa.comp (me s)) (k := fun K => (pst Φ s a bs K, K.2.2 a))
    (mp.prodMk ((measurable_pi_apply a).comp measurable_snd.snd))
  change Free _ (fun q => pst Φ s a bs (K1 q)) _ _ at s1
  simp only [same] at s1
  unfold Free at s1 s2
  refine ⟨⟨_, mp.comp mK2, hpast⟩, ?_, ?_⟩
  · rw [Measure.map_congr hpast, Measure.map_congr (hpast.mono fun q hq => congrArg (fun x => (x, Φ.marks (q.2 s) a 0)) hq : (fun q => (past q, Φ.marks (q.2 s) a 0)) =ᵐ[pairFanLaw Φ]
      fun q => (pst Φ s a bs (K2 q), Φ.marks (q.2 s) a 0))]
    exact s1
  · rw [Measure.map_congr (hpast.mono fun q hq => congrArg (fun x => (x, Φ.marks (q.2 s) a 0)) hq : (fun q => (past q, Φ.marks (q.2 s) a 0)) =ᵐ[pairFanLaw Φ]
      fun q => (pst Φ s a bs (K2 q), Φ.marks (q.2 s) a 0)),
      Measure.map_congr (hpast.mono fun q hq => congrArg (fun x => ((x, Φ.marks (q.2 s) a 0), Φ.path (q.2 s) a)) hq : (fun q => ((past q, Φ.marks (q.2 s) a 0), Φ.path (q.2 s) a)) =ᵐ[pairFanLaw Φ]
      fun q => ((pst Φ s a bs (K2 q), Φ.marks (q.2 s) a 0), Φ.path (q.2 s) a))]
    exact s2

end CriticalFK.P1733

theorem CriticalFK.P1733.Gap1_of : CriticalFK.P1682.Gap1 := CriticalFK.P1733.fanOthers

#print axioms CriticalFK.P1733.Gap1_of
