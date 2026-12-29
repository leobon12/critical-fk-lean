import CriticalFK.P1232
import CriticalFK.P1231Sides
import CriticalFK.P1231Limit
import CriticalFK.P1229

/-! P1232: the coupling of `P909.Gap6` for the corrected `Linked`: the proof of P1231, and in addition no number of a child fan is an end of its window,
because the noise is independent of the roots and the numbers have no atoms. The file does not import `P1231.lean` (which proves the old text). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1232
open S48 P658 P909 P1231

/-- Text of `P909.LinkedCoupling` for the corrected `Linked`. -/
def LinkedCoupling : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ (d : ℕ) (M : Master T), M.Good → Kernels d M →
    ∀ (k : ℕ → ℕ) (w : ℕ → Window), Approaches Φ k w →
    ∀ Q : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ k Q → (∀ᵐ z ∂Q, RootMatch Φ z.1 w z.2) →
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ Q' : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ (k ∘ r) Q' ∧
        ∀ᵐ z ∂Q', P1232.Linked Φ M d z.1 (w ∘ r) z.2

/-- The noise: one sample of the `Master` for each rank, one uniform number for each detached disk, and one for each root to be drawn back. -/
abbrev Noise (N : Type) := (ℕ → N) × (ℕ → ℕ → I) × (ℕ → I) × I
def noiseLaw {N : Type} [MeasurableSpace N] (μ : Measure N) : Measure (Noise N) :=
  (Measure.infinitePi fun _ : ℕ => μ).prod ((Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod
    ((Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod volume))
instance {N : Type} [MeasurableSpace N] {μ : Measure N} [IsProbabilityMeasure μ] : IsProbabilityMeasure (noiseLaw μ) := by
  unfold noiseLaw; infer_instance

section
variable {N : Type} [MeasurableSpace N] {μ : Measure N} [IsProbabilityMeasure μ]

theorem noise_finite (n : ℕ) : MeasurePreserving (fun v : Noise N => ((v.1, v.2.1 n), v.2.2.1 n)) (noiseLaw μ)
    (((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).prod (volume : Measure I)) := by
  have h1 := measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => (volume : Measure I)) n
  have h2 := measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) n
  have h3 := h2.comp (measurePreserving_fst (μ := Measure.infinitePi fun _ : ℕ => (volume : Measure I)) (ν := (volume : Measure I)))
  exact (measurePreserving_prodAssoc _ _ _).symm.comp ((MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => μ)).prod (h1.prod h3))

theorem noise_limit : MeasurePreserving (fun v : Noise N => (v.1, v.2.2.2)) (noiseLaw μ)
    ((Measure.infinitePi fun _ : ℕ => μ).prod (volume : Measure I)) :=
  (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => μ)).prod (measurePreserving_snd.comp measurePreserving_snd)

theorem noise_pair (i n j : ℕ) : MeasurePreserving (fun v : Noise N => (v.1 i, v.2.1 n j)) (noiseLaw μ) (μ.prod (volume : Measure I)) := by
  have h1 := measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => (volume : Measure I)) n
  have h2 := measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) j
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).prod ((h2.comp h1).comp measurePreserving_fst)

theorem noise_one (i : ℕ) : MeasurePreserving (fun v : Noise N => v.1 i) (noiseLaw μ) μ :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).comp measurePreserving_fst
end

/-- The numbers of a fan have no atoms. -/
theorem mark_ne {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (j : ℕ)
    (c : ℝ) : ∀ᵐ z ∂Φ.law, Φ.marks z a j ≠ c := by
  obtain ⟨h1, -, -, hp, h2, h3, h4, -⟩ := h
  have hu : IsProbabilityMeasure unitLaw := P660.unit_prob h1
  have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h1.2.1.comp (h2 [])).prodMk h3
  have h5 : MeasurePreserving (fun z => (T.disk (Φ.node z []), Φ.marks z)) Φ.law _ := ⟨hm, h4⟩
  have h6 := ((measurePreserving_eval_infinitePi (fun _ : ℕ => I01.seedLaw) j).comp
    (measurePreserving_eval_infinitePi (fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw) a)).comp
      (measurePreserving_snd (μ := unitLaw))
  exact (h6.comp h5).quasiMeasurePreserving.ae (seed_ne c)

theorem ends_joint {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {M : Master T} (hM : M.Good) {B : Type} [MeasurableSpace B] {μ : Measure B}
    {s : B → P909.Start} (hs : Measurable s) (j : ℕ) :
    ∀ᵐ p ∂(μ.prod M.law), M.marks p.2 [] (j + 1) ≠ (s p.1).2.1 ∧ M.marks p.2 [] (j + 1) ≠ (s p.1).2.2 := by
  have := hM.1
  have h1 : Measurable fun p : B × M.N => M.marks p.2 [] (j + 1) :=
    (measurable_pi_apply (j + 1)).comp ((measurable_pi_apply []).comp (hM.2.2.1.comp measurable_snd))
  have h2 : Measurable fun p : B × M.N => s p.1 := hs.comp measurable_fst
  have hS : MeasurableSet {p : B × M.N | M.marks p.2 [] (j + 1) ≠ (s p.1).2.1 ∧ M.marks p.2 [] (j + 1) ≠ (s p.1).2.2} :=
    (measurableSet_eq_fun h1 h2.snd.fst).compl.inter (measurableSet_eq_fun h1 h2.snd.snd).compl
  have hf : IsFan (M.fan (false, 0, 0)) := hM.2.2.2.1 _ fun h => absurd h (by simp)
  rw [ae_iff]
  refine (Measure.measure_prod_null hS.compl).2 (.of_forall fun b => ?_)
  exact ae_iff.1 ((mark_ne hf [] (j + 1) (s b).2.1).and (mark_ne hf [] (j + 1) (s b).2.2))

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω}

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem child_pos {Φ : FanSpace T Z} {w : Window} {d : ℕ} {ε : ℝ} {x : FanInput} {z : Z} (h : ChildNear Φ w d ε x z) : 0 < ε := by
  obtain ⟨J, -, h⟩ := h
  obtain ⟨c, -, -, h⟩ := h [] (Nat.zero_le _) (by simp)
  exact (abs_nonneg _).trans_lt h

/-- `P1231.core` with the clause on the ends of the windows (proof of P1231 with `hends` added). -/
theorem core (hF : FiniteBranch) (hL : LimitBranch) {Φ : FanSpace T Z} (hΦ : IsFan Φ) {d : ℕ} {M : Master T} (hM : M.Good)
    (hK : Kernels d M) {k : ℕ → ℕ} {w : ℕ → Window} (hfit : ∀ n, Fit (k n) (w n)) {Q : Measure ((ℕ → FanInput) × Z)}
    (hQ : SequenceLaw Φ k Q) (hm : ∀ᵐ z ∂Q, RootMatch Φ z.1 w z.2) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ Q' : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ (k ∘ r) Q' ∧ ∀ᵐ z ∂Q', P1232.Linked Φ M d z.1 (w ∘ r) z.2 := by
  have := hM.1
  have := hQ.1
  have := hΦ.2.2.2.1
  obtain ⟨H, B, δ, hK1, hK2⟩ := hK
  choose hH hB hHl hBl hnear using hK1
  choose F f1 f2 f3 using fun n => finite_side hF (hfit n) hH hHl
  obtain ⟨rec, r1, r2, r3, G, g1, g2, g3⟩ := limit_side hL hΦ hM
  have hrich : ∀ n, Measurable (rich (w n)) := fun n => (hF (k n) (w n) (hfit n)).1
  -- the sample space
  let W : Measure (((ℕ → FanInput) × Z) × Noise M.N) := Q.prod (noiseLaw M.law)
  let pF : ℕ → ((ℕ → FanInput) × Z) × Noise M.N → FanInput × (((ℕ → M.N) × (ℕ → I)) × I) := fun n p =>
    (p.1.1 n, ((p.2.1, p.2.2.1 n), p.2.2.2.1 n))
  let pL : ((ℕ → FanInput) × Z) × Noise M.N → Z × ((ℕ → M.N) × I) := fun p => (p.1.2, (p.2.1, p.2.2.2.2))
  have hpF : ∀ n, MeasurePreserving (pF n) W ((fanLaw (k n)).prod (((Measure.infinitePi fun _ : ℕ => M.law).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).prod (volume : Measure I))) := fun n =>
    (⟨by fun_prop, hQ.2.1 n⟩ : MeasurePreserving (fun z : (ℕ → FanInput) × Z => z.1 n) Q (fanLaw (k n))).prod (noise_finite n)
  have hpL : MeasurePreserving pL W (Φ.law.prod ((Measure.infinitePi fun _ : ℕ => M.law).prod (volume : Measure I))) :=
    (⟨measurable_snd, hQ.2.2⟩ : MeasurePreserving Prod.snd Q Φ.law).prod noise_limit
  have hbase : ∀ {P : (ℕ → FanInput) × Z → Prop}, (∀ᵐ z ∂Q, P z) → ∀ᵐ p ∂W, P p.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  -- perimeter and window of the disk of rank `i`
  let c : ℕ → ℕ → (ℕ → FanInput) × Z → ℕ × Window := fun i n z => kidAt (w n) (rich (w n) (z.1 n)).1 i
  have hc : ∀ i n, Measurable (c i n) := fun i n =>
    (measurable_of_countable fun q : Split => kidAt (w n) q i).comp ((hrich n).comp ((measurable_pi_apply n).comp measurable_fst)).fst
  let s : ℕ → (ℕ → FanInput) × Z → P909.Start := fun i z => kidStart Φ.start (rec z.2).1 i
  have hs : ∀ i, Measurable (s i) := fun i => (measurable_kidStart Φ.start i).comp (r1.comp measurable_snd).fst
  have hz : ∀ {P : Z → Prop}, (∀ᵐ z ∂Φ.law, P z) → ∀ᵐ z ∂Q, P z.2 := fun {P} h => by
    rw [← hQ.2.2] at h; exact ae_of_ae_map measurable_snd.aemeasurable h
  have hkids : ∀ᵐ z ∂Q, ∀ i, Valid (s i z) ∧ (∀ᶠ n in atTop, i < (rich (w n) (z.1 n)).1.2.length) ∧
      (∀ᶠ n in atTop, Fit (c i n z).1 (c i n z).2) ∧ Tendsto (fun n => (c i n z).1) atTop atTop ∧
      ∀ ε > 0, ∀ᶠ n in atTop, StartClose ε (toStart (s i z)) (toStart (ratio (c i n z))) := by
    filter_upwards [hm, hz r2, hz r3, hz (ranks_ae hΦ)] with z h1 h2 h3 h4 i
    obtain ⟨a1, a2, a3, a4⟩ := match_kids h1 h4 i
    refine ⟨h3 i, a1, a2, a3, ?_⟩
    simp only [s, h2]
    exact a4
  have hδ : ∀ᵐ z ∂Q, ∀ i, Tendsto (fun n => δ (c i n z)) atTop (𝓝 0) := by
    filter_upwards [hkids] with z h i
    obtain ⟨b1, -, b3, b4, b5⟩ := h i
    obtain ⟨n0, b3⟩ := eventually_atTop.1 b3
    have t := tendsto_add_atTop_nat n0
    exact (tendsto_add_atTop_iff_nat (f := fun n => δ (c i n z)) n0).1 (hK2 (fun n => c i (n + n0) z) (s i z) b1
      (fun n => b3 _ (Nat.le_add_left _ _)) (b4.comp t) fun ε hε => t.eventually (b5 ε hε)).1
  -- the bad events
  let bad : ℕ → ℕ → Set (((ℕ → FanInput) × Z) × Noise M.N) := fun n i =>
    {p | (p.2.1 i, p.2.2.1 n (pick (rich (w n) (p.1.1 n)).1 i)) ∈ B (c i n p.1)}
  have hbm : ∀ n i, MeasurableSet (bad n i) := fun n i => by
    have hq : Measurable fun p : ((ℕ → FanInput) × Z) × Noise M.N => (rich (w n) (p.1.1 n)).1 :=
      ((hrich n).comp ((measurable_pi_apply n).comp measurable_fst.fst)).fst
    have e : bad n i = ⋃ q : Split, {p | (rich (w n) (p.1.1 n)).1 = q} ∩ {p | (p.2.1 i, p.2.2.1 n (pick q i)) ∈ B (kidAt (w n) q i)} := by
      ext p
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨q, h1, h2⟩ => by subst h1; exact h2⟩
    rw [e]
    exact MeasurableSet.iUnion fun q => (hq (measurableSet_singleton q)).inter
      ((show Measurable fun p : ((ℕ → FanInput) × Z) × Noise M.N => (p.2.1 i, p.2.2.1 n (pick q i)) by fun_prop) (hB _))
  have hbad : ∀ i, Tendsto (fun n => W (bad n i)) atTop (𝓝 0) := fun i => by
    have e1 : ∀ n, W (bad n i) ≤ ∫⁻ z, min 1 (ENNReal.ofReal (δ (c i n z))) ∂Q := fun n => by
      rw [Measure.prod_apply (hbm n i)]
      refine lintegral_mono fun z => le_min prob_le_one ?_
      have e2 := (noise_pair (μ := M.law) i n (pick (rich (w n) (z.1 n)).1 i)).measure_preimage (hB (c i n z)).nullMeasurableSet
      exact e2.le.trans (hBl _)
    have e3 : Tendsto (fun n => ∫⁻ z, min 1 (ENNReal.ofReal (δ (c i n z))) ∂Q) atTop (𝓝 (∫⁻ _, 0 ∂Q)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
        (fun n => (measurable_of_countable fun a : ℕ × Window => min 1 (ENNReal.ofReal (δ a))).comp (hc i n))
        (fun n => .of_forall fun z => min_le_left _ _) (by simp) ?_
      filter_upwards [hδ] with z hz
      have := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min (ENNReal.tendsto_ofReal (hz i))
      simpa using this
    rw [lintegral_zero] at e3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e3 (fun _ => zero_le) e1
  obtain ⟨r, hr, hgood⟩ := subsequence hbad
  -- the fans with the finite windows read as those with the limit windows
  have halike : ∀ᵐ p ∂W, ∀ i, ∀ d N, ∀ᶠ n in atTop, P1229.Alike (M.fan (s i p.1)) (M.fan (ratio (c i n p.1))) d N (p.2.1 i) := by
    refine ae_all_iff.2 fun i => ?_
    have h := alike_joint (μ := Q) hΦ.1 hM (hs i) (t := fun n z => ratio (c i n z)) (fun n => (measurable_of_countable ratio).comp (hc i n))
      (hkids.mono fun z hz => ⟨(hz i).1, (hz i).2.2.1.mono fun n hn => P1229.valid_ratio hn, (hz i).2.2.2.2⟩)
    exact ((MeasurePreserving.id Q).prod (noise_one i)).quasiMeasurePreserving.ae h
  -- the numbers are no ends of the windows
  have hends : ∀ᵐ p ∂W, ∀ i j, M.marks (p.2.1 i) [] (j + 1) ≠ (s i p.1).2.1 ∧ M.marks (p.2.1 i) [] (j + 1) ≠ (s i p.1).2.2 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    exact ((MeasurePreserving.id Q).prod (noise_one i)).quasiMeasurePreserving.ae (ends_joint hM (hs i) j)
  -- the new coupling
  let Ψ : ((ℕ → FanInput) × Z) × Noise M.N → (ℕ → FanInput) × Z := fun p => (fun m => (F (r m) (pF (r m) p)).1, G (pL p))
  have hΨ : Measurable Ψ :=
    (Measurable.of_eval fun m => ((f1 (r m)).comp (hpF (r m)).measurable).fst).prodMk (g1.comp hpL.measurable)
  have hFn : ∀ n, MeasurePreserving (fun p => F n (pF n p)) W ((fanLaw (k n)).prod P842.tapesLaw) := fun n =>
    (⟨f1 n, f2 n⟩ : MeasurePreserving (F n) _ _).comp (hpF n)
  have hprob : ∀ m, IsProbabilityMeasure (fanLaw m) := fun _ => inferInstance
  have hF1 : ∀ n, MeasurePreserving (fun p => (F n (pF n p)).1) W (fanLaw (k n)) := fun n => measurePreserving_fst.comp (hFn n)
  refine ⟨r, hr, W.map Ψ, ⟨(Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance, fun m => ?_, ?_⟩, ?_⟩
  · rw [Measure.map_map (by fun_prop) hΨ]; exact (hF1 (r m)).map_eq
  · rw [Measure.map_map measurable_snd hΨ]
    exact ((⟨g1, g2⟩ : MeasurePreserving G _ _).comp hpL).map_eq
  have i1 : StandardBorelSpace (ℕ → I) := inferInstance
  have i2 : StandardBorelSpace (ℕ → ℕ → I) := StandardBorelSpace.pi_countable
  have i3 : StandardBorelSpace (ℕ → M.N) := inferInstance
  have i4 : StandardBorelSpace ((ℕ → I) × I) := StandardBorelSpace.prod
  have i5 : StandardBorelSpace ((ℕ → ℕ → I) × (ℕ → I) × I) := StandardBorelSpace.prod
  have i6 : StandardBorelSpace (Noise M.N) := StandardBorelSpace.prod
  have i7 : StandardBorelSpace (ℕ → FanInput) := inferInstance
  have i8 : StandardBorelSpace ((ℕ → FanInput) × Z) := StandardBorelSpace.prod
  have i9 : StandardBorelSpace (((ℕ → FanInput) × Z) × Noise M.N) := StandardBorelSpace.prod
  refine P192.ae_map_push hΨ ?_
  have hper : ∀ᵐ p ∂W, ∀ n, (F n (pF n p)).1.1.1 = (p.1.1 n).1.1 := ae_all_iff.2 fun n => by
    have h1 := (hF1 n).quasiMeasurePreserving.ae (fanLaw_perimeter (k n))
    have h2 : ∀ᵐ z ∂Q, (z.1 n).1.1 = k n := by
      have h := fanLaw_perimeter (k n)
      rw [← hQ.2.1 n] at h
      exact ae_of_ae_map (Measurable.aemeasurable (by fun_prop)) h
    filter_upwards [h1, hbase h2] with p a1 a2 using a1.trans a2.symm
  filter_upwards [hbase hm, hbase (hz r2), hbase hkids, hbase hδ, hgood, halike, hends, hper,
    ae_all_iff.2 fun n => (hpF n).quasiMeasurePreserving.ae (f3 n), hpL.quasiMeasurePreserving.ae g3] with p h1 h2 h3 h4 h5 h6 h10 h7 h8 h9
  have hrec : limitRich Φ (G (pL p)) = rec p.1.2 := h9.1
  have hR : ∀ n, rich (w n) (F n (pF n p)).1 = rich (w n) (p.1.1 n) := fun n => (h8 n).1
  have hpath : ∀ i, kidStart Φ.start (Φ.path (G (pL p)) []) i = s i p.1 := fun i =>
    congrArg (fun q : LimitRich => kidStart Φ.start q.1 i) hrec
  refine ⟨match_sub (X := fun n => (F n (pF n p)).1) (match_congr h1 h7 hR (hrec.trans h2)) hr.tendsto_atTop,
    fun m => (F (r m) (pF (r m) p)).2, p.2.1, fun m => (h8 (r m)).2.2, fun i => ?_, fun i j => ?_, fun i ε hε => ?_⟩
  · rw [hpath i]; exact h9.2 i
  · rw [hpath i]; exact h10 i j
  · rw [hpath i]
    obtain ⟨-, b2, b3, -, -⟩ := h3 i
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
    have hrt := hr.tendsto_atTop
    filter_upwards [h5 i, hrt.eventually b2, hrt.eventually b3, hrt.eventually ((h4 i).eventually_lt_const hε),
      hrt.eventually (h6 i d N)] with m a1 a2 a3 a4 a5
    change ChildNear (M.fan (s i p.1)) (P799.windows (w (r m)) (rich (w (r m)) (F (r m) (pF (r m) p)).1).1
      (pick (rich (w (r m)) (F (r m) (pF (r m) p)).1).1 i)) d ε
      ((P842.output (w (r m)) (F (r m) (pF (r m) p))).2 (pick (rich (w (r m)) (F (r m) (pF (r m) p)).1).1 i)) (p.2.1 i)
    rw [(h8 (r m)).2.1, hR (r m)]
    have a6 := hnear (c i (r m) p.1) a3 _ a1
    have a7 : kids H (w (r m)) (rich (w (r m)) (p.1.1 (r m))) (p.2.1, p.2.2.1 (r m)) (pick (rich (w (r m)) (p.1.1 (r m))).1 i) =
        H (c i (r m) p.1) (p.2.1 i, p.2.2.1 (r m) (pick (rich (w (r m)) (p.1.1 (r m))).1 i)) := by
      unfold kids
      rw [rk_pick a2]; rfl
    change ChildNear (M.fan (s i p.1)) (c i (r m) p.1).2 d ε (kids H (w (r m)) (rich (w (r m)) (p.1.1 (r m))) (p.2.1, p.2.2.1 (r m))
      (pick (rich (w (r m)) (p.1.1 (r m))).1 i)) (p.2.1 i)
    rw [a7]
    exact a5.symm.near rfl (child_pos a6) a4.le hN a6

/-- The corrected coupling (proof of `P1231.linkedCoupling`). -/
theorem LinkedCoupling_of (hF : FiniteBranch) (hL : LimitBranch) : P1232.LinkedCoupling := by
  intro Ω Z _ _ _ _ T Φ hΦ d M hM hK k w hw Q hQ hm
  have := hQ.1
  have hper : ∀ᵐ z ∂Q, ∀ n, (z.1 n).1.1 = k n := ae_all_iff.2 fun n => by
    have h := fanLaw_perimeter (k n)
    rw [← hQ.2.1 n] at h
    exact ae_of_ae_map (Measurable.aemeasurable (by fun_prop)) h
  obtain ⟨z, h1, h2⟩ := (hm.and hper).exists
  obtain ⟨n0, h3⟩ := eventually_atTop.1 h1.fit
  have hs : StrictMono fun n : ℕ => n + n0 := fun a b h => Nat.add_lt_add_right h n0
  have hfit : ∀ n, Fit (k (n + n0)) (w (n + n0)) := fun n => by
    have := h3 (n + n0) (Nat.le_add_left _ _)
    rwa [h2] at this
  have hm' : ∀ᵐ z ∂Q.map (reindex fun n => n + n0), RootMatch Φ z.1 (w ∘ fun n => n + n0) z.2 :=
    P192.ae_map_push (measurable_reindex _) (hm.mono fun z hz => match_sub hz hs.tendsto_atTop)
  obtain ⟨r, hr, Q', a1, a2⟩ := core hF hL hΦ hM hK (k := k ∘ fun n => n + n0) (w := w ∘ fun n => n + n0) hfit (sequenceLaw_sub hQ _) hm'
  exact ⟨fun n => r n + n0, hs.comp hr, Q', a1, a2⟩

/-- The corrected text in the form of `P909.Gap6`. -/
theorem Gap6_repaired : FiniteBranch → LimitBranch → ChildKernel → P1232.LinkedCoupling := fun hF hL _ => LinkedCoupling_of hF hL

end CriticalFK.P1232
#print axioms CriticalFK.P1232.Gap6_repaired
