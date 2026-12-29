import CriticalFK.P1599Defs
import CriticalFK.P538RawStages

/-! P1599: `P557.CouplingFamily` from the pieces: realization of single stages, one type of stages after the first N,
one diagonal for countably many sequences, gluing over one input. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1599
open I01 P557

section basic
variable {Ω : Type} [MeasurableSpace Ω] {Λ : Measure SurfaceInput} {y : RawSurfaceData Ω}

theorem _root_.CriticalFK.I01.IsClosedExtraction.raw (h : IsClosedExtraction Λ y) : IsRawChartExtraction y :=
  h.closed id strictMono_id

theorem _root_.CriticalFK.I01.IsClosedExtraction.restrict (h : IsClosedExtraction Λ y) {s : ℕ → ℕ}
    (hs : StrictMono s) : IsClosedExtraction Λ (y.restrict s) where
  past := h.past
  sources := h.sources
  closed t ht := h.closed (s ∘ t) (hs.comp ht)
  law := h.law

theorem Good.raw (h : Good Λ y) : IsRawChartExtraction y := IsClosedExtraction.raw h

theorem Good.restrict (h : Good Λ y) {s : ℕ → ℕ} (hs : StrictMono s) : Good Λ (y.restrict s) :=
  IsClosedExtraction.restrict h hs

theorem chartOf_measurable : Measurable chartOf := by
  have h : @Measurable RawStage SphereContinuous _ (borel _) (fun q => q.2.1.1) :=
    (@measurable_fst _ _ (borel SphereContinuous) (borel SphereContinuous)).comp measurable_snd.fst
  exact h.comp measurable_fst

theorem input_aemeasurable (h : IsRawChartExtraction y) : AEMeasurable (surfaceInput y) y.primary.law :=
  (P589.SurfaceInputMeasurable_of .free Ω y h).2

theorem prob (h : IsRawChartExtraction y) : IsProbabilityMeasure y.primary.law :=
  (P589.SurfaceInputMeasurable_of .free Ω y h).1

theorem chart_of_stage (h : IsRawChartExtraction y) (j : ℕ) :
    y.primary.law.map (chartStage y j) = (y.primary.law.map (stageRead y j)).map chartOf :=
  (AEMeasurable.map_map_of_aemeasurable chartOf_measurable.aemeasurable
    ((P538.rawStage_measurable y h j).aemeasurable.prodMk (input_aemeasurable h))).symm

end basic

/-- What is needed along one sequence of stages. -/
def Along (Λ : Measure SurfaceInput) (S : ℕ → ℝ) (C : ℕ → Measure ChartStage) (N : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (y : RawSurfaceData Ω) (r : ℕ → ℕ),
    StrictMono r ∧ (∀ j < N, r j = j) ∧ Good Λ y ∧ y.primary.scale = S ∘ r ∧
    ∀ j, y.primary.law.map (chartStage y j) = C (r j)

/-- A subsequence which keeps the first N places and then stays in an infinite set. -/
theorem keep_then {p : ℕ → Prop} (hp : ∃ᶠ j in atTop, p j) (N : ℕ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ (∀ j < N, r j = j) ∧ ∀ j, N ≤ j → p (r j) := by
  have hp' : ∃ᶠ j in atTop, p (j + N) := by
    rw [frequently_atTop] at hp ⊢
    intro a
    obtain ⟨b,hb,h⟩ := hp (a + N)
    exact ⟨b - N,by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
  obtain ⟨t,ht,h⟩ := extraction_of_frequently_atTop hp'
  refine ⟨fun j => if j < N then j else t (j - N) + N,?_,fun j hj => ite_eq_left hj,fun j hj => ?_⟩
  · refine strictMono_nat_of_lt_succ fun j => ?_
    by_cases h1 : j + 1 < N
    · simp only [h1,show j < N by omega,ite_true]; omega
    · by_cases h2 : j < N
      · simp only [h1,h2,ite_true,ite_false]; omega
      · simp only [h1,h2,ite_false]
        have := ht (show j - N < j + 1 - N by omega)
        omega
  · simp only [show ¬ j < N by omega,ite_false]; exact h _

section one
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {J : ℝ → Measure FullStage}

def sizeLaw (J : ℝ → Measure FullStage) (P : ℝ) : Measure ChartStage := (J P).map chartOf

/-- Every single stage is a stage of an extraction on a standard Borel space. -/
theorem realize (hc : StandardCopy) (hx : IsRawChartExtraction x) (hJ : Supply (inputLaw x) J univ) (s : ℕ ⊕ ℝ)
    (hs : 0 < stageScale x s) : ∃ (W : Type) (_ : MeasurableSpace W) (_ : StandardBorelSpace W)
      (w : RawSurfaceData W), IsRawChartExtraction w ∧ w.primary.scale 0 = stageScale x s ∧
        w.primary.law.map (chartStage w 0) = stageLaw x (sizeLaw J) s := by
  cases s with
  | inl k =>
    obtain ⟨W,mW,hW,w,r,-,h0,hg,hsc,hl⟩ := hc Ω x hx (fun j => j + k) 1 (fun a b h => by
      change a + k < b + k; omega)
    have hr := h0 0 one_pos
    refine ⟨W,mW,hW,w,hg.raw,?_,?_⟩
    · rw [hsc]; simp [hr,stageScale]
    · rw [hl]; simp [hr,stageLaw]
  | inr P =>
    have hP : 0 < P := hs
    obtain ⟨W,mW,hW,w,r,-,h0,hg,hsc,hl⟩ := hJ (fun j => P + j) 1
      (fun j => ⟨by positivity,mem_univ _⟩) (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have hr := h0 0 one_pos
    refine ⟨W,mW,hW,w,hg.raw,?_,?_⟩
    · rw [hsc]; simp [hr,stageScale]
    · rw [chart_of_stage hg.raw,hl]; simp [hr,stageLaw,sizeLaw]

/-- Stages after the first N from one extraction, the first N from single stages. -/
theorem along_of_tail (hc : StandardCopy) (hp : PrefixChange) (hx : IsRawChartExtraction x)
    (hJ : Supply (inputLaw x) J univ) {σ : ℕ → ℕ ⊕ ℝ} (hpos : ∀ j, 0 < stageScale x (σ j)) {N : ℕ}
    {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω'] {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (hr : StrictMono r) (h0 : ∀ j < N, r j = j) (hy : Good (inputLaw x) y)
    (ht : ∀ j, N ≤ j → y.primary.scale j = stageScale x (σ (r j)) ∧
      y.primary.law.map (chartStage y j) = stageLaw x (sizeLaw J) (σ (r j))) :
    Along (inputLaw x) (fun j => stageScale x (σ j)) (fun j => stageLaw x (sizeLaw J) (σ j)) N := by
  choose W mW hW w hw h1 h2 using fun i => realize hc hx hJ (σ i) (hpos i)
  obtain ⟨Z,mZ,hZ,z,hz,h3,h4⟩ := hp _ Ω' y hy N W w (fun _ => 0) hw
  refine ⟨Z,mZ,hZ,z,r,hr,h0,hz,funext fun j => ?_,fun j => ?_⟩
  · by_cases hj : j < N
    · rw [(h3 j hj).1,h1,Function.comp_apply,h0 j hj]
    · exact (h4 j (by omega)).1.trans (ht j (by omega)).1
  · by_cases hj : j < N
    · rw [(h3 j hj).2,h2,h0 j hj]
    · exact (h4 j (by omega)).2.trans (ht j (by omega)).2

theorem along (hc : StandardCopy) (hp : PrefixChange) (hx : IsRawChartExtraction x)
    (hJ : Supply (inputLaw x) J univ) (σ : ℕ → ℕ ⊕ ℝ) (hpos : ∀ j, 0 < stageScale x (σ j))
    (hσ : Tendsto (fun j => stageScale x (σ j)) atTop atTop) (N : ℕ) :
    Along (inputLaw x) (fun j => stageScale x (σ j)) (fun j => stageLaw x (sizeLaw J) (σ j)) N := by
  by_cases hf : ∃ᶠ j in atTop, ∃ P, σ j = .inr P
  · obtain ⟨r₀,hr₀,h0,h1⟩ := keep_then hf N
    obtain ⟨Ω',m',hs',y,r,hr,hr0,hy,hsc,hl⟩ := hJ (fun j => stageScale x (σ (r₀ j))) N
      (fun j => ⟨hpos _,mem_univ _⟩) (hσ.comp hr₀.tendsto_atTop)
    refine along_of_tail hc hp hx hJ hpos (hr₀.comp hr) (fun j hj => ?_) hy fun j hj => ⟨?_,?_⟩
    · rw [Function.comp_apply,hr0 j hj,h0 j hj]
    · rw [hsc]; rfl
    · obtain ⟨P,hP⟩ := h1 (r j) (hj.trans (hr.id_le j))
      rw [chart_of_stage hy.raw,hl]
      simp only [Function.comp_apply]
      rw [hP]; rfl
  · -- from some place on all stages are stages of x
    have hev : ∀ᶠ j in atTop, ∃ k, σ j = .inl k := by
      filter_upwards [not_frequently.1 hf] with j hj
      cases h : σ j with
      | inl k => exact ⟨k,rfl⟩
      | inr P => exact absurd ⟨P,h⟩ hj
    let κ : ℕ → ℕ := fun j => (σ j).elim id fun _ => 0
    have hκ : ∀ᶠ j in atTop, σ j = .inl (κ j) := hev.mono fun j ⟨k,hk⟩ => by simp [κ,hk]
    have hκt : Tendsto κ atTop atTop := by
      rw [tendsto_atTop]
      intro b
      have hb : ∀ᶠ j in atTop, ∀ i < b, x.primary.scale i < stageScale x (σ j) :=
        (eventually_all_finite (finite_lt_nat b)).2 fun i _ => hσ.eventually_gt_atTop _
      filter_upwards [hb,hκ] with j h1 h2
      by_contra hlt
      have := h1 _ (not_le.1 hlt)
      rw [h2] at this
      exact lt_irrefl _ this
    obtain ⟨r₁,hr₁,h01,h11⟩ := keep_then (p := fun j => σ j = .inl (κ j) ∧ N ≤ κ j)
      (hκ.and (hκt.eventually_ge_atTop N)).frequently N
    -- a further subsequence along which κ increases, first N places kept
    have hκ1 : Tendsto (fun j => κ (r₁ (j + N))) atTop atTop :=
      (hκt.comp hr₁.tendsto_atTop).comp (tendsto_add_atTop_nat N)
    obtain ⟨t,ht,htm⟩ := strictMono_subseq_of_tendsto_atTop hκ1
    let t' : ℕ → ℕ := fun j => if j < N then j else t (j - N) + N
    have ht' : StrictMono t' := strictMono_nat_of_lt_succ fun j => by
      by_cases h1 : j + 1 < N
      · simp only [t',h1,show j < N by omega,ite_true]; omega
      · by_cases h2 : j < N
        · simp only [t',h1,h2,ite_true,ite_false]; omega
        · simp only [t',h1,h2,ite_false]
          have := ht (show j - N < j + 1 - N by omega)
          omega
    have ht0 : ∀ j < N, t' j = j := fun j hj => ite_eq_left hj
    let k : ℕ → ℕ := fun j => if j < N then j else κ (r₁ (t' j))
    have hkm : StrictMono k := strictMono_nat_of_lt_succ fun j => by
      by_cases h1 : j + 1 < N
      · simp only [k,h1,show j < N by omega,ite_true]; omega
      · by_cases h2 : j < N
        · simp only [k,h1,h2,ite_true,ite_false]
          have h4 : j + 1 ≤ t' (j+1) := ht'.id_le (j+1)
          have h3 := (h11 (t' (j+1)) (le_trans (by omega) h4)).2
          omega
        · simp only [k,t',h1,h2,ite_false]
          exact htm (show j - N < j + 1 - N by omega)
    obtain ⟨Ω',m',hs',y,r,hr,hr0,hy,hsc,hl⟩ := hc Ω x hx k N hkm
    have hkey : ∀ j, N ≤ j → σ ((r₁ ∘ t' ∘ r) j) = .inl (k (r j)) := fun j hj => by
      have h1 : N ≤ r j := hj.trans (hr.id_le j)
      simp only [k,show ¬ r j < N by omega,ite_false,Function.comp_apply]
      exact (h11 _ (h1.trans (ht'.id_le _))).1
    refine along_of_tail hc hp hx hJ hpos (r := r₁ ∘ t' ∘ r) (hr₁.comp (ht'.comp hr)) (fun j hj => ?_) hy
      fun j hj => ⟨?_,?_⟩
    · simp only [Function.comp_apply]
      rw [hr0 j hj,ht0 j hj,h01 j hj]
    · rw [hkey j hj,hsc]; rfl
    · rw [hkey j hj,hl]; rfl

end one

/-- One subsequence for countably many sequences, then one sample space over one input. -/
theorem glue {Λ : Measure SurfaceInput} (S : ℕ → ℕ → ℝ) (C : ℕ → ℕ → Measure ChartStage)
    (H : ∀ e (R : ℕ → ℕ), StrictMono R → ∀ N, Along Λ (S e ∘ R) (C e ∘ R) N) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : ℕ → RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ OverOneInput y ∧ (∀ e, inputLaw (y e) = Λ) ∧ ∀ e j, (y e).primary.scale j = S e (r j) ∧
        (y e).primary.law.map (chartStage (y e) j) = C e (r j) := by
  have step : ∀ (e : ℕ) (R : {R : ℕ → ℕ // StrictMono R}), ∃ r : ℕ → ℕ, StrictMono r ∧ (∀ j < e, r j = j) ∧
      ∀ s, StrictMono s → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (y : RawSurfaceData Ω),
        Good Λ y ∧ ∀ j, y.primary.scale j = S e ((R.1 ∘ r ∘ s) j) ∧
          y.primary.law.map (chartStage y j) = C e ((R.1 ∘ r ∘ s) j) := fun e R => by
    obtain ⟨Ω,m,hs,y,r,hr,h0,hy,h1,h2⟩ := H e R.1 R.2 e
    exact ⟨r,hr,h0,fun s hs' => ⟨Ω,m,hs,y.restrict s,hy.restrict hs',fun j =>
      ⟨congrFun h1 (s j),h2 (s j)⟩⟩⟩
  choose r hr hfix hx using step
  let R : ℕ → {R : ℕ → ℕ // StrictMono R} := fun e =>
    Nat.rec ⟨id,strictMono_id⟩ (fun e R => ⟨R.1 ∘ r e R,R.2.comp (hr e R)⟩) e
  obtain ⟨t,ht,h⟩ := P599.diagonal (S := fun e => (R e).1) (ρ := fun e => r e (R e)) (R 0).2
    (fun e => hr e _) (fun e => hfix e _) (fun e => rfl)
  have hm : ∀ e, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (y : RawSurfaceData Ω),
      Good Λ y ∧ ∀ j, y.primary.scale j = S e (t j) ∧ y.primary.law.map (chartStage y j) = C e (t j) := fun e => by
    obtain ⟨s,hs,he⟩ := h e
    have h1 : (R e).1 ∘ r e (R e) ∘ s = t := he.symm
    exact h1 ▸ hx e (R e) s hs
  choose Ω m hΩ y hy hl using hm
  have hp : ∀ e, IsProbabilityMeasure (y e).primary.law := fun e => prob (hy e).raw
  have hi := fun e => input_aemeasurable (hy e).raw
  have hΛ : IsProbabilityMeasure Λ := by
    rw [← (hy 0).law]; exact (Measure.isProbabilityMeasure_map_iff (hi 0)).2 (hp 0)
  obtain ⟨μ,ψ,hψ⟩ := P599.couple Λ Ω (fun e => (y e).primary.law) (fun e => surfaceInput (y e)) hi
    (fun e => (hy e).law)
  refine ⟨_,inferInstance,inferInstance,fun e => P599.pull (y e) μ (ψ e),t,ht,fun e => ⟨?_,rfl,?_⟩,fun e => ?_,
    fun e j => ⟨(hl e j).1,?_⟩⟩
  · exact P599.pull_extraction (y e) (hψ e).1 (hy e).past (hy e).sources (hy e).raw
  · filter_upwards [(hψ e).2,(hψ 0).2] with ω a b
    exact (P599.surfaceInput_pull (y e) μ (ψ e) ω).trans (a.trans (b.symm.trans
      (P599.surfaceInput_pull (y 0) μ (ψ 0) ω).symm))
  · exact (P599.map_pull (hψ e).1 (hi e)).trans (hy e).law
  · exact (P599.map_pull (hψ e).1 (chartStage_measurable (hy e).raw j).aemeasurable).trans (hl e j).2

theorem Supply.mono {Λ : Measure SurfaceInput} {J : ℝ → Measure FullStage} {A B : Set ℝ} (h : Supply Λ J B)
    (hAB : A ⊆ B) : Supply Λ J A := fun P N hP ht => h P N (fun j => ⟨(hP j).1,hAB (hP j).2⟩) ht

/-- One extraction whose input law has sizes n = 1, 2, ... -/
theorem stageFamily_of (h4 : AllSizes) (hc : StandardCopy) (hp : PrefixChange) {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) {J₀ : ℝ → Measure FullStage}
    (hJ₀ : Supply (inputLaw x) J₀ wholeSizes) : ∃ L, StageFamily x L := by
  obtain ⟨J,hJ,hb⟩ := h4 _ J₀ hJ₀
  refine ⟨sizeLaw J,fun P hP => ?_,hb,fun σ hpos hσ => ?_⟩
  · obtain ⟨W,mW,-,w,hw,-,hl⟩ := realize hc hx hJ (.inr P) (zero_lt_one.trans_le hP)
    exact ⟨W,mW,w,hw,hl.symm⟩
  · obtain ⟨W,mW,-,h⟩ := glue (fun e j => stageScale x (σ e j)) (fun e j => stageLaw x (sizeLaw J) (σ e j))
      fun e R hR N => along hc hp hx hJ (σ e ∘ R) (fun j => hpos e _) ((hσ e).comp hR.tendsto_atTop) N
    exact ⟨W,mW,h⟩

/-- **The assembly.** -/
theorem couplingFamily_of (h4 : AllSizes) (hc : StandardCopy) (hp : PrefixChange) : CouplingFamily := by
  intro Ω _ x hx hs
  obtain ⟨⟨J₀,hJ₀⟩,-⟩ := hs
  exact stageFamily_of h4 hc hp hx hJ₀

end CriticalFK.P1599
#print axioms CriticalFK.P1599.couplingFamily_of
