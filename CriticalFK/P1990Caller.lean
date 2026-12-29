import CriticalFK.P1990Law
import CriticalFK.P1990Product

/-! P1990, part 5: **what is read of ONE caller.** w is its source, W its list of targets (points of the sphere). `full`: everything is read. Otherwise the source if it is in V, and the list
of the targets in V; for m > 0 also the source and the first m targets, wherever they are. The law of this reading for a rim law p, on the event that the first points avoid the balls (G),
is absolutely continuous with respect to that for p' (`caller_ac`), if p and p' are proportional on V. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1990
variable {E : Type} [MeasurableSpace E]

abbrev Seen (E : Type) := (Bool × E) × (ℕ → Bool × E) × (ℕ → Bool × E)

def readSource (e₀ : E) (V : Set E) (m : ℕ) (w : E) : Bool × E := enc e₀ (if 0 < m ∨ w ∈ V then some w else none)
def readFirst (e₀ : E) (m : ℕ) (W : ℕ → E) (i : ℕ) : Bool × E := enc e₀ (if i < m then some (W i) else none)
def readList (e₀ : E) (V : Set E) (m : ℕ) (W : ℕ → E) (k : ℕ) : Bool × E := enc e₀ (loc V (fun i => W (m + i)) k)

def read (e₀ : E) (V : Set E) (full : Bool) (m : ℕ) (x : E × (ℕ → E)) : Seen E :=
  if full = true then (enc e₀ (some x.1),(fun i => enc e₀ (some (x.2 i))),fun _ => enc e₀ none) else (readSource e₀ V m x.1,readFirst e₀ m x.2,readList e₀ V m x.2)

theorem readSource_measurable (e₀ : E) {V : Set E} (hV : MeasurableSet V) (m : ℕ) : Measurable (readSource e₀ V m) := by
  have : readSource e₀ V m = fun w => if 0 < m ∨ w ∈ V then (true,w) else (false,e₀) := by
    funext w; unfold readSource; split_ifs <;> rfl
  rw [this]
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (MeasurableSet.const _).union hV

theorem readFirst_coord (e₀ : E) (m i : ℕ) : Measurable fun w : E => enc e₀ (if i < m then some w else none) := by
  by_cases h : i < m
  · simp only [ite_eq_left h]; exact (by fun_prop : Measurable fun w : E => (true,w))
  · simp only [ite_eq_right h]; exact measurable_const

theorem readFirst_measurable (e₀ : E) (m : ℕ) : Measurable (readFirst e₀ m) :=
  measurable_pi_iff.2 fun i => (readFirst_coord e₀ m i).comp (measurable_pi_apply i)

theorem readList_measurable (e₀ : E) {V : Set E} (hV : MeasurableSet V) (m : ℕ) : Measurable (readList e₀ V m) :=
  (loc_measurable hV e₀).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)

theorem read_measurable (e₀ : E) {V : Set E} (hV : MeasurableSet V) (full : Bool) (m : ℕ) : Measurable (read e₀ V full m) := by
  unfold read
  cases full with
  | true =>
    simp only [ite_true]
    refine (by fun_prop : Measurable fun x : E × (ℕ → E) => (true,x.1)).prodMk (Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) measurable_const)
    exact measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact ((readSource_measurable e₀ hV m).comp measurable_fst).prodMk (((readFirst_measurable e₀ m).comp measurable_snd).prodMk ((readList_measurable e₀ hV m).comp measurable_snd))

/-! What equal readings say. -/

omit [MeasurableSpace E] in
theorem read_full {e₀ : E} {V : Set E} {m : ℕ} {x y : E × (ℕ → E)} (h : read e₀ V true m x = read e₀ V true m y) : x = y := by
  simp only [read, ite_true, Prod.mk.injEq] at h
  exact Prod.ext (Option.some.inj (enc_injective e₀ h.1)) (funext fun i => Option.some.inj (enc_injective e₀ (congrFun h.2.1 i)))

omit [MeasurableSpace E] in
theorem read_part {e₀ : E} {V : Set E} {m : ℕ} {x y : E × (ℕ → E)} (h : read e₀ V false m x = read e₀ V false m y) :
    (0 < m → x.1 = y.1 ∧ ∀ i < m, x.2 i = y.2 i) ∧ (x.1 ∈ V ∨ y.1 ∈ V → x.1 = y.1) ∧ loc V x.2 = loc V y.2 := by
  simp only [read, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
  obtain ⟨h1,h2,h3⟩ := h
  have a1 := enc_injective e₀ h1
  have a2 : ∀ i < m, x.2 i = y.2 i := fun i hi => by
    have := enc_injective e₀ (congrFun h2 i)
    rw [ite_eq_left hi, ite_eq_left hi] at this; exact Option.some.inj this
  refine ⟨fun hm => ⟨?_,a2⟩,?_,loc_append a2 (funext fun k => enc_injective e₀ (congrFun h3 k))⟩
  · rw [ite_eq_left (Or.inl hm), ite_eq_left (Or.inl hm)] at a1; exact Option.some.inj a1
  · rintro (hx | hx)
    · rw [ite_eq_left (Or.inr hx)] at a1
      split_ifs at a1; exact Option.some.inj a1
    · rw [ite_eq_left (c := 0 < m ∨ y.1 ∈ V) (Or.inr hx)] at a1
      split_ifs at a1; exact Option.some.inj a1

/-! Laws. -/

/-- Source and targets, independent with law p. -/
def endsOf (p : Measure E) : Measure (E × (ℕ → E)) := p.prod (Measure.infinitePi fun _ : ℕ => p)

/-- The first points avoid the balls. -/
def Clear (G : Set E) (m : ℕ) : Set (E × (ℕ → E)) := {x | 0 < m → x.1 ∈ G ∧ ∀ i < m, x.2 i ∈ G}

theorem first_measurable {G : Set E} (hG : MeasurableSet G) (m : ℕ) : MeasurableSet {W : ℕ → E | ∀ i ∈ Finset.range m, W i ∈ G} :=
  MeasurableSet.pi (s := ((Finset.range m : Finset ℕ) : Set ℕ)) (Finset.range m).countable_toSet fun _ _ => hG

theorem clear_eq (G : Set E) (m : ℕ) : Clear G m = {w | 0 < m → w ∈ G} ×ˢ {W | ∀ i ∈ Finset.range m, W i ∈ G} := by
  ext ⟨w,W⟩
  simp only [Clear, mem_ofPred_eq, mem_prod, Finset.mem_range]
  constructor
  · intro h; exact ⟨fun hm => (h hm).1,fun i hi => (h (by omega)).2 i hi⟩
  · rintro ⟨h1,h2⟩ hm; exact ⟨h1 hm,h2⟩

variable {p p' : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure p'] {V G : Set E}

theorem source_ac (e₀ : E) (hV : MeasurableSet V) (hG : MeasurableSet G) {c : ℝ≥0∞} (h : p.restrict V = c • p'.restrict V) (h' : p Vᶜ ≠ 0 → p' Vᶜ ≠ 0) {m : ℕ}
    (hm : 0 < m → p.restrict G ≪ p') : (p.restrict {w | 0 < m → w ∈ G}).map (readSource e₀ V m) ≪ p'.map (readSource e₀ V m) := by
  have mr := readSource_measurable e₀ hV m
  by_cases h0 : 0 < m
  · have : {w | 0 < m → w ∈ G} = G := by ext w; simp [h0]
    rw [this]; exact (hm h0).map mr
  · have : {w | 0 < m → w ∈ G} = univ := by ext w; simp [h0]
    rw [this, Measure.restrict_univ]
    refine Measure.AbsolutelyContinuous.mk fun N hN hz => ?_
    rw [Measure.map_apply mr hN] at hz ⊢
    have hM := mr hN
    have a : p (readSource e₀ V m ⁻¹' N ∩ V) = 0 := by
      have h1 := congrArg (fun μ : Measure E => μ (readSource e₀ V m ⁻¹' N)) h
      simp only [Measure.smul_apply, Measure.restrict_apply hM, smul_eq_mul] at h1
      rw [h1, measure_mono_null inter_subset_left hz, mul_zero]
    have b : p (readSource e₀ V m ⁻¹' N ∩ Vᶜ) = 0 := by
      by_cases hb : (readSource e₀ V m ⁻¹' N ∩ Vᶜ).Nonempty
      · obtain ⟨w,hw,hw'⟩ := hb
        have e : ∀ v ∉ V, readSource e₀ V m v = enc e₀ none := fun v hv => by unfold readSource; rw [ite_eq_right (by tauto)]
        have h1 : Vᶜ ⊆ readSource e₀ V m ⁻¹' N := fun v hv => by
          change readSource e₀ V m v ∈ N; rw [e v hv, ← e w hw']; exact hw
        have h2 : p' Vᶜ = 0 := measure_mono_null h1 hz
        exact measure_mono_null inter_subset_right (not_not.1 fun h3 => h' h3 h2)
      · rw [not_nonempty_iff_eq_empty.1 hb, measure_empty]
    rw [← measure_inter_add_sdiff _ hV, a, zero_add]; exact b

omit [IsProbabilityMeasure p'] in
theorem first_ac [IsProbabilityMeasure p'] (e₀ : E) (hG : MeasurableSet G) {m : ℕ} (hm : 0 < m → p.restrict G ≪ p') :
    ((Measure.infinitePi fun _ : ℕ => p).restrict {W | ∀ i ∈ Finset.range m, W i ∈ G}).map (readFirst e₀ m) ≪ (Measure.infinitePi fun _ : ℕ => p').map (readFirst e₀ m) := by
  let ν : ℕ → Measure E := fun k => if k < m then p' else p
  have iν : ∀ k, IsProbabilityMeasure (ν k) := fun k => by simp only [ν]; split_ifs <;> infer_instance
  have h1 := product_ac (ν := ν) (B := fun _ => G) (fun _ => hG) (Finset.range m) (fun _ => p) (fun k hk => by simp only [ν]; rw [ite_eq_right (by simpa using hk)])
    fun k hk => by
      have hk := Finset.mem_range.1 hk
      simp only [ν]; rw [ite_eq_left hk]; exact hm (by omega)
  have h2 : (Measure.infinitePi ν).map (readFirst e₀ m) = (Measure.infinitePi fun _ : ℕ => p').map (readFirst e₀ m) := by
    have e1 := Measure.infinitePi_map_pi ν fun i => readFirst_coord e₀ m i
    have e2 := Measure.infinitePi_map_pi (fun _ : ℕ => p') fun i => readFirst_coord e₀ m i
    refine e1.trans (Eq.trans ?_ e2.symm)
    congr 1; funext i
    by_cases hi : i < m
    · simp only [ν, ite_eq_left hi]
    · simp only [ν, ite_eq_right hi]; rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  rw [← h2]; exact h1.map (readFirst_measurable e₀ m)

/-- The law of the reading as a product. -/
theorem read_law (e₀ : E) (hV : MeasurableSet V) (hG : MeasurableSet G) (m : ℕ) : ((endsOf p).restrict (Clear G m)).map (read e₀ V false m) =
    ((p.restrict {w | 0 < m → w ∈ G}).map (readSource e₀ V m)).prod ((((Measure.infinitePi fun _ : ℕ => p).restrict {W | ∀ i ∈ Finset.range m, W i ∈ G}).map (readFirst e₀ m)).prod
      ((Measure.infinitePi fun _ : ℕ => p).map fun W k => enc e₀ (loc V W k))) := by
  let P := Measure.infinitePi fun _ : ℕ => p
  let H : Set (ℕ → E) := {W | ∀ i ∈ Finset.range m, W i ∈ G}
  have mH : MeasurableSet H := first_measurable hG m
  have m1 := readSource_measurable e₀ hV m
  have m2 := readFirst_measurable (E := E) e₀ m
  have m3 := readList_measurable e₀ hV m
  have m4 := loc_measurable hV e₀
  have mg := glueAt_measurable (S := E) m
  have e0 : read e₀ V false m = Prod.map (readSource e₀ V m) fun W => (readFirst e₀ m W,readList e₀ V m W) := by
    funext x; simp only [read, Bool.false_eq_true, ite_false]; rfl
  have e1 : (P.restrict H).map (fun W => (readFirst e₀ m W,readList e₀ V m W)) = ((P.restrict H).map (readFirst e₀ m)).prod (P.map fun W k => enc e₀ (loc V W k)) := by
    have h1 : P.restrict H = ((P.restrict H).prod P).map (glueAt m) := by
      have h2 : glueAt m ⁻¹' H = H ×ˢ (univ : Set (ℕ → E)) := by
        ext ⟨Y,Z⟩
        simp only [H, mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true, glueAt, Finset.mem_range]
        exact forall_congr' fun i => imp_congr_right fun hi => by rw [ite_eq_left hi]
      conv_lhs => rw [show P = (P.prod P).map (glueAt m) from (glueAt_law p m).symm]
      rw [Measure.restrict_map mg mH, h2, ← Measure.prod_restrict, Measure.restrict_univ]
    have h3 : (fun W => (readFirst e₀ m W,readList e₀ V m W)) ∘ glueAt m = Prod.map (readFirst e₀ m) fun W k => enc e₀ (loc V W k) := by
      funext ⟨Y,Z⟩
      refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
      · simp only [Function.comp_apply, Prod.map_apply, readFirst, glueAt]
        by_cases hi : i < m
        · simp only [ite_eq_left hi]
        · simp only [ite_eq_right hi]
      · simp only [Function.comp_apply, Prod.map_apply, readList, glueAt]
        congr 2; funext i
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    conv_lhs => rw [h1]
    rw [Measure.map_map (m2.prodMk m3) mg, h3, Measure.map_prod_map _ _ m2 m4]
  have mD : MeasurableSet {w | 0 < m → w ∈ G} := (MeasurableSet.const _).imp hG
  rw [clear_eq, endsOf, ← Measure.prod_restrict, e0, ← Measure.map_prod_map _ _ m1 (m2.prodMk m3)]
  exact congrArg _ e1

/-- **One caller.** -/
theorem caller_ac (e₀ : E) (hV : MeasurableSet V) (hG : MeasurableSet G) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (h : p.restrict V = c • p'.restrict V) (h' : p Vᶜ ≠ 0 → p' Vᶜ ≠ 0)
    {m : ℕ} (hm : 0 < m → p.restrict G ≪ p') : ((endsOf p).restrict (Clear G m)).map (read e₀ V false m) ≪ (endsOf p').map (read e₀ V false m) := by
  have h1 := read_law (p := p') e₀ hV MeasurableSet.univ m
  have h2 : Clear (univ : Set E) m = univ := by ext x; simp [Clear]
  rw [h2, Measure.restrict_univ] at h1
  rw [read_law e₀ hV hG, h1]
  have h3 : ∀ {A : Type} [MeasurableSpace A] (μ : Measure A) (Q : Set A), (∀ a, a ∈ Q) → μ.restrict Q = μ := fun μ Q hQ => by
    rw [eq_univ_of_forall hQ, Measure.restrict_univ]
  rw [h3 p' _ fun a => by simp, h3 (Measure.infinitePi fun _ : ℕ => p') _ fun a => by simp, loc_same hV hc hc' h e₀]
  exact (source_ac e₀ hV hG h h' hm).prod ((first_ac e₀ hG hm).prod Measure.AbsolutelyContinuous.rfl)

/-- A caller whose rim does not meet V shows nothing. -/
theorem caller_none (e₀ : E) (h : p V = 0) : (endsOf p).map (read e₀ V false 0) = Measure.dirac (enc e₀ none,(fun _ => enc e₀ none),fun _ => enc e₀ none) := by
  have h0 := measure_eq_zero_iff_ae_notMem.1 h
  have h1 : ∀ᵐ x ∂endsOf p, x.1 ∉ V := Measure.quasiMeasurePreserving_fst.ae h0
  have h2 : ∀ᵐ x ∂endsOf p, ∀ i, x.2 i ∉ V := Measure.quasiMeasurePreserving_snd.ae
    (ae_all_iff.2 fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => p) i).quasiMeasurePreserving.ae h0)
  have ip : IsProbabilityMeasure (endsOf p) := by unfold endsOf; infer_instance
  rw [Measure.map_congr (g := fun _ => (enc e₀ none,(fun _ => enc e₀ none),fun _ => enc e₀ none)), Measure.map_const, measure_univ, one_smul]
  filter_upwards [h1,h2] with x a b
  simp only [read, Bool.false_eq_true, ite_false]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun k => ?_))
  · simp only [readSource]; rw [ite_eq_right (by simpa using a)]
  · simp only [readFirst]; rw [ite_eq_right (by omega)]
  · simp only [readList]; rw [loc_none fun i => b _]

end CriticalFK.P1990
#print axioms CriticalFK.P1990.caller_ac
#print axioms CriticalFK.P1990.caller_none
