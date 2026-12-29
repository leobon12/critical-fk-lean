import CriticalFK.P1400Read

/-! P1400: under the original law, for fixed addresses, the product over separated levels of
`1 + density` has at most an exponential moment in the number of levels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P1400
open I01 S08 P574 P577

variable {d p : ℕ} {e : PassageCase} {t : Fin d → ℤ} {a : Fin d}

/-- The anchor distances, or zero if there is no charge. -/
def anchorOf (e : PassageCase) (r P : ℝ) (t : Fin d → ℤ) (a : Fin d) (x₀ : HelperSample)
    (b : Fin 2) : ℤ :=
  match theCharge e r t a x₀ with
  | none => 0
  | some q => anchor e P t a x₀ q b

def inBox (e : PassageCase) (P : ℝ) (z : Fin 2 → ℤ) : Prop := ∀ b, |z b| ≤ recordBound e P

/-- The factor of a level as a function of the raw block and of the position before it. -/
def rawFactor (e : PassageCase) (r P : ℝ) (t : Fin d → ℤ) (a : Fin d)
    (h : MainContents → HelperPart → ℝ≥0∞) (x₀ : HelperSample) (B : List RawMove)
    (z : Fin 2 → ℤ) : ℝ≥0∞ :=
  if inBox e P (z + anchorOf e r P t a x₀) then
    h (mainContents (theRecord e r P t a x₀)) ⟨some (helperInner e r, B),
      z + anchorOf e r P t a x₀⟩ else 0

lemma Y_le {r P : ℝ} (hh : e.hasHelper = true) (hcut : helperInner e r ≤ helperOuterCut e r)
    (h : MainContents → HelperPart → ℝ≥0∞) {x x₀ : HelperSample} {v : ℕ}
    (hp : x.main.1 = x₀.main.1)
    (hist : helperHistory x t v e.prescription = helperHistory x₀ t v e.prescription)
    (hv : (theAperture e r t a x.trace).step = v) (hb : ¬ InBlock e r (t a).toNat v) :
    let l := helperAugmentedWord x t v e.prescription
    Y e r P t a h x ≤ if helperOuterCut e r ≤ l.length then rawFactor e r P t a h x₀
      (blockAt (helperInner e r) (helperOuterCut e r - helperInner e r) (seq l))
      (walk (seq l) (helperInner e r)) else 0 := by
  intro l
  unfold Y
  split_ifs with hG hl hl
  · obtain ⟨hw,he⟩ := P587.history_words hp hist
    obtain ⟨q,hq,hlen,-,hoff⟩ := hG
    obtain ⟨q₀,hq₀,h1,h2,h3⟩ := charge_congr hp hw (by rw [hv]; exact he) hq
    obtain ⟨hA,-,-,-,-,hrun⟩ := charge_facts hq
    rw [hA, hv] at hrun
    have hbud := helperRun_budget hrun
    have hy : ∀ i < q.run.trace.steps.length,
        seq l i = seq ((P587.runWord q.run).map forgetStep) i := by
      intro i hi
      rw [← increment_word q.run (runTape x d v e.prescription).tail hi]
      have hi' : i < F14.segmentBudget q.run.filling.1 := by omega
      simp only [l, helperAugmentedWord, hrun, seq, List.getElem?_map, List.getElem?_range hi',
        Option.map_some, Option.getD_some]
    have hH := helper_read (P := P) hh hcut hq hlen hy
    have hanc : (fun b => walk (seq l) (helperInner e r) b + anchor e P t a x q b) =
        walk (seq l) (helperInner e r) + anchorOf e r P t a x₀ := by
      funext b
      rw [Pi.add_apply]
      congr 1
      unfold anchorOf
      rw [hq₀]
      exact (anchor_congr hp hw h1 h2 h3 b).symm
    rw [hanc] at hH
    have hoth : others v x.main = others v x₀.main := by
      rw [← others_history x t v e.prescription, hist, others_history]
    have hM := main_congr (P := P) (t := t) (a := a) (e := e) (r := r) hp hw fun j hj =>
      steps_of_others hoth fun hjv => hb (hjv ▸ hj)
    have hbox : inBox e P (walk (seq l) (helperInner e r) + anchorOf e r P t a x₀) := by
      have : (theRecord e r P t a x).helperOffsets =
          walk (seq l) (helperInner e r) + anchorOf e r P t a x₀ := congrArg HelperPart.offsets hH
      intro b
      rw [← this]; exact hoff b
    unfold rawFactor
    rw [ite_eq_left hbox, hH, hM]
  · exfalso
    obtain ⟨q,hq,hlen,-,-⟩ := hG
    obtain ⟨hA,-,-,-,-,hrun⟩ := charge_facts hq
    rw [hA, hv] at hrun
    have hbud := helperRun_budget hrun
    refine hl ?_
    simp only [l, helperAugmentedWord, hrun, List.length_map, List.length_range]
    omega
  · exact zero_le
  · exact zero_le

/-- What is needed of the levels in one residue class. -/
structure Separated (e : PassageCase) (p₀ : ℕ) (S : Finset ℤ) (r P : ℤ → ℝ)
    (h : ℤ → MainContents → HelperPart → ℝ≥0∞) (κ : ℤ → ℝ≥0∞) (K : ℝ≥0∞) : Prop where
  cut : ∀ i ∈ S, helperInner e (r i) ≤ helperOuterCut e (r i)
  inner : ∀ i ∈ S, innerCut e (r i) ≤ outerCut e (r i) true
  small : ∀ i ∈ S, smallBudget p₀ < helperOuterCut e (r i)
  sep : ∀ i ∈ S, ∀ j ∈ S, i < j → 2 * helperOuterCut e (r j) ≤ helperInner e (r i)
  mass : ∀ i ∈ S, ∀ T, 2 * T ≤ helperInner e (r i) → ∀ z,
    raw {x | walk x (helperInner e (r i) - T) = z} ≤ κ i
  mean : ∀ i ∈ S, ∀ m, κ i * ∑' z : Fin 2 → ℤ, ∫⁻ y, (if inBox e (P i) z then
    h i m ⟨some (helperInner e (r i),
      blockAt 0 (helperOuterCut e (r i) - helperInner e (r i)) y), z⟩ else 0) ∂raw ≤ K

lemma Separated.mono {p₀ : ℕ} {S S' : Finset ℤ} {r P : ℤ → ℝ}
    {h : ℤ → MainContents → HelperPart → ℝ≥0∞} {κ : ℤ → ℝ≥0∞} {K : ℝ≥0∞}
    (H : Separated e p₀ S r P h κ K) (hS : S' ⊆ S) : Separated e p₀ S' r P h κ K :=
  ⟨fun i hi => H.cut i (hS hi), fun i hi => H.inner i (hS hi), fun i hi => H.small i (hS hi),
    fun i hi j hj => H.sep i (hS hi) j (hS hj), fun i hi => H.mass i (hS hi),
    fun i hi => H.mean i (hS hi)⟩

/-- The raw walk of finite length. -/
lemma raw_factors {p₀ : ℕ} {S : Finset ℤ} {r P : ℤ → ℝ}
    {h : ℤ → MainContents → HelperPart → ℝ≥0∞} {κ : ℤ → ℝ≥0∞} {K : ℝ≥0∞}
    (H : Separated e p₀ S r P h κ K) (x₀ : HelperSample) (L : ℕ) :
    ∫⁻ b, ∏ i ∈ S, (1 + if helperOuterCut e (r i) ≤ (List.ofFn b).length then
        rawFactor e (r i) (P i) t a (h i) x₀
          (blockAt (helperInner e (r i)) (helperOuterCut e (r i) - helperInner e (r i))
            (seq (List.ofFn b)))
          (walk (seq (List.ofFn b)) (helperInner e (r i))) else 0)
      ∂rawWordLaw S03.cStar S03.f S03.gTilde L ≤ (1+K)^S.card := by
  have hr : raw.map (fun (x : ℕ → RawMove) (i : Fin L) => x i.val) =
      rawWordLaw S03.cStar S03.f S03.gTilde L := by
    rw [iid_comp rho Fin.val_injective]
    exact Measure.infinitePi_eq_pi _
  rw [← hr, lintegral_map (measurable_of_countable _) (by fun_prop)]
  set S' := S.filter fun i => helperOuterCut e (r i) ≤ L with hS'
  have hsub : S' ⊆ S := Finset.filter_subset _ _
  have H' := H.mono hsub
  have hK : (1:ℝ≥0∞) ≤ 1+K := le_self_add
  refine le_trans (le_of_eq ?_) ((blocks_bound S' (fun i => helperInner e (r i))
    (fun i => helperOuterCut e (r i) - helperInner e (r i))
    (fun i => rawFactor e (r i) (P i) t a (h i) x₀) κ (K := K) ?_ H'.mass ?_).trans
      (pow_le_pow_right₀ hK (Finset.card_le_card hsub)))
  · refine lintegral_congr fun x => ?_
    rw [hS', Finset.prod_filter]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [List.length_ofFn]
    split_ifs with hL
    · have hc := H.cut i hi
      have hx : ∀ j < L, seq (List.ofFn fun i : Fin L => x i.val) j = x j := fun j hj => by
        simp [seq, hj]
      rw [block_eq fun j hj => hx j (by omega), walk_eq fun j hj => hx j (by omega)]
    · simp
  · intro i hi j hj hij
    have := H'.sep i hi j hj hij
    have := H'.cut j hj
    omega
  · intro i hi
    refine le_trans (le_of_eq ?_) (H'.mean i hi (mainContents (theRecord e (r i) (P i) t a x₀)))
    congr 1
    exact (Equiv.addRight (anchorOf e (r i) (P i) t a x₀)).tsum_eq fun z => ∫⁻ y,
      (if inBox e (P i) z then h i (mainContents (theRecord e (r i) (P i) t a x₀))
        ⟨some (helperInner e (r i), blockAt 0 (helperOuterCut e (r i) - helperInner e (r i)) y),
          z⟩ else 0) ∂raw

/-- All levels which see the same offspring disk. -/
theorem child_moment {C : ℝ≥0∞} {p₀ : ℕ} (hF : Fresh C p₀)
    [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p) (hh : e.hasHelper = true)
    (hk : e.prescription < 2*d) {S : Finset ℤ} {r P : ℤ → ℝ}
    {h : ℤ → MainContents → HelperPart → ℝ≥0∞} {κ : ℤ → ℝ≥0∞} {K : ℝ≥0∞}
    (H : Separated e p₀ S r P h κ K) (hne : S.Nonempty) (w : F14.Word) (v : ℕ)
    (hv : ∀ i ∈ S, ¬ InBlock e (r i) (t a).toNat v ∧ ∀ x : HelperSample, x.main.1 = p →
      x.main.word = w → (theAperture e (r i) t a x.trace).step = v)
    (o : Others) (ho : o.1 = w) :
    ∫⁻ x in {x : HelperSample | others v x.main = o},
        ∏ i ∈ S, (1 + Y e (r i) (P i) t a (h i) x) ∂helperLaw d p ≤
      ((C+1) * (1+K))^S.card * helperLaw d p {x | others v x.main = o} := by
  set k := e.prescription
  let Rep : S20.HelperHistory → HelperSample → Prop := fun η x₀ =>
    x₀.main.1 = p ∧ x₀.main.word = w ∧ helperHistory x₀ t v k = η
  let G : HelperSample → List RawMove → ℝ≥0∞ := fun x₀ l => ∏ i ∈ S,
    (1 + if helperOuterCut e (r i) ≤ l.length then rawFactor e (r i) (P i) t a (h i) x₀
      (blockAt (helperInner e (r i)) (helperOuterCut e (r i) - helperInner e (r i)) (seq l))
      (walk (seq l) (helperInner e (r i))) else 0)
  let F : S20.HelperHistory → List RawMove → ℝ≥0∞ := fun η l =>
    if hx : (η.available = true ∧ p₀ ≤ η.startingPerimeter) ∧ ∃ x₀, Rep η x₀ then
      G hx.2.choose l else 1
  let Φ : HelperSample → ℝ≥0∞ := fun x => if x.main.word = w then
    ∏ i ∈ S, (1 + Y e (r i) (P i) t a (h i) x) else 0
  have hκ : (1:ℝ≥0∞) ≤ (1+K)^S.card := one_le_pow₀ le_self_add
  have h1 := one_disk (d := d) hF hp t v ⟨k,hk⟩ Φ F hκ ?_ ?_ ?_ o
  · refine le_trans (le_of_eq ?_) (h1.trans ?_)
    · refine setLIntegral_congr_fun .of_discrete fun x hx => ?_
      have hx' : others v x.main = o := hx
      have : x.main.word = w := by rw [← ho, ← hx']; rfl
      simp only [Φ, this, ite_true]
    · gcongr
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ le_add_self hne.card_pos.ne'
  · intro x hx
    by_cases hxw : x.main.word = w
    swap
    · simp only [Φ, hxw, ite_false]; exact zero_le
    simp only [Φ, hxw, ite_true]
    set η := helperHistory x t v k with hη
    by_cases hg : η.available = true ∧ p₀ ≤ η.startingPerimeter
    · have hex : ∃ x₀, Rep η x₀ := ⟨x,hx,hxw,rfl⟩
      have hc := hex.choose_spec
      simp only [F, dite_eq_left (⟨hg,hex⟩ : (η.available = true ∧ p₀ ≤ η.startingPerimeter) ∧
        ∃ x₀, Rep η x₀)]
      refine Finset.prod_le_prod fun i hi => add_le_add_right ?_ 1
      exact Y_le hh (H.cut i hi) (h i) (hx.trans hc.1.symm) (hη.symm.trans hc.2.2.symm)
        ((hv i hi).2 x hx hxw) (hv i hi).1
    · simp only [F, hg, false_and, dite_false]
      refine le_of_eq (Finset.prod_eq_one fun i hi => ?_)
      have : ¬ Good e (r i) (P i) t a x := by
        rintro ⟨q,hq,hlen,-,-⟩
        obtain ⟨hA,-,-,-,-,hrun⟩ := charge_facts hq
        rw [hA, (hv i hi).2 x hx hxw] at hrun
        have hbud := helperRun_budget hrun
        have hf := hist_facts hrun
        refine hg ⟨hf.1,?_⟩
        by_contra hlt
        rw [show η.startingPerimeter = q.run.filling.1 from hf.2] at hlt
        have h5 : F14.segmentBudget q.run.filling.1 ≤ smallBudget p₀ :=
          Finset.le_sup (f := F14.segmentBudget) (Finset.mem_range.mpr (not_le.mp hlt))
        have := H.small i hi
        omega
      rw [Y, ite_eq_right this, add_zero]
  · intro η hη l
    simp only [F, hη, false_and, dite_false]; exact le_rfl
  · intro η
    by_cases hx : (η.available = true ∧ p₀ ≤ η.startingPerimeter) ∧ ∃ x₀, Rep η x₀
    · simp only [F, dite_eq_left hx]
      exact raw_factors H _ _
    · simp only [F, dite_eq_right hx]
      simpa using hκ

/-- All levels. -/
theorem levels_moment {C : ℝ≥0∞} {p₀ : ℕ} (hF : Fresh C p₀)
    [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p) (hh : e.hasHelper = true)
    (hk : e.prescription < 2*d) {S : Finset ℤ} {r P : ℤ → ℝ}
    {h : ℤ → MainContents → HelperPart → ℝ≥0∞} {κ : ℤ → ℝ≥0∞} {K : ℝ≥0∞}
    (H : Separated e p₀ S r P h κ K) (t : Fin d → ℤ) (a : Fin d) :
    ∫⁻ x, ∏ i ∈ S, (1 + Y e (r i) (P i) t a (h i) x) ∂helperLaw d p ≤
      ((C+1) * (1+K))^S.card := by
  set k := e.prescription with hkd
  set A := (C+1) * (1+K) with hA
  have hA1 : 1 ≤ A := one_le_mul le_add_self le_self_add
  let W : F14.Word → Set HelperSample := fun w => {x | x.main.word = w}
  have hW : (univ : Set HelperSample) = ⋃ w, W w := by ext x; simp [W]
  have hWm : ∀ w, MeasurableSet (W w) := fun _ => .of_discrete
  have hWd : Pairwise (Function.onFun Disjoint W) := by
    intro w w' h
    rw [Function.onFun, Set.disjoint_left]
    exact fun z h1 h2 => h (h1.symm.trans h2)
  have hperi : ∀ᵐ x ∂helperLaw d p, x.main.1 = p := by
    rw [ae_iff, helperLaw_apply, lintegral_eq_zero_iff (measurable_of_countable _)]
    filter_upwards [finite_perimeter p] with z hz
    have : withTapes d z ⁻¹' {x : HelperSample | ¬ x.main.1 = p} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => hω hz
    simp [this]
  have hone : ∀ w, ∫⁻ x in W w, ∏ i ∈ S, (1 + Y e (r i) (P i) t a (h i) x) ∂helperLaw d p ≤
      A^S.card * helperLaw d p (W w) := by
    intro w
    by_cases hne : ∃ x₀ : HelperSample, x₀.main.word = w ∧ x₀.main.1 = p
    swap
    · have h0 : helperLaw d p (W w) = 0 :=
        measure_mono_null (fun x hx h => hne ⟨x,hx,h⟩) (ae_iff.mp hperi)
      rw [setLIntegral_measure_zero _ _ h0]; exact zero_le
    obtain ⟨x₀,hw₀,hp₀⟩ := hne
    set T := x₀.trace with hT
    have hTl : T.steps.length = w.length := by
      rw [← hw₀, ← P587.steps_word, List.length_map]
    let u : ℤ → ℕ := fun i => (theAperture e (r i) t a T).step
    have hap : ∀ x : HelperSample, x.main.1 = p → x.main.word = w → ∀ i,
        theAperture e (r i) t a x.trace = theAperture e (r i) t a T := fun x h1 h2 i =>
      theAperture_congr (h1.trans hp₀.symm) (h2.trans hw₀.symm)
    set Sg := S.filter fun i => (theAperture e (r i) t a T).kind ≠ .none ∧
      (theAperture e (r i) t a T).kind ≠ .initialWall ∧ u i ≤ w.length ∧
      outerCut e (r i) false ≤ (t a).toNat with hSg
    have hSgS : Sg ⊆ S := Finset.filter_subset _ _
    have hfac : ∀ i ∈ Sg, (theAperture e (r i) t a T).kind ≠ .none ∧
        (theAperture e (r i) t a T).kind ≠ .initialWall ∧ u i ≤ w.length ∧
        outerCut e (r i) false ≤ (t a).toNat := fun i hi => (Finset.mem_filter.1 hi).2
    have hfar : ∀ i ∈ Sg, _ := fun i hi => aperture_far (T := T) (hfac i hi).2.2.2
      (H.inner i (hSgS hi)) (hfac i hi).1 (hfac i hi).2.1
    let U := Sg.image u
    let D : ℕ → Finset ℤ := fun v => Sg.filter fun i => u i = v
    let Φ : ℕ → HelperSample → ℝ≥0∞ := fun v x => ∏ i ∈ D v, (1 + Y e (r i) (P i) t a (h i) x)
    have hD : ∀ {v i}, i ∈ D v → i ∈ Sg ∧ u i = v := fun hi => Finset.mem_filter.1 hi
    have hUw : ∀ v ∈ U, v ≤ w.length := fun v hv => by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hv; exact (hfac i hi).2.2.1
    have hprod : ∀ x : HelperSample, x.main.1 = p → x.main.word = w →
        ∏ i ∈ S, (1 + Y e (r i) (P i) t a (h i) x) = ∏ v ∈ U, Φ v x := by
      intro x h1 h2
      have e1 : ∏ i ∈ S, (1 + Y e (r i) (P i) t a (h i) x) =
          ∏ i ∈ Sg, (1 + Y e (r i) (P i) t a (h i) x) := by
        refine (Finset.prod_subset hSgS fun i hi hn => ?_).symm
        have : ¬ Good e (r i) (P i) t a x := by
          rintro ⟨q,hq,-,hb,-⟩
          obtain ⟨g1,g2,g3,g4,-,-⟩ := charge_facts hq
          rw [g1, hap x h1 h2 i] at g2 g3 g4
          refine hn (Finset.mem_filter.2 ⟨hi,g2,g3,?_,hb⟩)
          have : x.trace.steps.length = w.length := by
            rw [← h2, ← P587.steps_word, List.length_map]
          exact this ▸ g4
        rw [Y, ite_eq_right this, add_zero]
      rw [e1]
      exact (Finset.prod_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem u hi) _).symm
    calc _ = ∫⁻ x in W w, ∏ v ∈ U, Φ v x ∂helperLaw d p := by
          refine lintegral_congr_ae ?_
          rw [Filter.EventuallyEq, ae_restrict_iff' (hWm w)]
          filter_upwards [hperi] with x h1 h2 using hprod x h1 h2
      _ ≤ (∏ v ∈ U, A^(D v).card) * helperLaw d p (W w) := by
          refine children hk w Φ (fun v => A^(D v).card) U ?_ ?_ ?_
          · -- the coins
            intro v hv z hz hzw ω ω' hω
            refine Finset.prod_congr rfl fun i hi => ?_
            obtain ⟨hi1,hi2⟩ := hD hi
            congr 1
            have hu : (theAperture e (r i) t a (withTapes d z ω).trace).step = v := by
              rw [hap (withTapes d z ω) hz hzw i]; exact hi2
            refine Y_congr hh (H.cut i (hSgS hi1)) (h i) rfl rfl (fun _ _ => rfl) fun j hj => ?_
            rw [hu]
            unfold P587.earlier
            rw [(history_congr z t (lt_of_le_of_lt hj hk) (hzw ▸ hUw v hv) (ω := ω) (ω' := ω')
              fun j' hj' c hc => hω j' (hj'.trans hj) c hc).2]
          · -- the farthest disk
            intro U' hU' hne
            have hstep : ∀ v₀ ∈ U', ∀ v ∈ U', v ≠ v₀ → v < w.length →
                (∀ i ∈ D v, ¬ InBlock e (r i) (t a).toNat v₀) → ∀ z z' : FiniteBalancedSample,
                z.1 = p → z'.1 = p → z.word = w → others v₀ z = others v₀ z' → ∀ ω,
                Φ v (withTapes d z ω) = Φ v (withTapes d z' ω) := by
              intro v₀ hv₀ v hv hvv hvw hblk z z' hz hz' hzw ho ω
              have hzw' : z'.word = w := (congrArg Prod.fst ho).symm.trans hzw
              refine Finset.prod_congr rfl fun i hi => ?_
              obtain ⟨hi1,hi2⟩ := hD hi
              congr 1
              have hu : (theAperture e (r i) t a (withTapes d z ω).trace).step = v := by
                rw [hap (withTapes d z ω) hz hzw i]; exact hi2
              have hpp : (withTapes d z ω).main.1 = (withTapes d z' ω).main.1 := hz.trans hz'.symm
              have hww : (withTapes d z ω).main.word = (withTapes d z' ω).main.word :=
                hzw.trans hzw'.symm
              refine Y_congr hh (H.cut i (hSgS hi1)) (h i) hpp hww
                (fun j hj => steps_of_others ho fun hjv => hblk i hi (hjv ▸ hj)) fun j hj => ?_
              rw [hu]
              have hfil : (balancedTrace z.code).fillingAt v = (balancedTrace z'.code).fillingAt v := by
                have h2 := steps_of_others ho hvv
                have hl : v < (balancedTrace z.code).steps.length := by
                  have := congrArg List.length (main_word z)
                  rw [List.length_map, hzw] at this
                  omega
                have h3 := List.getElem?_eq_getElem hl
                unfold SegmentTrace.fillingAt
                rw [← h2, h3]
                rfl
              have hj' := lt_of_le_of_lt hj hk
              have hl1 : z.word.length = w.length := by rw [hzw]
              have hl2 : z'.word.length = w.length := by rw [hzw']
              unfold P587.earlier
              rw [run_withTapes z t ω hj' (by omega) ω, run_withTapes z' t ω hj' (by omega) ω, hfil,
                P587.seed_eq hpp hww]
            by_cases hf : e.half.forward = false
            · refine ⟨U'.min' hne, U'.min'_mem hne, fun v hv hvv => ?_⟩
              have hlt : U'.min' hne < v := lt_of_le_of_ne (U'.min'_le v hv) hvv.symm
              have hall : ∀ i ∈ D v, v < w.length ∧ ¬ InBlock e (r i) (t a).toNat (U'.min' hne) := by
                intro i hi
                obtain ⟨hi1,hi2⟩ := hD hi
                rcases hfar i hi1 with ⟨-,g2,g3⟩ | ⟨g1,-⟩
                · change u i < _ at g2
                  rw [hi2, hTl] at g2
                  exact ⟨g2,g3 _ (by change _ ≤ u i; rw [hi2]; exact hlt.le)⟩
                · rw [hf] at g1; exact absurd g1 (by decide)
              obtain ⟨i,hi,hiv⟩ := Finset.mem_image.1 (hU' hv)
              exact hstep _ (U'.min'_mem hne) v hv hvv
                (hall i (Finset.mem_filter.2 ⟨hi,hiv⟩)).1 fun i hi => (hall i hi).2
            · refine ⟨U'.max' hne, U'.max'_mem hne, fun v hv hvv => ?_⟩
              have hlt : v < U'.max' hne := lt_of_le_of_ne (U'.le_max' v hv) hvv
              refine hstep _ (U'.max'_mem hne) v hv hvv
                (hlt.trans_le (hUw _ (hU' (U'.max'_mem hne)))) fun i hi => ?_
              obtain ⟨hi1,hi2⟩ := hD hi
              rcases hfar i hi1 with ⟨g1,-,-⟩ | ⟨-,g3⟩
              · exact absurd g1 hf
              · exact g3 _ (by change _ ≥ u i; rw [hi2]; exact hlt.le)
          · -- one disk
            intro v hv o ho
            obtain ⟨i₀,hi₀,hiv⟩ := Finset.mem_image.1 hv
            refine child_moment hF hp hh hk (H.mono ((Finset.filter_subset _ _).trans hSgS))
              ⟨i₀,Finset.mem_filter.2 ⟨hi₀,hiv⟩⟩ w v (fun i hi => ?_) o ho
            obtain ⟨hi1,hi2⟩ := hD hi
            refine ⟨?_,fun x h1 h2 => by rw [hap x h1 h2 i]; exact hi2⟩
            rcases hfar i hi1 with ⟨-,-,g3⟩ | ⟨-,g3⟩
            · exact g3 v hi2.ge
            · exact g3 v hi2.le
      _ ≤ A^S.card * helperLaw d p (W w) := by
          gcongr
          rw [Finset.prod_pow_eq_pow_sum,
            ← Finset.card_eq_sum_card_fiberwise fun i hi => Finset.mem_image_of_mem u hi]
          exact pow_le_pow_right₀ hA1 (Finset.card_le_card hSgS)
  rw [← setLIntegral_univ, hW, lintegral_iUnion hWm hWd]
  refine (ENNReal.tsum_le_tsum hone).trans ?_
  rw [ENNReal.tsum_mul_left, ← measure_iUnion hWd hWm, ← hW, measure_univ, mul_one]

end CriticalFK.P1400
