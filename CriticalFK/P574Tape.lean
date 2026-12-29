import CriticalFK.P574Blocks
import CriticalFK.P574Locality
import CriticalFK.P161PeelLaw
import CriticalFK.P73Proofs

/-! The tapes of the helpers as finite parts of one iid array, and the independence of
the tail of a tape from all coins. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P574
open I01 S08

abbrev rho : Measure RawMove := rawMoveLaw S03.cStar S03.f S03.gTilde
instance rho_probability : IsProbabilityMeasure rho := P161.rawMove_probability P73.E3_3_of
instance coin_prob : IsProbabilityMeasure I01.coinLaw := by
  constructor
  simpa only [I01.coinLaw, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one] using ENNReal.add_halves (1 : ℝ≥0∞)

/-- The iid raw sequence. -/
abbrev raw : Measure (ℕ → RawMove) := iid rho ℕ

abbrev Site := ℕ × Bool × ℕ
abbrev Tapes := Site → Bool × RawMove
abbrev tapeLaw : Measure Tapes := iid (I01.coinLaw.prod rho) Site

def coinsAt (ω : Tapes) (j n : ℕ) : List Bool := List.ofFn fun c : Fin n => (ω (j,false,c)).1
def tailAt (ω : Tapes) (j : ℕ) : ℕ → RawMove := fun l => (ω (j,true,l)).2

lemma coinsAt_get (ω : Tapes) (j : ℕ) {n i : ℕ} (h : i < n) :
    (coinsAt ω j n)[i]?.getD false = (ω (j,false,i)).1 := by
  simp [coinsAt, h]

/-! ### The tail is an iid raw sequence -/

lemma tail_law (j s : ℕ) : tapeLaw.map (fun ω l => tailAt ω j (s+l)) = raw := by
  have hf : Function.Injective fun l : ℕ => ((j,true,s+l) : Site) := fun a b h => by
    simpa using h
  have h1 := iid_comp (I01.coinLaw.prod rho) hf
  have h2 : (iid (I01.coinLaw.prod rho) ℕ).map (fun x l => (x l).2) = raw := by
    have := Measure.infinitePi_map_pi (fun _ : ℕ => I01.coinLaw.prod rho)
      (f := fun _ x => x.2) (fun _ => measurable_snd)
    refine this.trans ?_
    simp only [Measure.map_snd_prod, measure_univ, one_smul]
    rfl
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma measurable_tail (j s : ℕ) : Measurable (fun (ω : Tapes) l => tailAt ω j (s+l)) := by
  unfold tailAt; fun_prop

/-! ### Splicing a finite word and a sequence -/

def splice (v : List RawMove) (y : ℕ → RawMove) (i : ℕ) : RawMove :=
  if h : i < v.length then v[i] else y (i - v.length)

lemma measurable_splice (v : List RawMove) : Measurable (splice v) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold splice
  split_ifs with h
  · exact measurable_const
  · exact measurable_pi_apply _

/-- The first `b.length` letters are `b`. -/
def Starts (b : List RawMove) (x : ℕ → RawMove) : Prop := ∀ i (h : i < b.length), x i = b[i]

lemma splice_splice {v b : List RawMove} (hvb : v.length ≤ b.length) {y : ℕ → RawMove}
    (h : Starts b (splice v y)) :
    splice v y = splice b (fun l => y (b.length - v.length + l)) := by
  funext i
  by_cases hi : i < b.length
  · rw [h i hi]; simp [splice, hi]
  · have h1 : ¬ i < v.length := by omega
    simp only [splice, hi, h1, dite_false]
    congr 1; omega

lemma splice_dep (b : List RawMove) {V : Set (ℕ → RawMove)} {T : ℕ} (hV : Dep (Iio T) V) :
    Dep (Iio T) (splice b ⁻¹' V) := by
  intro x y hxy
  refine hV _ _ fun i hi => ?_
  unfold splice
  split_ifs with h
  · rfl
  · exact hxy _ (lt_of_le_of_lt (Nat.sub_le _ _) hi)

/-- The sites of the coins of the tapes in a finite set. -/
def coinSites (J : Finset ℕ) (n : ℕ) : Finset Site :=
  J ×ˢ ({false} ×ˢ Finset.range n)
def tailSites (j a T : ℕ) : Finset Site := {j} ×ˢ ({true} ×ˢ Finset.Ico a T)

lemma sites_disjoint (J : Finset ℕ) (n j a T : ℕ) :
    Disjoint (coinSites J n) (tailSites j a T) := by
  rw [Finset.disjoint_left]
  rintro ⟨i,b,l⟩ h1 h2
  simp only [coinSites, tailSites, Finset.mem_product, Finset.mem_singleton] at h1 h2
  rw [h1.2.1] at h2
  exact absurd h2.2.1 (by decide)

/-- Freshness: after the first `b.length` letters the run goes on with an independent iid
raw sequence. -/
theorem fresh {J : Finset ℕ} {n j T : ℕ} {A : Set Tapes} (hA : MeasurableSet A)
    (hAd : Dep (coinSites J n : Set Site) A) {v b : List RawMove} (hvb : v.length ≤ b.length)
    {V : Set (ℕ → RawMove)} (hV : MeasurableSet V) (hVd : Dep (Iio T) V) :
    tapeLaw (A ∩ {ω | Starts b (splice v (tailAt ω j)) ∧ splice v (tailAt ω j) ∈ V}) =
      tapeLaw (A ∩ {ω | Starts b (splice v (tailAt ω j))}) * raw (splice b ⁻¹' V) := by
  set m := b.length - v.length with hm
  have he : A ∩ {ω | Starts b (splice v (tailAt ω j)) ∧ splice v (tailAt ω j) ∈ V} =
      (A ∩ {ω | Starts b (splice v (tailAt ω j))}) ∩
        ((fun ω l => tailAt ω j (m+l)) ⁻¹' (splice b ⁻¹' V)) := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    rw [splice_splice hvb h]
  have hmV := measurable_splice b hV
  have hSt : MeasurableSet {ω : Tapes | Starts b (splice v (tailAt ω j))} := by
    have : {ω : Tapes | Starts b (splice v (tailAt ω j))} =
        ⋂ i : Fin b.length, {ω | splice v (tailAt ω j) i = b[i]} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i,hi⟩⟩
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have h0 : Measurable (fun ω : Tapes => tailAt ω j) := by
      simpa using measurable_tail j 0
    exact ((measurable_pi_apply _).comp ((measurable_splice v).comp h0)) (measurableSet_singleton _)
  rw [he, block_mul _ (I := coinSites J n ∪ tailSites j 0 m) (J := tailSites j m (m+T)) ?_
    (hA.inter hSt) (measurable_tail j m hmV) ?_ ?_,
    ← Measure.map_apply (measurable_tail j m) hmV, tail_law]
  · rw [Finset.disjoint_union_left]
    refine ⟨sites_disjoint _ _ _ _ _, ?_⟩
    rw [Finset.disjoint_left]
    rintro ⟨i,c,l⟩ h1 h2
    simp only [tailSites, Finset.mem_product, Finset.mem_Ico] at h1 h2
    omega
  · refine (hAd.mono (Finset.coe_subset.mpr Finset.subset_union_left)).inter fun x y hxy => ?_
    refine forall₂_congr fun i hi => ?_
    have : splice v (tailAt x j) i = splice v (tailAt y j) i := by
      unfold splice
      split_ifs with h
      · rfl
      · simp only [tailAt]
        rw [hxy (j,true,i-v.length) (Finset.mem_coe.mpr (Finset.mem_union_right _ (by
          simp only [tailSites, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico,
            true_and]
          omega)))]
    rw [this]
  · intro x y hxy
    refine splice_dep b hVd _ _ fun l hl => ?_
    simp only [tailAt]
    rw [hxy (j,true,m+l) (Finset.mem_coe.mpr (by
      have : l < T := hl
      simp only [tailSites, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico, true_and]
      omega))]

/-! ### The law of the actual tapes -/

/-- The sample with the finite parts of the array as tapes. -/
def withTapes (d : ℕ) (z : FiniteBalancedSample) (ω : Tapes) : HelperSample :=
  ⟨z, List.ofFn fun i : Fin ((z.word.length+1)*(2*d)) =>
    ⟨coinsAt ω i (S03.diskLoops z.disk.1), List.ofFn fun l : Fin (tapeLength z) => tailAt ω i l⟩⟩

lemma cut_law (N n L : ℕ) :
    tapeLaw.map (fun ω (i : Fin N) => ((fun c : Fin n => (ω (i,false,c)).1),
      (fun l : Fin L => (ω (i,true,l)).2))) =
    Measure.pi fun _ : Fin N => (Measure.pi fun _ : Fin n => I01.coinLaw).prod
      (rawWordLaw S03.cStar S03.f S03.gTilde L) := by
  have hm : Measurable (fun (ω : Tapes) (i : Fin N) => ((fun c : Fin n => (ω (i,false,c)).1),
      (fun l : Fin L => (ω (i,true,l)).2))) := by fun_prop
  have hr : IsProbabilityMeasure (rawWordLaw S03.cStar S03.f S03.gTilde L) := by
    unfold rawWordLaw; infer_instance
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x), Measure.pi_singleton]
  let B : Fin N → Set Tapes := fun i => (⋂ c ∈ (Finset.univ : Finset (Fin n)),
      {ω | (ω (i,false,c)).1 = (x i).1 c}) ∩ ⋂ l ∈ (Finset.univ : Finset (Fin L)),
      {ω | (ω (i,true,l)).2 = (x i).2 l}
  have hset : (fun (ω : Tapes) (i : Fin N) => ((fun c : Fin n => (ω (i,false,c)).1),
      (fun l : Fin L => (ω (i,true,l)).2))) ⁻¹' {x} = ⋂ i ∈ (Finset.univ : Finset (Fin N)), B i := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, funext_iff, Prod.ext_iff, B, Finset.mem_univ,
      iInter_true, mem_iInter, mem_inter_iff, mem_ofPred_eq]
  have hc : ∀ (s : Site) (b : Bool), MeasurableSet {ω : Tapes | (ω s).1 = b} := fun s b =>
    ((measurable_pi_apply s).fst) (measurableSet_singleton b)
  have ht : ∀ (s : Site) (b : RawMove), MeasurableSet {ω : Tapes | (ω s).2 = b} := fun s b =>
    ((measurable_pi_apply s).snd) (measurableSet_singleton b)
  have hcd : ∀ (s : Site) (b : Bool), Dep (({s} : Finset Site) : Set Site)
      {ω : Tapes | (ω s).1 = b} := fun s b x y h => by
    simp only [mem_ofPred_eq, h s (by simp)]
  have htd : ∀ (s : Site) (b : RawMove), Dep (({s} : Finset Site) : Set Site)
      {ω : Tapes | (ω s).2 = b} := fun s b x y h => by
    simp only [mem_ofPred_eq, h s (by simp)]
  have hev : ∀ s : Site, tapeLaw.map (fun ω => ω s) = I01.coinLaw.prod rho := fun s =>
    Measure.infinitePi_map_eval _ s
  have hcm : ∀ (s : Site) (b : Bool), tapeLaw {ω : Tapes | (ω s).1 = b} = I01.coinLaw {b} := by
    intro s b
    have : {ω : Tapes | (ω s).1 = b} = (fun ω => ω s) ⁻¹' (({b} : Set Bool) ×ˢ univ) := by
      ext ω; simp
    rw [this, ← Measure.map_apply (measurable_pi_apply s) (.of_discrete), hev, Measure.prod_prod,
      measure_univ, mul_one]
  have htm : ∀ (s : Site) (b : RawMove), tapeLaw {ω : Tapes | (ω s).2 = b} = rho {b} := by
    intro s b
    have : {ω : Tapes | (ω s).2 = b} = (fun ω => ω s) ⁻¹' (univ ×ˢ ({b} : Set RawMove)) := by
      ext ω; simp
    rw [this, ← Measure.map_apply (measurable_pi_apply s) (.of_discrete), hev, Measure.prod_prod,
      measure_univ, one_mul]
  have hBc : ∀ i : Fin N, Dep (coinSites {i.val} n : Set Site)
      (⋂ c ∈ (Finset.univ : Finset (Fin n)), {ω : Tapes | (ω (i,false,c)).1 = (x i).1 c}) :=
    fun i => Dep.biInter fun c _ => (hcd _ _).mono (by
      intro s hs
      obtain rfl : s = _ := by simpa using hs
      simp [coinSites])
  have hBt : ∀ i : Fin N, Dep (tailSites i.val 0 L : Set Site)
      (⋂ l ∈ (Finset.univ : Finset (Fin L)), {ω : Tapes | (ω (i,true,l)).2 = (x i).2 l}) :=
    fun i => Dep.biInter fun c _ => (htd _ _).mono (by
      intro s hs
      obtain rfl : s = _ := by simpa using hs
      simp [tailSites])
  rw [hset, block_prod _ _ (fun i : Fin N => coinSites {i.val} n ∪ tailSites i.val 0 L) B ?_ ?_ ?_]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Prod.mk.eta (p := x i), ← singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton]
    unfold rawWordLaw
    rw [Measure.pi_singleton]
    simp only [B]
    rw [block_mul _ (sites_disjoint {i.val} n i.val 0 L)
      (Finset.measurableSet_biInter _ fun c _ => hc _ _)
      (Finset.measurableSet_biInter _ fun c _ => ht _ _) (hBc i) (hBt i)]
    congr 1
    · rw [block_prod _ _ (fun c : Fin n => {((i.val,false,c.val) : Site)}) _ ?_
        (fun c _ => hc _ _) (fun c _ => hcd _ _)]
      · exact Finset.prod_congr rfl fun c _ => hcm _ _
      · intro a _ b _ hab
        simpa [Fin.ext_iff] using hab
    · rw [block_prod _ _ (fun c : Fin L => {((i.val,true,c.val) : Site)}) _ ?_
        (fun c _ => ht _ _) (fun c _ => htd _ _)]
      · exact Finset.prod_congr rfl fun c _ => htm _ _
      · intro a _ b _ hab
        simpa [Fin.ext_iff] using hab
  · intro a _ b _ hab
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rw [Finset.disjoint_left]
    rintro ⟨i,c,l⟩ h1 h2
    simp only [coinSites, tailSites, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
      at h1 h2
    omega
  · exact fun i _ => (Finset.measurableSet_biInter _ fun c _ => hc _ _).inter
      (Finset.measurableSet_biInter _ fun c _ => ht _ _)
  · intro i _
    exact ((hBc i).mono (Finset.coe_subset.mpr Finset.subset_union_left)).inter
      ((hBt i).mono (Finset.coe_subset.mpr Finset.subset_union_right))

theorem helperTapes_eq (d : ℕ) (z : FiniteBalancedSample) :
    helperTapes d z = tapeLaw.map (withTapes d z) := by
  unfold helperTapes
  have h := cut_law ((z.word.length+1)*(2*d)) (S03.diskLoops z.disk.1) (tapeLength z)
  rw [← h, Measure.map_map (measurable_of_countable _) (by fun_prop)]
  rfl

lemma measurable_withTapes (d : ℕ) (z : FiniteBalancedSample) : Measurable (withTapes d z) := by
  have h : withTapes d z = (fun w : Fin ((z.word.length+1)*(2*d)) →
      (Fin (S03.diskLoops z.disk.1) → Bool) × (Fin (tapeLength z) → RawMove) =>
        (⟨z, List.ofFn fun i => ⟨List.ofFn (w i).1, List.ofFn (w i).2⟩⟩ : HelperSample)) ∘
      (fun ω i => ((fun c => (ω (i.val,false,c.val)).1), (fun l => (ω (i.val,true,l.val)).2))) := rfl
  rw [h]
  exact (measurable_of_countable _).comp (by fun_prop)

theorem helperLaw_apply (d p : ℕ) (A : Set HelperSample) :
    helperLaw d p A = ∫⁻ z, tapeLaw (withTapes d z ⁻¹' A) ∂finiteBalancedLaw p := by
  unfold helperLaw
  rw [Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [helperTapes_eq, Measure.map_apply (measurable_withTapes d z) .of_discrete]

end CriticalFK.P574
