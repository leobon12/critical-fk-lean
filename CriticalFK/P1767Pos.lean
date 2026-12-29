import CriticalFK.P1767Exchange

/-! P1767: over a good cast a disk is a side of a loop (`places_ae`), both directions of a given side have positive chance (`both_ways`), and so the
turned content over one cast dominates that over another one which agrees with it in U (`dominate`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 K13 P1832 S10 P1855 P1586

variable {T : Kernel (Cast × Coins) Base} [IsMarkovKernel T] {N : Base → ℕ} (hN : Measurable N) {g : Sphered × Data → Input} {S : Set Tour}

/-- What holds for all good explorations over X holds for almost every input over X. -/
theorem inputK_ae (hg : Measurable g) {X : Cast} (hX : GoodCast T (N := N) g S X) {B : Set Input} (hB : MeasurableSet B)
    (h : ∀ e d s, Dict X e d → tourAt g (X.1,d) s ∈ S → (tourAt g (X.1,d) s).1.2.1 = X.1 → (tourAt g (X.1,d) s).1 ∈ B) : ∀ᵐ v ∂inputK T hN g X, v ∈ B := by
  refine ae_iff.2 ?_
  change inputK T hN g X Bᶜ = 0
  rw [inputK_apply T hN hg X hB.compl]
  refine (lintegral_congr_ae (hX.mono fun e he => ?_)).trans lintegral_zero
  refine (lintegral_congr_ae (he.mono fun d ⟨hd,hf,hn⟩ => ?_)).trans lintegral_zero
  change freshAt (d,N d) _ = 0
  rw [hn, ← fresh_eq]
  exact measure_eq_zero_iff_ae_notMem.2 (hf.mono fun s ⟨hs,hu⟩ h1 => h1 (h e d s hd hs hu))

/-- The converse for null sets. -/
theorem inputK_null (hg : Measurable g) {X : Cast} {B : Set Input} (hB : MeasurableSet B) (h : inputK T hN g X B = 0) :
    ∀ᵐ e ∂P1759.coins, ∀ᵐ d ∂T (X,e), freshK hN d {s | (tourAt g (X.1,d) s).1 ∈ B} = 0 := by
  have hr : Measurable fun q : Base × Fresh => (tourAt g (X.1,q.1) q.2).1 :=
    hg.comp (measurable_const.prodMk ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
  have hF : Measurable fun d : Base => freshK hN d {s | (tourAt g (X.1,d) s).1 ∈ B} := Kernel.measurable_kernel_prodMk_left (κ := freshK hN) (hr hB)
  have hF' : Measurable fun e : Coins => ∫⁻ d, freshK hN d {s | (tourAt g (X.1,d) s).1 ∈ B} ∂T (X,e) :=
    (hF.lintegral_kernel (κ := T)).comp measurable_prodMk_left
  rw [inputK_apply T hN hg X hB] at h
  exact ((lintegral_eq_zero_iff hF').1 h).mono fun e he => (lintegral_eq_zero_iff hF).1 he

/-- Codes of the sides which can be disks in U. -/
def codes (X : Cast) (U : Window) : Set P1761.Code :=
  {c | ∃ Q m t, Side0 X Q m t ∧ closure Q ⊆ onSphere U ∧ ¬rootSide X.1 true ⊆ Q ∧ c = P1761.codeOf (closure Q)}

theorem codes_countable (X : Cast) (U : Window) : (codes X U).Countable := by
  let Cs : Set P1761.Code := ⋃ (m : ℕ) (t : Side), {c | ∃ Q, Side0 X Q m t ∧ P1761.codeOf (closure Q) = c}
  have hCs : Cs.Countable := by
    refine countable_iUnion fun m => ?_
    refine countable_iUnion fun t => Subsingleton.countable ?_
    rintro _ ⟨Q,⟨W,a1,a2,-⟩,rfl⟩ _ ⟨Q',⟨V,b1,b2,-⟩,rfl⟩
    obtain rfl : W = V := Option.some.inj (a1.symm.trans b1)
    rw [← a2, ← b2]
  exact hCs.mono fun c ⟨Q,m,t,h1,_,_,h4⟩ => mem_iUnion.2 ⟨m,mem_iUnion.2 ⟨t,(⟨Q,h1,h4.symm⟩ : ∃ Q, Side0 X Q m t ∧ P1761.codeOf (closure Q) = c)⟩⟩

/-- **A disk over a good cast is a side of a loop of the cast.** -/
theorem places_ae (hg : Measurable g) (hS : GoodSet S) {X : Cast} (hX : GoodCast T (N := N) g S X) {K : Set ℂ} (hK : IsCompact K) (U : Window) :
    ∀ᵐ v ∂inputK T hN g X, ∀ a, P1432.DiskAround K U v a → coreCode v a ∈ codes X U := by
  refine ae_all_iff.2 fun a => ?_
  have hB : MeasurableSet {v : Input | P1432.DiskAround K U v a → coreCode v a ∈ codes X U} := by
    have e : {v : Input | P1432.DiskAround K U v a → coreCode v a ∈ codes X U} = {v | P1432.DiskAround K U v a}ᶜ ∪ {v | coreCode v a ∈ codes X U} := by
      ext v; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (disk_measurable hK U a).compl.union ((code_measurable a) (codes_countable X U).measurableSet)
  refine inputK_ae hN hg hX hB fun e d s hd hs hu h1 => ?_
  obtain ⟨V,hV,nV,tV⟩ := told (hS.typical _ hs)
  obtain ⟨k0,k1,k2,k3,-⟩ := (diskK_iff (hS.typical _ hs) (tV a) K U).1 h1
  obtain ⟨-,-,-,l1,l2,l3⟩ := positive_fresh hV k0 k1 k2
  have hreg : ∀ k, region (tourAt g (X.1,d) s) k = region (bare (X.1,d)) k := fun k => rfl
  obtain ⟨n,t,hQ⟩ := (hd.sides _).1 ⟨(V a).caller,l1.1.1,l2,rfl⟩
  refine ⟨_,n,t,hQ,?_,?_,?_⟩
  · rw [← hreg, ← l3]; exact k3
  · rw [← (hd.root true).2.2, ← hreg, ← hreg, ← l3]
    have := region_off hV nV k0 k1 (b := []) fun h => k0 (List.prefix_nil.1 h)
    rwa [hV.blue.caller] at this
  · rw [← hreg, ← l3]
    funext i
    change decide (K13.core _ a ∩ _).Nonempty = _
    rw [(tV a).2.1]; rfl

/-- The direction of a positive disk is the bit of its caller. -/
theorem up_bit {r : Tour} {V : S12.Address → Visit} (hV : IsTour r.2 V) {a : S12.Address} (h0 : a ≠ []) (h1 : a ≠ [0]) (hp : (V a).positive = true) :
    (V a).up = (caller r.2.1 (V a).caller).interiorSide := by
  obtain ⟨b,i,rfl⟩ : ∃ b i, a = kid b i := by
    induction a using List.reverseRecOn with
    | nil => exact absurd rfl h0
    | append_singleton b i _ =>
      by_cases hb : b = []
      · subst hb
        cases i with
        | zero => exact absurd rfl h1
        | succ i => exact ⟨[],i,rfl⟩
      · exact ⟨b,i,(kid_of hb i).symm⟩
  obtain ⟨j,-,c,-,hW⟩ := hV.children b i
  dsimp only at hW
  split_ifs at hW with h2 h3
  · obtain ⟨n,-,hx⟩ := hW
    rw [hx.up, hx.caller]
  · rw [hW] at hp; cases hp
  · obtain ⟨n,-,hx⟩ := hW
    rw [hx.positive] at hp; cases hp

/-- **Both directions have positive chance**, if the side is a disk almost surely. -/
theorem both_ways (hg : Measurable g) (hS : GoodSet S) {X : Cast} (hX : GoodCast T (N := N) g S X) {K : Set ℂ} (hK : IsCompact K) {U : Window}
    {Q : Set Sph} {m : ℕ} {t : Side} (hQ : Side0 X Q m t)
    (hE : ∀ᵐ v ∂inputK T hN g X, ∃ a, P1432.DiskAround K U v a ∧ coreCode v a = P1761.codeOf (closure Q)) (b : Bool) :
    ∃ a, inputK T hN g X (BitT K U Q a b univ) ≠ 0 := by
  by_contra hc
  push Not at hc
  have hm : ∀ b', MeasurableSet {v : Input | ∃ a, v ∈ BitT K U Q a b' univ} := fun b' => by
    simp only [ofPred_exists]; exact .iUnion fun a => bitT_measurable hK U Q a b' .univ
  have h1 : ∀ᵐ v ∂inputK T hN g X, ∃ a, v ∈ BitT K U Q a (!b) univ := by
    filter_upwards [hE, ae_all_iff.2 fun a => measure_eq_zero_iff_ae_notMem.1 (hc a)] with v ⟨a,h2,h3⟩ h4
    refine ⟨a,⟨h2,h3,?_⟩,mem_univ _⟩
    have h5 : upAt a v ≠ b := fun h => h4 a ⟨⟨h2,h3,h⟩,mem_univ _⟩
    revert h5; cases upAt a v <;> cases b <;> simp
  have h2 : inputK T hN g X {v | ∃ a, v ∈ BitT K U Q a (!b) univ}ᶜ = 0 := ae_iff.1 h1
  have h2' := inputK_null hN hg (hm (!b)).compl h2
  have key : ∀ᵐ e ∂P1759.coins, (decide (t = .left) == e m) = !b := by
    filter_upwards [h2', hX] with e h3' h4
    obtain ⟨d,⟨hd,hf,hn⟩,h5⟩ := (h4.and h3').exists
    have h6 : freshLaw d {s | (tourAt g (X.1,d) s).1 ∈ {v | ∃ a, v ∈ BitT K U Q a (!b) univ}ᶜ} = 0 := by
      have : freshAt (d,N d) {s | (tourAt g (X.1,d) s).1 ∈ {v | ∃ a, v ∈ BitT K U Q a (!b) univ}ᶜ} = 0 := h5
      rwa [hn, ← fresh_eq] at this
    have : IsProbabilityMeasure (freshLaw d) := by rw [fresh_eq]; exact freshAt_prob _
    obtain ⟨s,⟨hs,hu⟩,h7⟩ := (hf.and (measure_eq_zero_iff_ae_notMem.1 h6)).exists
    obtain ⟨a,⟨h8,h9,h10⟩,-⟩ := not_not.1 h7
    obtain ⟨V,hV,nV,tV⟩ := told (hS.typical _ hs)
    obtain ⟨k0,k1,k2,-⟩ := (diskK_iff (hS.typical _ hs) (tV a) K U).1 h8
    obtain ⟨-,-,-,l1,l2,l3⟩ := positive_fresh hV k0 k1 k2
    have hc' := cell_of_code hS hs hV tV (hQ.regular hd.rooted) k0 k1 k2 h9
    have e1 : region (bare (X.1,d)) (V a).caller = Q := l3.symm.trans hc'
    have e2 := hd.bit (V a).caller m t l1.1.1 l2 (by rw [e1]; exact hQ)
    rw [← h10, up_told (tV a), up_bit hV k0 k1 k2]
    exact e2.symm
  let β : Bool := decide (t = .left) == b
  have h3 : ∀ᵐ e ∂P1759.coins, e m ≠ β := key.mono fun e he h => by
    rw [h] at he; revert he; simp only [β]; cases decide (t = Side.left) <;> cases b <;> simp
  let μ2 : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
  have h4 : P1759.coins.map (fun e => e m) = μ2 := Measure.infinitePi_map_eval (fun _ => μ2) m
  have h5 : μ2 {β} = 0 := by
    rw [← h4, Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton _)]
    exact measure_eq_zero_iff_ae_notMem.2 h3
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h5
  simp at h5

/-- **Domination.** What the turned contents over X never show, those over X1 do not show at the same place. -/
theorem dominate (hg : Measurable g) (hS : GoodSet S) {X X1 : Cast} {U : Window} (hX : GoodCast T (N := N) g S X) (hX1 : GoodCast T (N := N) g S X1)
    (hNr : NearSame U X X1) {Q : Set Sph} {m m1 : ℕ} {t t1 : Side} (hQ : Side0 X Q m t) (hQ1 : Side0 X1 Q m1 t1) (hU : closure Q ⊆ onSphere U)
    (hb : ¬rootSide X.1 true ⊆ Q) (hb1 : ¬rootSide X1.1 true ⊆ Q) {K : Set ℂ} (hK : IsCompact K)
    (hE : ∀ b, ∃ a, inputK T hN g X (BitT K U Q a b univ) ≠ 0) {C : Set Content} (hC : MeasurableSet C)
    (h0 : ∀ a, inputK T hN g X {v | P1432.DiskAround K U v a ∧ turned (content v a) ∈ C} = 0) (a' : S12.Address) :
    inputK T hN g X1 {v | P1432.DiskAround K U v a' ∧ coreCode v a' = P1761.codeOf (closure Q) ∧ turned (content v a') ∈ C} = 0 := by
  have key : ∀ b, inputK T hN g X1 (BitT K U Q a' b (setUp b ⁻¹' C)) = 0 := fun b => by
    obtain ⟨a,ha⟩ := hE b
    have h := exchangeT hN hg hS hX hX1 hNr hQ hQ1 hU hb hb1 hK a a' b b (setUp_measurable b hC)
    dsimp only at h
    have h1 : inputK T hN g X (BitT K U Q a b (setUp b ⁻¹' C)) = 0 := measure_mono_null (t := {v | P1432.DiskAround K U v a ∧ turned (content v a) ∈ C}) (fun v hv => ⟨hv.1.1,by
      rw [← setUp_coreT hv.1.1.1, hv.1.2.2]; exact hv.2⟩) (h0 a)
    rw [h1, zero_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left ha
  refine measure_mono_null (fun v hv => ?_) (measure_union_null (key true) (key false))
  have h2 : v ∈ BitT K U Q a' (upAt a' v) (setUp (upAt a' v) ⁻¹' C) := ⟨⟨hv.1,hv.2.1,rfl⟩,by
    change setUp _ (coreT a' v) ∈ C; rw [setUp_coreT hv.1.1]; exact hv.2.2⟩
  cases h3 : upAt a' v <;> rw [h3] at h2
  · exact .inr h2
  · exact .inl h2

end CriticalFK.P1767
#print axioms CriticalFK.P1767.dominate
