import CriticalFK.P908Read

/-! P908: two fans of the same tree have the same law of (finitely many nodes, all numbers) on the event that at these nodes the
two start windows ask for the same disk and the same target. Induction on the depth through the law clause of `IsFan`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P908
open S48 S07 P660

variable {Ω Z Z' : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Z'] {T : TreeSpace Ω}

/-- The set of addresses is closed under prefixes. -/
def Closed (A : Finset (List ℕ)) : Prop := ∀ a ∈ A, ∀ c, c <+: a → c ∈ A

/-- The nodes of `A` at the depths `< d`, the root disk, all numbers. -/
def readout (Φ : FanSpace T Z) (ω0 : Ω) (A : Finset (List ℕ)) (d : ℕ) (z : Z) : Data Ω :=
  (fun a => if a ∈ A ∧ a.length < d then Φ.node z a else ω0, T.disk (Φ.node z []), Φ.marks z)

theorem measurable_readout {Φ : FanSpace T Z} (h : IsFan Φ) (ω0 : Ω) (A : Finset (List ℕ)) (d : ℕ) : Measurable (readout Φ ω0 A d) := by
  refine (Measurable.of_eval fun a => ?_).prodMk ((h.1.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1)
  by_cases ha : a ∈ A ∧ a.length < d
  · simp only [ha, and_self, ite_true]; exact h.2.2.2.2.1 a
  · simp only [ha, ite_false]; exact measurable_const

/-- The two start rims ask the same at all addresses of `A` of length `< d`. -/
def Agree (T : TreeSpace Ω) (c0 c1 : Coord) (A : Finset (List ℕ)) (d : ℕ) : Set (Data Ω) :=
  {x | ∀ a ∈ A, a.length < d → askAt T c0 a x = askAt T c1 a x}

theorem measurableSet_agree (hT : IsDiskTree T) (c0 c1 : Coord) (A : Finset (List ℕ)) (d : ℕ) : MeasurableSet (Agree T c0 c1 A d) := by
  have := standard_loopDisk
  let := upgradeStandardBorel LoopDisk
  have : Agree T c0 c1 A d = ⋂ a ∈ A, ⋂ _ : a.length < d, {x | askAt T c0 a x = askAt T c1 a x} := by ext x; simp [Agree]
  rw [this]
  exact Finset.measurableSet_biInter A fun a _ => .iInter fun _ => measurableSet_eq_fun (measurable_askAt hT c0 a) (measurable_askAt hT c1 a)

theorem readout_ask {Φ : FanSpace T Z} {ω0 : Ω} {A : Finset (List ℕ)} (hA : Closed A) {z : Z} (hp : ∀ a, Plain (Φ.path z a))
    (ha : Aims Φ z) (hg : Gives Φ z) {a : List ℕ} (h : a ∈ A) {d : ℕ} (hd : a.length ≤ d) :
    askAt T (toCoord (startRim Φ.start)) a (readout Φ ω0 A d z) = ask T (Φ.node z a) := by
  refine askAt_fan hp ha hg (fun c hc hc' => ?_) rfl
  have hl : c.length < a.length := hc.length_le.lt_of_ne fun h => hc' (hc.eq_of_length h)
  simp [readout, hA a h c hc, hl.trans_le hd]

theorem redraw_unique [StandardBorelSpace Ω] (hT : IsDiskTree T) {κ κ' : Kernel (LoopDisk × ℝ) Ω} (h : IsRedraw T κ) (h' : IsRedraw T κ') :
    ∀ᵐ q ∂T.law.map (ask T), κ q = κ' q := by
  have := hT.1
  have : IsProbabilityMeasure (T.law.map (ask T)) := (Measure.isProbabilityMeasure_map_iff (measurable_ask hT).aemeasurable).2 hT.1
  have := h.1
  have := h'.1
  exact Kernel.ae_eq_of_compProd_eq (h.2.symm.trans h'.2)

/-- Two finite measures which agree on products of a set and a box. -/
theorem ext_box {D ι : Type} [MeasurableSpace D] [Fintype ι] {μ ν : Measure (D × (ι → Ω))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (X : Set D) (B : ι → Set Ω), MeasurableSet X → (∀ i, MeasurableSet (B i)) → μ (X ×ˢ univ.pi B) = ν (X ×ˢ univ.pi B)) : μ = ν := by
  refine Measure.ext_prod fun {X Y} hX hY => ?_
  have h1 : ∀ (ρ : Measure (D × (ι → Ω))) (Y : Set (ι → Ω)), MeasurableSet Y → (ρ.restrict (Prod.fst ⁻¹' X)).map Prod.snd Y = ρ (X ×ˢ Y) := by
    intro ρ Y hY
    rw [Measure.map_apply measurable_snd hY, Measure.restrict_apply (measurable_snd hY)]
    congr 1; ext q; simp [and_comm]
  rw [← h1 μ Y hY, ← h1 ν Y hY]
  congr 1
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩
    have hB' : ∀ i, MeasurableSet (B i) := fun i => hB i (mem_univ i)
    rw [h1 μ _ (.univ_pi hB'), h1 ν _ (.univ_pi hB')]
    exact h X B hX hB'
  · rw [h1 μ _ .univ, h1 ν _ .univ, ← Set.pi_univ (univ : Set ι)]
    exact h X (fun _ => univ) hX fun _ => .univ

/-- The addresses of `A` at depth `d`. -/
abbrev layer (A : Finset (List ℕ)) (d : ℕ) : Finset (List ℕ) := A.filter fun a => a.length = d

/-- The law of one more layer, as an integral over the readout. -/
theorem layer_law {Φ : FanSpace T Z} (h : IsFan Φ) (hz : ∀ᵐ z ∂Φ.law, (∀ a, Plain (Φ.path z a)) ∧ Aims Φ z ∧ Gives Φ z) (ω0 : Ω)
    {A : Finset (List ℕ)} (hA : Closed A) {κ : Kernel (LoopDisk × ℝ) Ω}
    (hκ : ∀ (d : ℕ) (S : Finset (List ℕ))
      (A : Set (({a : List ℕ // a.length < d} → Ω) × LoopDisk × (List ℕ → ℕ → ℝ))) (B : List ℕ → Set Ω),
      (∀ a ∈ S, a.length = d) → MeasurableSet A → (∀ a, MeasurableSet (B a)) →
      let past := fun z => ((fun a => Φ.node z a.1 : {a : List ℕ // a.length < d} → Ω), T.disk (Φ.node z []), Φ.marks z)
      Φ.law (past ⁻¹' A ∩ {z | ∀ a ∈ S, Φ.node z a ∈ B a}) =
        ∫⁻ z in past ⁻¹' A, ∏ a ∈ S, κ (ask T (Φ.node z a)) (B a) ∂Φ.law)
    (d : ℕ) {X : Set (Data Ω)} (hX : MeasurableSet X) {B : ↥(layer A d) → Set Ω} (hB : ∀ a, MeasurableSet (B a)) :
    Φ.law.map (fun z => (readout Φ ω0 A d z, fun a : ↥(layer A d) => Φ.node z a)) (X ×ˢ univ.pi B) =
      ∫⁻ x in X, ∏ a : ↥(layer A d), κ (askAt T (toCoord (startRim Φ.start)) a x) (B a) ∂Φ.law.map (readout Φ ω0 A d) := by
  have hT := h.1
  have hR := measurable_readout h ω0 A d
  have hN : Measurable fun z => fun a : ↥(layer A d) => Φ.node z a := Measurable.of_eval fun a => h.2.2.2.2.1 a
  let g : (({b : List ℕ // b.length < d} → Ω) × LoopDisk × (List ℕ → ℕ → ℝ)) → Data Ω :=
    fun q => (fun a => if ha : a ∈ A ∧ a.length < d then q.1 ⟨a, ha.2⟩ else ω0, q.2)
  have hg : Measurable g := by
    refine (Measurable.of_eval fun a => ?_).prodMk measurable_snd
    by_cases ha : a ∈ A ∧ a.length < d
    · simp only [ha, and_self, dite_true]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [ha, dite_false]; exact measurable_const
  let B' : List ℕ → Set Ω := fun a => if ha : a ∈ layer A d then B ⟨a, ha⟩ else univ
  have hB' : ∀ a, MeasurableSet (B' a) := fun a => by
    by_cases ha : a ∈ layer A d
    · simp only [B', dite_eq_left ha]; exact hB _
    · simp only [B', dite_eq_right ha]; exact .univ
  have hBB : ∀ a : ↥(layer A d), B' a = B a := fun a => dite_eq_left a.2
  have e := hκ d (layer A d) (g ⁻¹' X) B' (fun a ha => (Finset.mem_filter.1 ha).2) (hg hX) hB'
  dsimp only at e
  have hgR : ∀ z, g ((fun a => Φ.node z a.1 : {a : List ℕ // a.length < d} → Ω), T.disk (Φ.node z []), Φ.marks z) = readout Φ ω0 A d z := by
    intro z
    refine Prod.ext (funext fun a => ?_) rfl
    by_cases ha : a ∈ A ∧ a.length < d <;> simp [g, readout, ha]
  have hpre : (fun z => ((fun a => Φ.node z a.1 : {a : List ℕ // a.length < d} → Ω), T.disk (Φ.node z []), Φ.marks z)) ⁻¹' (g ⁻¹' X) =
      readout Φ ω0 A d ⁻¹' X := by ext z; simp only [mem_preimage, hgR]
  rw [hpre] at e
  have hF : Measurable fun x : Data Ω => ∏ a : ↥(layer A d), κ (askAt T (toCoord (startRim Φ.start)) a x) (B a) := by
    refine Finset.measurable_prod _ fun a _ => ?_
    exact (Kernel.measurable_coe κ (hB a)).comp (measurable_askAt hT (toCoord (startRim Φ.start)) a)
  rw [Measure.map_apply (hR.prodMk hN) (hX.prod (.univ_pi hB)), setLIntegral_map hX hF hR]
  refine Eq.trans ?_ (e.trans ?_)
  · congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_univ_pi, mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun h a ha => ?_, fun h a => ?_⟩
    · have := h ⟨a, ha⟩; rwa [← hBB] at this
    · rw [← hBB]; exact h a a.2
  · refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hz] with z ⟨h1, h2, h3⟩
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun a _ => ?_
    have ha := Finset.mem_filter.1 a.2
    rw [hBB, readout_ask hA h1 h2 h3 ha.1 ha.2.le]

theorem ask_ac {Φ : FanSpace T Z} (h : IsFan Φ) (hz : ∀ᵐ z ∂Φ.law, (∀ a, Plain (Φ.path z a)) ∧ Aims Φ z ∧ Gives Φ z) (ω0 : Ω)
    {A : Finset (List ℕ)} (hA : Closed A) {a : List ℕ} (ha : a ∈ A) {d : ℕ} (hd : a.length ≤ d) {p : LoopDisk × ℝ → Prop}
    (hp : ∀ᵐ q ∂T.law.map (ask T), p q) :
    ∀ᵐ x ∂Φ.law.map (readout Φ ω0 A d), p (askAt T (toCoord (startRim Φ.start)) a x) := by
  have hT := h.1
  have hR := measurable_readout h ω0 A d
  have hQ := measurable_askAt hT (toCoord (startRim Φ.start)) a
  have hk := measurable_ask hT
  refine ae_of_ae_map (f := askAt T (toCoord (startRim Φ.start)) a) hQ.aemeasurable (p := p) ?_
  have e : (Φ.law.map (readout Φ ω0 A d)).map (askAt T (toCoord (startRim Φ.start)) a) = (Φ.law.map fun z => Φ.node z a).map (ask T) := by
    rw [Measure.map_map hQ hR, Measure.map_map hk (h.2.2.2.2.1 a)]
    refine Measure.map_congr ?_
    filter_upwards [hz] with z ⟨h1, h2, h3⟩ using readout_ask hA h1 h2 h3 ha hd
  rw [e]
  exact ((node_law h a).map hk).ae_le hp

/-- **The laws agree where the start windows ask the same.** -/
theorem agree [StandardBorelSpace Ω] {Φ : FanSpace T Z} {Ψ : FanSpace T Z'} (h : IsFan Φ) (h' : IsFan Ψ)
    (hz : ∀ᵐ z ∂Φ.law, (∀ a, Plain (Φ.path z a)) ∧ Aims Φ z ∧ Gives Φ z)
    (hz' : ∀ᵐ z ∂Ψ.law, (∀ a, Plain (Ψ.path z a)) ∧ Aims Ψ z ∧ Gives Ψ z) (ω0 : Ω) {A : Finset (List ℕ)} (hA : Closed A) (d : ℕ) :
    (Φ.law.map (readout Φ ω0 A d)).restrict (Agree T (toCoord (startRim Φ.start)) (toCoord (startRim Ψ.start)) A d) =
      (Ψ.law.map (readout Ψ ω0 A d)).restrict (Agree T (toCoord (startRim Φ.start)) (toCoord (startRim Ψ.start)) A d) := by
  have hT := h.1
  have := h.2.2.2.1
  have := h'.2.2.2.1
  set c0 := toCoord (startRim Φ.start) with hc0
  set c1 := toCoord (startRim Ψ.start) with hc1
  induction d with
  | zero =>
    have e : ∀ {W : Type} [MeasurableSpace W] {Θ : FanSpace T W}, IsFan Θ → Θ.law.map (readout Θ ω0 A 0) =
        (unitLaw.prod (Measure.infinitePi fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw)).map
          (Prod.mk (fun _ => ω0 : List ℕ → Ω)) := by
      intro W _ Θ hΘ
      have hm : Measurable fun z => (T.disk (Θ.node z []), Θ.marks z) := (hT.2.1.comp (hΘ.2.2.2.2.1 [])).prodMk hΘ.2.2.2.2.2.1
      rw [← hΘ.2.2.2.2.2.2.1, Measure.map_map measurable_prodMk_left hm]
      congr 1
      funext z
      simp [readout]
    rw [e h, e h']
  | succ d ih =>
    obtain ⟨κ, hκ, hlaw⟩ := h.2.2.2.2.2.2.2.2.2
    obtain ⟨κ', hκ', hlaw'⟩ := h'.2.2.2.2.2.2.2.2.2
    set G := Agree T c0 c1 A (d + 1) with hG
    have mG : MeasurableSet G := measurableSet_agree hT c0 c1 A (d + 1)
    have hsub : G ⊆ Agree T c0 c1 A d := fun x hx a ha hl => hx a ha (hl.trans (Nat.lt_succ_self d))
    have hμ : (Φ.law.map (readout Φ ω0 A d)).restrict G = (Ψ.law.map (readout Ψ ω0 A d)).restrict G := by
      have := congrArg (fun m => Measure.restrict m G) ih
      simpa only [Measure.restrict_restrict mG, inter_eq_left.2 hsub] using this
    let N : Z → (↥(layer A d) → Ω) := fun z a => Φ.node z a
    let N' : Z' → (↥(layer A d) → Ω) := fun z a => Ψ.node z a
    have hN : Measurable N := Measurable.of_eval fun a => h.2.2.2.2.1 a
    have hN' : Measurable N' := Measurable.of_eval fun a => h'.2.2.2.2.1 a
    have hR := measurable_readout h ω0 A d
    have hR' := measurable_readout h' ω0 A d
    have key : (Φ.law.map fun z => (readout Φ ω0 A d z, N z)).restrict (Prod.fst ⁻¹' G) =
        (Ψ.law.map fun z => (readout Ψ ω0 A d z, N' z)).restrict (Prod.fst ⁻¹' G) := by
      have p1 : IsProbabilityMeasure (Φ.law.map fun z => (readout Φ ω0 A d z, N z)) :=
        (Measure.isProbabilityMeasure_map_iff (hR.prodMk hN).aemeasurable).2 inferInstance
      have p2 : IsProbabilityMeasure (Ψ.law.map fun z => (readout Ψ ω0 A d z, N' z)) :=
        (Measure.isProbabilityMeasure_map_iff (hR'.prodMk hN').aemeasurable).2 inferInstance
      refine ext_box fun X B hX hB => ?_
      have e : (X ×ˢ univ.pi B) ∩ (Prod.fst ⁻¹' G) = (X ∩ G) ×ˢ univ.pi B := by ext q; simp only [mem_inter_iff, mem_prod, mem_preimage]; tauto
      rw [Measure.restrict_apply (hX.prod (.univ_pi hB)), Measure.restrict_apply (hX.prod (.univ_pi hB)), e,
        layer_law h hz ω0 hA hlaw d (hX.inter mG) hB, layer_law h' hz' ω0 hA hlaw' d (hX.inter mG) hB,
        ← Measure.restrict_restrict hX, ← Measure.restrict_restrict hX, ← hc0, ← hc1, ← hμ]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      have h1 : ∀ᵐ x ∂(Φ.law.map (readout Φ ω0 A d)).restrict G, ∀ a : ↥(layer A d), κ (askAt T c0 a x) = κ' (askAt T c0 a x) :=
        ae_restrict_of_ae (ae_all_iff.2 fun a =>
          ask_ac h hz ω0 hA (Finset.mem_filter.1 a.2).1 (Finset.mem_filter.1 a.2).2.le (redraw_unique hT hκ hκ'))
      filter_upwards [h1, ae_restrict_mem mG] with x h2 h3
      refine Finset.prod_congr rfl fun a _ => ?_
      have ha := Finset.mem_filter.1 a.2
      rw [h2 a, h3 a ha.1 (by omega)]
    let up : Data Ω × (↥(layer A d) → Ω) → Data Ω := fun q => (fun a => if ha : a ∈ layer A d then q.2 ⟨a, ha⟩ else q.1.1 a, q.1.2)
    have hup : Measurable up := by
      refine (Measurable.of_eval fun a => ?_).prodMk measurable_fst.snd
      by_cases ha : a ∈ layer A d
      · simp only [dite_eq_left ha]; exact (measurable_pi_apply _).comp measurable_snd
      · simp only [dite_eq_right ha]; exact (measurable_pi_apply a).comp measurable_fst.fst
    have hG' : up ⁻¹' G = Prod.fst ⁻¹' G := by
      have hs : ∀ (q : Data Ω × (↥(layer A d) → Ω)) (a : List ℕ), a.length < d + 1 → ∀ c, askAt T c a (up q) = askAt T c a q.1 := by
        intro q a ha c
        refine askAt_congr T c (fun b hb hb' => ?_) rfl
        have hl : b.length < a.length := hb.length_le.lt_of_ne fun h => hb' (hb.eq_of_length h)
        have : b ∉ layer A d := fun hm => by have := (Finset.mem_filter.1 hm).2; omega
        simp only [up, dite_eq_right this]
      ext q
      refine forall₃_congr fun a _ hl => ?_
      rw [hs q a hl, hs q a hl]
    have hread : ∀ {W : Type} [MeasurableSpace W] (Θ : FanSpace T W) (z : W),
        up (readout Θ ω0 A d z, fun a : ↥(layer A d) => Θ.node z a) = readout Θ ω0 A (d + 1) z := by
      intro W _ Θ z
      refine Prod.ext (funext fun a => ?_) rfl
      by_cases ha : a ∈ A
      · rcases lt_trichotomy a.length d with hl | hl | hl
        · have h1 : ¬ a ∈ layer A d := fun hm => hl.ne (Finset.mem_filter.1 hm).2
          have h2 : a.length < d + 1 := by omega
          simp only [up, dite_eq_right h1, readout, ha, hl, h2, and_self]
        · have h1 : a ∈ layer A d := Finset.mem_filter.2 ⟨ha, hl⟩
          have h2 : a.length < d + 1 := by omega
          simp only [up, dite_eq_left h1, readout, ha, h2, and_self, ite_true]
        · have h1 : ¬ a ∈ layer A d := fun hm => hl.ne' (Finset.mem_filter.1 hm).2
          have h2 : ¬ a.length < d + 1 := by omega
          have h3 : ¬ a.length < d := by omega
          simp only [up, dite_eq_right h1, readout, h2, h3, and_false]
      · have h1 : ¬ a ∈ layer A d := fun hm => ha (Finset.mem_filter.1 hm).1
        simp only [up, dite_eq_right h1, readout, ha, false_and]
    have e1 : Φ.law.map (readout Φ ω0 A (d + 1)) = (Φ.law.map fun z => (readout Φ ω0 A d z, N z)).map up := by
      rw [Measure.map_map hup (hR.prodMk hN)]; congr 1; funext z; exact (hread Φ z).symm
    have e2 : Ψ.law.map (readout Ψ ω0 A (d + 1)) = (Ψ.law.map fun z => (readout Ψ ω0 A d z, N' z)).map up := by
      rw [Measure.map_map hup (hR'.prodMk hN')]; congr 1; funext z; exact (hread Ψ z).symm
    rw [e1, e2, Measure.restrict_map hup mG, Measure.restrict_map hup mG, hG', key]

end CriticalFK.P908
#print axioms CriticalFK.P908.agree
