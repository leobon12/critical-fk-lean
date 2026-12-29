import CriticalFK.P1662Sum
import CriticalFK.P1662Meas
import CriticalFK.P1662Same

/-! P1662: a birth is a start caller with random source and list. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P657 P659 F14 P842 P957 P959 P480

/-- Source and list of one birth are replaced. -/
def glue (K : List ℕ) (z : ℝ × (ℕ → ℝ)) (u : Seeds) : Seeds := fun q =>
  if q = (1,K,0) then z.1 else if q.1 = 2 ∧ q.2.1 = K then z.2 q.2.2 else u q

theorem glue_measurable (K : List ℕ) : Measurable fun p : (ℝ × (ℕ → ℝ)) × Seeds => glue K p.1 p.2 := by
  refine measurable_pi_iff.2 fun q => ?_
  unfold glue
  split_ifs
  · exact measurable_fst.fst
  · exact (measurable_pi_apply _).comp measurable_fst.snd
  · exact (measurable_pi_apply _).comp measurable_snd

theorem glue_law (K : List ℕ) {V : Set Seeds} (hV : MeasurableSet V) :
    seedsLaw V = ∫⁻ z, seedsLaw {u | glue K z u ∈ V} ∂(seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw)) := by
  let g : P955.Slots → Option SeedKey := fun a =>
    if a.1 = 0 ∧ ¬ (a.2 = (1,K,0) ∨ (a.2.1 = 2 ∧ a.2.2.1 = K)) then some a.2 else none
  have hg : ∀ a b r, g a = some r → g b = some r → a = b := by
    rintro ⟨i,q⟩ ⟨j,q'⟩ r ha hb
    simp only [g] at ha hb
    split_ifs at ha hb with h1 h2
    have h3 : i = j := h1.1.trans h2.1.symm
    have h4 : q = q' := (Option.some.inj ha).trans (Option.some.inj hb).symm
    rw [h3,h4]
  have hB : MeasurableSet {τ : Tapes | τ 0 ∈ V} := measurable_pi_apply 0 hV
  have h1 := P955.swap_law hg (A := univ) .univ hB fun _ _ _ => Iff.rfl
  have h2 : tapesLaw {τ : Tapes | τ 0 ∈ V} = seedsLaw V := by
    have h := Measure.infinitePi_map_eval (fun _ : ℕ => seedsLaw) 0
    rw [← h,Measure.map_apply (measurable_pi_apply 0) hV]
    rfl
  have h0 : Measurable fun τ : Tapes => τ 0 := measurable_pi_apply 0
  have hN : Measurable fun τ : Tapes => numbersAt K (τ 0) := (numbersAt_measurable K).comp h0
  have h3 : {p : Seeds × Tapes | p.1 ∈ univ ∧ P955.mix g p ∈ {τ : Tapes | τ 0 ∈ V}} =
      {p | glue K (numbersAt K (p.2 0)) p.1 ∈ V} := by
    ext p
    simp only [mem_univ,true_and,mem_ofPred_eq]
    have : P955.mix g p 0 = glue K (numbersAt K (p.2 0)) p.1 := by
      funext q
      simp only [P955.mix,g,glue,numbersAt,true_and]
      by_cases hq : q = (1,K,0)
      · subst hq; simp [sourceSeed]
      · by_cases hq2 : q.1 = 2 ∧ q.2.1 = K
        · obtain ⟨c,b,j⟩ := q
          obtain ⟨rfl,rfl⟩ := hq2
          simp [targetSeed]
        · simp [hq,hq2]
    rw [this]
  have hm : MeasurableSet {p : (ℝ × (ℕ → ℝ)) × Seeds | glue K p.1 p.2 ∈ V} := glue_measurable K hV
  have hf : Measurable fun z => seedsLaw {u | glue K z u ∈ V} := measurable_measure_prodMk_left hm
  have hm2 : MeasurableSet {p : Seeds × Tapes | glue K (numbersAt K (p.2 0)) p.1 ∈ V} :=
    ((hN.comp measurable_snd).prodMk measurable_fst) hm
  rw [h3,measure_univ,one_mul,h2,Measure.prod_apply_symm hm2] at h1
  have h5 : ∫⁻ v, seedsLaw {u | glue K (numbersAt K v) u ∈ V} ∂tapesLaw.map (fun τ : Tapes => τ 0) =
      ∫⁻ τ : Tapes, seedsLaw {u | glue K (numbersAt K (τ 0)) u ∈ V} ∂tapesLaw :=
    lintegral_map (hf.comp (numbersAt_measurable K)) h0
  rw [← h1,← numbersAt_law K,lintegral_map hf (numbersAt_measurable K)]
  have h4 : tapesLaw.map (fun τ : Tapes => τ 0) = seedsLaw := Measure.infinitePi_map_eval (fun _ : ℕ => seedsLaw) 0
  rw [h4] at h5
  exact h5.symm

theorem dense_list_ae : ∀ᵐ z ∂seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw), DenseList z.2 := by
  have hm : MeasurableSet {z : ℝ × (ℕ → ℝ) | DenseList z.2} := by
    have h : {z : ℝ × (ℕ → ℝ) | DenseList z.2} = ⋂ (p : ℕ) (i : Fin p) (n : ℕ), ⋃ j : ℕ,
        {z : ℝ × (ℕ → ℝ) | n < j ∧ slot p (z.2 j) = i} := by
      ext z
      simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
      refine forall_congr' fun p => forall_congr' fun i => ?_
      have hs (j : ℕ) : cyclicSlot p (z.2 j) = some i ↔ slot p (z.2 j) = i := by
        refine ⟨slot_of_cyclic,fun h => ?_⟩
        simp only [slot,cyclicSlot,i.pos,dite_true,Option.map_some,Option.getD_some] at h ⊢
        exact congrArg some (Fin.ext h)
      rw [Set.infinite_iff_exists_gt]
      simp only [mem_ofPred_eq,hs]
      exact forall_congr' fun n => exists_congr fun j => and_comm
    rw [h]
    refine .iInter fun p => .iInter fun i => .iInter fun n => .iUnion fun j => .inter (.const _) ?_
    have hc : Measurable fun z : ℝ × (ℕ → ℝ) => slot p (z.2 j) := by
      let _ : MeasurableSpace (Option (Fin p)) := ⊤
      exact (measurable_from_top (f := fun o : Option (Fin p) => (o.map Fin.val).getD 0)).comp
        ((P800.cyclicSlot_measurable p).comp ((measurable_pi_apply j).comp measurable_snd))
    exact hc (measurableSet_singleton _)
  rw [← numbersAt_law []]
  refine (ae_map_iff (numbersAt_measurable []).aemeasurable hm).2 ?_
  filter_upwards [dense_ae] with u hu
  exact fun p i => hu [] p i

section change
variable {D : Filling} (J : JoinedDisk D.1 D.2) {z : ℝ × (ℕ → ℝ)} {u : Seeds}

theorem glue_source (K : List ℕ) : sourceSeed (glue K z u) K = z.1 := by simp [sourceSeed,glue]

theorem glue_target (K : List ℕ) (j : ℕ) : targetSeed (glue K z u) K j = z.2 j := by simp [targetSeed,glue]

theorem glue_other {K : List ℕ} (q : SeedKey) (hq : q.2.1 ≠ K) : glue K z u q = put K z.2 u q := by
  have h1 : q ≠ (1,K,0) := fun h => hq (by rw [h])
  simp [glue,put,hq,h1]

theorem glue_dense {K : List ℕ} (hz : DenseList z.2) (hu : DenseSeeds u) : DenseSeeds (glue K z u) := by
  intro key p i
  by_cases hk : key = K
  · subst hk; simpa only [glue_target] using hz p i
  · have h1 : targetSeed (glue K z u) key = targetSeed u key := funext fun j => by
      rw [targetSeed,glue_other _ hk,put_other _ _ hk]; rfl
    rw [h1]; exact hu key p i

/-- The source number of the root is not read by a start caller. -/
theorem start_glue (hJ : Located J.interior) {M A a} {ρ s : ℕ} {Z : Set ℕ} (hs : s < D.1)
    (hz : DenseList z.2) (hu : DenseSeeds u)
    (h : Hit M A (seeded J (glue J.interior.key z u)) (start J ρ s Z) a) :
    Hit M A (seeded J (put J.interior.key z.2 u)) (start J ρ s Z) a := by
  have hne : (start J ρ s Z).eligible ≠ [] := by
    intro h1
    refine no_target ?_ a h
    unfold FanCaller.target
    exact dif_neg (by rintro ⟨j,t,-,h2,-⟩; rw [h1] at h2; simp at h2)
  exact hit_agree (y := J.sample) (K := J.interior.key) (by simp [EmbeddedDisk.key]) (glue_dense hz hu) (put_dense hz hu)
    glue_other (fun j => by rw [glue_target,put_target]) (start_valid (glue J.interior.key z u) (.inl hs))
    (start_valid (put J.interior.key z.2 u) (.inl hs)) hJ rfl rfl rfl hne start_sub h

/-- A birth with given numbers is a start caller up to its flags. -/
theorem fresh_start {M A a} (h : Hit M A (seeded J (glue J.interior.key z u))
      (freshCaller (seeded J (glue J.interior.key z u)) J.interior true) a) :
    Hit M A (seeded J (glue J.interior.key z u)) (start J (slot D.1 z.1) (slot D.1 z.1) univ) a := by
  have h2 : (((cyclicSlot J.interior.filling.1 (sourceSeed (glue J.interior.key z u) J.interior.key)).map Fin.val).getD 0) =
      slot D.1 z.1 := by rw [glue_source]; rfl
  have h1 : start J (slot D.1 z.1) (slot D.1 z.1) univ =
      {freshCaller (seeded J (glue J.interior.key z u)) J.interior true with fresh := false, positive := false} := by
    simp only [start,freshCaller,mem_univ,decide_true,List.filter_true]
    rw [show sourceSeed (seeded J (glue J.interior.key z u)).2 J.interior.key =
      sourceSeed (glue J.interior.key z u) J.interior.key from rfl,h2]
  rw [h1]
  cases a with
  | nil => exact h
  | cons i a => exact h

end change

/-- **Resampling.** An event which after replacing source and list lies in the one of a start caller. -/
theorem resample {M : ℕ} {a : List ℕ} {C : ℝ≥0∞} (h : StartBound M a C) {k : ℕ} (hk : 0 < k)
    {A : Set (SideLengths × List Step)} {t : ℝ≥0∞} (hA : Bounded A t)
    (P : ∀ D : Filling, JoinedDisk D.1 D.2 → Set Seeds) (hP : ∀ D J, MeasurableSet (P D J))
    (hz : ∀ z : ℝ × (ℕ → ℝ), DenseList z.2 → ∃ (ρ s : ℕ) (Z : Set ℕ), s < k ∧ ∀ (D : Filling) (J : JoinedDisk D.1 D.2), D.1 = k →
      Located J.interior → ∀ u, DenseSeeds u → glue J.interior.key z u ∈ P D J →
        Hit M A (seeded J (put J.interior.key z.2 u)) (start J ρ s Z) a) :
    fanLaw k {x | ∃ J, joinedDisk x.1.2 = some J ∧ x.2 ∈ P x.1 J} ≤ C * t := by
  let ν := seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw)
  let H : Filling → Set Seeds := fun D => {u | ∃ J, joinedDisk D.2 = some J ∧ u ∈ P D J}
  let K : Filling → List ℕ := fun D => match joinedDisk D.2 with | none => [] | some J => J.interior.key
  have hH (D : Filling) : MeasurableSet (H D) := by
    cases hJ : joinedDisk D.2 with
    | none =>
      have : H D = ∅ := by ext u; simp [H,hJ]
      rw [this]; exact .empty
    | some J =>
      have : H D = P D J := by
        ext u; simp only [H,hJ,mem_ofPred_eq,Option.some.injEq,exists_eq_left']
      rw [this]; exact hP _ J
  let f : Filling → ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun D z => seedsLaw {u | glue (K D) z u ∈ H D}
  have hf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right fun D =>
    measurable_measure_prodMk_left (glue_measurable (K D) (hH D))
  calc fanLaw k {x | ∃ J, joinedDisk x.1.2 = some J ∧ x.2 ∈ P x.1 J}
      ≤ ∫⁻ D, seedsLaw (H D) ∂crit k := fan_le k _
    _ = ∫⁻ D, ∫⁻ z, f D z ∂ν ∂crit k := lintegral_congr fun D => glue_law (K D) (hH D)
    _ = ∫⁻ z, ∫⁻ D, f D z ∂crit k ∂ν := lintegral_lintegral_swap hf.aemeasurable
    _ ≤ ∫⁻ _z, C * t ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [dense_list_ae] with z hd
        obtain ⟨ρ,s,Z,hs,hz⟩ := hz z hd
        refine le_trans (lintegral_mono_ae ?_) ((fan_ge k _).trans (h k ρ s Z z.2 hs hd A t hA))
        filter_upwards [exact_disk hk] with D hD
        obtain ⟨rfl,J,hJ,hloc⟩ := hD
        refine measure_mono_ae ?_
        filter_upwards [dense_ae] with u hu hh
        obtain ⟨J',hJ',hh⟩ : ∃ J, joinedDisk D.2 = some J ∧ glue (K D) z u ∈ P D J := hh
        obtain rfl : J = J' := Option.some.inj (hJ.symm.trans hJ')
        have hKD : K D = J.interior.key := by simp only [K,hJ]
        rw [hKD] at hh
        exact ⟨J,hJ,hz D J rfl hloc u hu hh⟩
    _ = C * t := by rw [lintegral_const,measure_univ,mul_one]

/-- Perimeter zero has no hit. -/
theorem zero_null {M A a} {t : ℝ≥0∞} {c : ∀ (D : Filling) (J : JoinedDisk D.1 D.2) (_ : Seeds), FanCaller (ST1.representative J.sample.1)}
    (hc : ∀ D J u, CallerValid (x := seeded J u) (c D J u)) (hd : ∀ D J u, (c D J u).disk = J.interior) :
    fanLaw 0 {x | ∃ J, joinedDisk x.1.2 = some J ∧ Hit M A (seeded J x.2) (c _ J x.2) a} ≤ t := by
  refine (fan_le 0 _).trans (le_trans (le_of_eq ?_) zero_le)
  rw [lintegral_eq_zero_iff (measurable_of_countable _)]
  filter_upwards [crit_per 0] with D hD
  refine measure_mono_null (t := ∅) ?_ measure_empty
  rintro u ⟨J,-,hh⟩
  have h1 := hit_perimeter (hc _ J u) hh
  rw [hd] at h1
  exact absurd h1 (by change ¬ 0 < D.1; omega)

/-- **A birth.** -/
theorem birth_of_start {M : ℕ} {a : List ℕ} {C : ℝ≥0∞} (h : StartBound M a C) : BirthBound M a C := by
  intro k A t hA
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact zero_null (c := fun _ J u => freshCaller (seeded J u) J.interior true)
      (fun _ J u => fresh_valid (x := seeded J u) J.interior (cap_injective J) true) fun _ _ _ => rfl
  exact resample h hk hA (fun D J => {u | Hit M A (seeded J u) (freshCaller (seeded J u) J.interior true) a})
    (fun D J => birth_measurable J.sample M A a J.interior)
    fun z hd => ⟨slot k z.1,slot k z.1,univ,slot_lt hk _,fun D J hD hJ u hu hh => by
      subst hD; exact start_glue J hJ (slot_lt hk _) hd hu (fresh_start J hh)⟩

/-- **A start caller with its own list.** -/
theorem own_of_start {M : ℕ} {a : List ℕ} {C : ℝ≥0∞} (h : StartBound M a C) {k : ℕ} (hk : 0 < k) {ρ s : ℕ} {Z : Set ℕ}
    (hs : s < k) {A : Set (SideLengths × List Step)} {t : ℝ≥0∞} (hA : Bounded A t) :
    fanLaw k {x | ∃ J, joinedDisk x.1.2 = some J ∧ Hit M A (seeded J x.2) (start J ρ s Z) a} ≤ C * t :=
  resample h hk hA (fun D J => {u | Hit M A (seeded J u) (start J ρ s Z) a})
    (fun D J => hit_measurable J.sample M A a (start J ρ s Z))
    fun z hd => ⟨ρ,s,Z,hs,fun D J hD hJ u hu hh => start_glue J hJ (hD ▸ hs) hd hu hh⟩

/-- The constant of one address. -/
theorem both_bounds (M : ℕ) (a : List ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ StartBound M a C ∧ BirthBound M a C := by
  induction a with
  | nil => exact ⟨1,by simp,start_nil M,birth_of_start (start_nil M)⟩
  | cons i a ih =>
    obtain ⟨C,hC,h1,h2⟩ := ih
    have h := start_cons h2 h1 i
    refine ⟨_,?_,h,birth_of_start h⟩
    refine ENNReal.mul_ne_top (by simp) ?_
    unfold stepCost
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hC,hC⟩,
      ENNReal.mul_ne_top (haltCost_ne M) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hC)⟩

end CriticalFK.P1662
