import CriticalFK.P467Lvl
import CriticalFK.P467Opt
import CriticalFK.P291Totals
import CriticalFK.P430Palm

/-! P467, part 15: what holds in almost every bead with its line: the cut is good, one disk on the old side, infinitely many beads on the trunk
side, lengths outside a given null set; the totals of the lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-! ## Sets of chains -/

def Occ1 (t : Side) : Set (Chain (Bead 2)) := {y | ∀ k, (can t y k).isSome ↔ k = 0}
def OccI (t : Side) : Set (Chain (Bead 2)) := {y | ∀ n, ∃ k ≥ n, (can t y k).isSome}
def Av (t : Side) (N : Set (ℝ × ℝ)) : Set (Chain (Bead 2)) := {y | ∀ k, (can t y k).elim True fun q => sideLens 2 q.2 ∉ N}

theorem meas_some (t : Side) (k : ℕ) : MeasurableSet {y : Chain (Bead 2) | (can t y k).isSome} := by
  have h := meas_elim (o := fun y : Chain (Bead 2) => can t y k) (c := fun _ => false) (f := fun _ => true) ((measurable_pi_apply k).comp (measurable_can t)) measurable_const measurable_const
  refine (congrArg MeasurableSet (Set.ext fun y => ?_)).mp (h (measurableSet_singleton true))
  show (can t y k).elim false (fun _ => true) = true ↔ (can t y k).isSome = true
  cases can t y k <;> rfl

theorem meas_Occ1 (t : Side) : MeasurableSet (Occ1 t) := by
  have : Occ1 t = ⋂ k, {y | (can t y k).isSome ↔ k = 0} := by ext y; simp [Occ1]
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  by_cases h : k = 0
  · simpa only [h, iff_true] using meas_some t 0
  · simp only [h, iff_false]; exact (meas_some t k).compl
theorem meas_OccI (t : Side) : MeasurableSet (OccI t) := by
  have : OccI t = ⋂ n, ⋃ k, ⋃ _ : n ≤ k, {y | (can t y k).isSome} := by ext y; simp [OccI]
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => meas_some t k
theorem meas_Av (t : Side) {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) : MeasurableSet (Av t N) := by
  have : Av t N = ⋂ k, {y | (can t y k).elim True fun q => sideLens 2 q.2 ∉ N} := by ext y; simp [Av]
  rw [this]
  refine MeasurableSet.iInter fun k => measurableSet_setOfPred.2 ?_
  exact meas_elim (o := fun y : Chain (Bead 2) => can t y k) (c := fun _ => True) (f := fun q => sideLens 2 q.1.2 ∉ N) ((measurable_pi_apply k).comp (measurable_can t)) measurable_const
    (measurableSet_setOfPred.1 ((measurable_sl.comp measurable_fst.snd) hN.compl))

/-! ## The families -/

/-- Entries of the canonical list are the entries of the list in the canonical chart. -/
theorem can_entry {t : Side} {r : RawChain HField} (h : ∀ n p, r n = some p → p.2 ∈ G0) {k : ℕ} {q : ℝ × HField} (hq : can t (plainBeads 2 r) k = some q) :
    ∃ n p, r n = some p ∧ sideLens 2 q.2 = sideLens 2 p.2 := by
  rw [can_plain t h] at hq
  obtain ⟨p, hp, rfl⟩ := map_some hq
  obtain ⟨n, p', hp', -, -, rfl⟩ := cl_some hp
  exact ⟨n, p', hp', sl_nrm (h n p' hp')⟩

theorem mem_Av {t : Side} {N : Set (ℝ × ℝ)} {r : RawChain HField} (h : ∀ n p, r n = some p → p.2 ∈ G0) (hN : ∀ n p, r n = some p → sideLens 2 p.2 ∉ N) : plainBeads 2 r ∈ Av t N := by
  intro k
  cases hk : can t (plainBeads 2 r) k with
  | none => trivial
  | some q =>
    obtain ⟨n, p, hp, e⟩ := can_entry h hk
    show sideLens 2 q.2 ∉ N
    rw [e]; exact hN n p hp

theorem can_single (t : Side) {x : HField} (hx : x ∈ G0) : can t (plainBeads 2 (RawChain.single x)) = RawChain.single (nrm x) := by
  have hs : cl (len 2 t) (RawChain.single x) = RawChain.single x := cl_of_nb fun k p hk => by
    have hk0 : k = 0 := by by_contra h; simp [RawChain.single, h] at hk
    subst hk0
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    have hp : p = (0, x) := by simpa [RawChain.single] using hk.symm
    subst hp
    have : before (len 2 t) (RawChain.single x) 0 = 0 := ENNReal.tsum_eq_zero.2 fun j => by
      by_cases h : j = 0 <;> simp [RawChain.single, h]
    rw [this]; rfl
  rw [can_plain t (r := RawChain.single x) fun n p hp => ?_, hs]
  · funext k; by_cases h : k = 0 <;> simp [RawChain.map, RawChain.single, h]
  · by_cases h : n = 0
    · simp [RawChain.single, h] at hp; rw [← hp]; exact hx
    · simp [RawChain.single, h] at hp

theorem ae_len {W : ℝ} (hW : W23 W) {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) (h0 : rho W N = 0) : ∀ᵐ h ∂beadLaw 2 W, sideLens 2 h ∉ N := by
  refine ae_iff.2 ?_
  simp only [not_not]
  rw [← map_sl hW, Measure.map_apply measurable_sl hN] at h0
  exact h0

theorem disk_ae (t : Side) {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) (h0 : rho 2 N = 0) : ∀ᵐ r ∂D2.map RawChain.single, plainBeads 2 r ∈ Occ1 t ∩ Av t N := by
  have mA := (measurable_plainBeads 2) ((meas_Occ1 t).inter (meas_Av t hN))
  refine (ae_map_iff measurable_single.aemeasurable mA).2 ?_
  filter_upwards [ae_G2, ae_len (Or.inl rfl) hN h0] with x hx hl
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> rw [can_single t hx] <;> by_cases h : k = 0
  · simp [RawChain.single, h]
  · simp [RawChain.single, h]
  · simp only [RawChain.single, h, ite_true]; show sideLens 2 (nrm x) ∉ N; rw [sl_nrm hx]; exact hl
  · simp only [RawChain.single, h, ite_false]; trivial

theorem D1_ae (t : Side) {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) (h0 : rho 3 N = 0) : ∀ᵐ r ∂D1, plainBeads 2 r ∈ OccI t ∩ Av t N := by
  have := P430.sigmaFinite_D3
  have hI := (P434.q3_chain 2 P291.near_two).2.1
  rw [P291.weight_two, P430.chainLaw_eq] at hI
  have mA := (measurable_plainBeads 2) (((meas_OccI t).inter (meas_Av t hN)).inter (meas_T0 t))
  have mI : MeasurableSet {r : RawChain HField | (∀ n p, r n = some p → p.2 ∈ G0 ∧ sideLens 2 p.2 ∉ N) ∧ ∀ n, ∃ k ≥ n, (r k).isSome} := by
    have e : {r : RawChain HField | (∀ n p, r n = some p → p.2 ∈ G0 ∧ sideLens 2 p.2 ∉ N) ∧ ∀ n, ∃ k ≥ n, (r k).isSome} =
        (⋂ n, {r | (r n).elim True fun p => p.2 ∈ G0 ∧ sideLens 2 p.2 ∉ N}) ∩ ⋂ n, ⋃ k, ⋃ _ : n ≤ k, {r | (r k).elim False fun _ => True} := by
      ext r
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
      refine and_congr (forall_congr' fun n => ?_) (forall_congr' fun n => exists_congr fun k => ?_)
      · cases r n <;> simp
      · cases r k <;> simp
    rw [e]
    refine (MeasurableSet.iInter fun n => measurableSet_setOfPred.2 ?_).inter
      (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => measurableSet_setOfPred.2 ?_)
    · exact meas_elim (o := fun r : RawChain HField => r n) (c := fun _ => True) (f := fun q => q.1.2 ∈ G0 ∧ sideLens 2 q.1.2 ∉ N) (measurable_pi_apply n) measurable_const
        (measurableSet_setOfPred.1 ((measurable_fst.snd meas_G0).inter ((measurable_sl.comp measurable_fst.snd) hN.compl)))
    · exact meas_elim (o := fun r : RawChain HField => r k) (c := fun _ => False) (f := fun _ => True) (measurable_pi_apply k) measurable_const measurable_const
  have h1 : ∀ᵐ r ∂D1, (∀ n p, r n = some p → p.2 ∈ G0 ∧ sideLens 2 p.2 ∉ N) ∧ ∀ n, ∃ k ≥ n, (r k).isSome := by
    have a : ∀ᵐ r ∂poissonSeq (P430.inten D3), ∀ n q, r n = some q → q.2 ∈ G0 ∧ sideLens 2 q.2 ∉ N :=
      S08L.ae_poissonSeq (Measure.quasiMeasurePreserving_snd.ae (ae_G3.and (ae_len (Or.inr rfl) hN h0)))
    have h2 := P430.lintegral_D1 (measurable_one.indicator mI.compl)
    rw [lintegral_indicator_one mI.compl] at h2
    refine ae_iff.2 (Eq.trans h2 ?_)
    refine (setLIntegral_congr_fun measurableSet_Ioi fun u hu => (lintegral_congr_ae ?_).trans lintegral_zero).trans lintegral_zero
    filter_upwards [a, hI] with r ha hr
    have h4 : ∀ n, ∃ k ≥ n, (upTo u r k).isSome := fun n => let ⟨k, hk, h3⟩ := (hr u hu).exists_gt n; ⟨k, h3.le, hk⟩
    refine indicator_of_notMem ?_ _
    intro hn
    exact hn ⟨fun n p hp => ha n p (up_some hp), h4⟩
  filter_upwards [h1, D1_good t] with r hr hT
  have hT' := ((mem_T0 t r).1 hT).2
  have hG : ∀ n p, r n = some p → p.2 ∈ G0 := fun n p hp => (hr.1 n p hp).1
  refine ⟨?_, mem_Av hG fun n p hp => (hr.1 n p hp).2⟩
  have i1 : {k | (r k).isSome}.Infinite := fun hf => by
    obtain ⟨b, hb⟩ := hf.bddAbove
    obtain ⟨k, hk, h3⟩ := hr.2 (b + 1)
    exact absurd (hb h3) (by omega)
  have i2 : {k | (can t (plainBeads 2 r) k).isSome}.Infinite := by
    let f : ℕ → ℕ := fun n => (r n).elim 0 fun p => rk (len 2 t) r (len 2 t p.2)
    have hf : ∀ {n p}, r n = some p → f n = rk (len 2 t) r (len 2 t p.2) := fun hp => by simp only [f, hp]; rfl
    refine (i1.image (f := f) ?_).mono ?_
    · intro m hm n hn e
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hm
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hn
      rw [hf hp, hf hq] at e
      exact hT'.uniq (hT'.at_rk hp) (e ▸ hT'.at_rk hq)
    · rintro _ ⟨n, hn, rfl⟩
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
      show (can t (plainBeads 2 r) (f n)).isSome
      rw [can_plain t hG, hf hp, map_eq (hT'.cl_rk hp)]; rfl
  exact fun n => let ⟨k, hk, h3⟩ := i2.exists_gt n; ⟨k, h3.le, hk⟩

end CriticalFK.P467
