import CriticalFK.P1949Law

/-! P1949: the first node of the disk in the limit law on positive size: every label is a place in [0,1), no ties, the order is that of the places,
and there is no other disk. So the first node is a function of source, places, and the rest (`rebuild`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1949
open I01 P1768

def labS (n : Node) (k : ℕ) : Unit ⊕ ℝ := n.elim (fun _ => .inl ()) fun v => v.2.2.2.2.2.2.2.1 k
def ordS (n : Node) (j : ℕ) : Unit ⊕ ℕ := n.elim (fun _ => .inl ()) fun v => v.2.2.2.2.2.2.2.2 j
def val (l : Unit ⊕ ℝ) : ℝ := l.elim (fun _ => 0) id

theorem labS_continuous (k : ℕ) : Continuous fun n => labS n k := continuous_const.sumElim (by fun_prop)
theorem ordS_continuous (j : ℕ) : Continuous fun n => ordS n j := continuous_const.sumElim (by fun_prop)
theorem val_continuous : Continuous val := continuous_const.sumElim continuous_id

theorem closed_forall {X : Type*} {ι : Sort*} [TopologicalSpace X] {p : ι → X → Prop} (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  have e : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext; simp
  rw [e]; exact isClosed_iInter h

theorem measurable_forall {X : Type*} [MeasurableSpace X] {p : ℕ → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∀ i, p i x} := by
  have e : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext; simp
  rw [e]; exact MeasurableSet.iInter h

/-- Labels are places in [0,1], the order agrees with them. Closed. -/
def Weak (n : Node) : Prop :=
  (∀ k, labS n k ∈ range (Sum.inr : ℝ → Unit ⊕ ℝ) ∧ val (labS n k) ∈ Icc (0:ℝ) 1) ∧ (∀ k, ordS n (Nat.pair k k) = .inr 0) ∧
  ∀ j : ℕ, (ordS n j = .inr 0 ∧ val (labS n j.unpair.1) ≤ val (labS n j.unpair.2)) ∨
    (ordS n j = .inr 1 ∧ val (labS n j.unpair.2) ≤ val (labS n j.unpair.1))

theorem weak_closed : IsClosed {n | Weak n} := by
  have hv : ∀ k, Continuous fun n => val (labS n k) := fun k => val_continuous.comp (labS_continuous k)
  have ho : ∀ (j : ℕ) (m : ℕ), IsClosed {n | ordS n j = .inr m} := fun j m => isClosed_eq (ordS_continuous j) continuous_const
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact closed_forall fun k => (isClosed_range_inr.preimage (labS_continuous k)).inter (isClosed_Icc.preimage (hv k))
  · exact closed_forall fun k => ho _ _
  · exact closed_forall fun j => ((ho j 0).inter (isClosed_le (hv _) (hv _))).union ((ho j 1).inter (isClosed_le (hv _) (hv _)))

theorem weak_finite {p : ℕ} (hp : 0 < p) (D : S03.Disk p) (s : Seeds) (P unit : ℝ) : Weak (diskFreshTree D s P unit []) := by
  obtain ⟨v,key,h1,-,-,-,h5,h6⟩ := fresh_root hp D s P unit
  have hN : (0:ℝ) < p := by exact_mod_cast hp
  rw [h1]
  have e1 : ∀ k, labS (.inr v) k = _ := h5
  have e2 : ∀ j, ordS (.inr v) j = _ := h6
  refine ⟨fun k => ?_,fun k => ?_,fun j => ?_⟩
  · rw [e1]
    exact ⟨⟨_,rfl⟩,by change 0 ≤ _ / (p:ℝ); positivity,(div_le_one hN).2 (by exact_mod_cast (Nat.mod_lt _ hp).le)⟩
  · rw [e2]; simp
  · rw [e1, e1, e2]
    split_ifs with hle
    · exact .inl ⟨rfl,(div_le_div_iff_of_pos_right hN).2 (by exact_mod_cast hle)⟩
    · exact .inr ⟨rfl,(div_le_div_iff_of_pos_right hN).2 (by exact_mod_cast (not_le.1 hle).le)⟩

/-- Labels in [0,1), and the order is that of the places. -/
def Strong (n : Node) : Prop :=
  (∀ k, ∃ y ∈ Ico (0:ℝ) 1, labS n k = .inr y) ∧
  ∀ j : ℕ, ordS n j = .inr (if val (labS n j.unpair.1) ≤ val (labS n j.unpair.2) then 0 else 1)

theorem strong_of {n : Node} (h : Weak n) (h1 : ∀ k, val (labS n k) ≠ 1) (h2 : ∀ k l, k ≠ l → val (labS n k) ≠ val (labS n l)) : Strong n := by
  refine ⟨fun k => ?_,fun j => ?_⟩
  · obtain ⟨⟨y,hy⟩,h3⟩ := h.1 k
    have := h1 k
    rw [← hy] at h3 this
    exact ⟨y,⟨h3.1,lt_of_le_of_ne h3.2 this⟩,hy.symm⟩
  · by_cases hj : j.unpair.1 = j.unpair.2
    · have h3 := h.2.1 j.unpair.1
      have h4 := Nat.pair_unpair j
      rw [← hj] at h4
      rw [h4] at h3
      rw [h3, hj]; simp
    · rcases h.2.2 j with ⟨h3,h4⟩ | ⟨h3,h4⟩
      · rw [h3, ite_eq_left h4]
      · rw [h3, ite_eq_right (not_le.2 (lt_of_le_of_ne h4 (h2 _ _ (Ne.symm hj))))]

/-! ### Null events of the places -/

theorem wheel_inj {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) (h : wheel x = wheel y) : x = y := by
  obtain ⟨m,hm⟩ := unwheel_wheel x
  obtain ⟨n,hn⟩ := unwheel_wheel y
  rw [h, hn] at hm
  have h1 : x = y + ((n - m : ℤ) : ℝ) := by push_cast; linarith
  have h2 := Int.fract_add_intCast y (n - m)
  rw [← h1, Int.fract_eq_self.2 hx, Int.fract_eq_self.2 hy] at h2
  exact h2

theorem seed_point (z : ℂ) : ∀ᵐ v ∂seedLaw, wheel v ≠ z := by
  have : NullSingletonClass seedLaw := by unfold seedLaw; infer_instance
  by_cases hz : ∃ w ∈ Ico (0:ℝ) 1, wheel w = z
  · obtain ⟨w,hw,rfl⟩ := hz
    have h1 : ∀ᵐ v ∂seedLaw, v ≠ w := (measure_eq_zero_iff_ae_notMem.1 (measure_singleton w)).mono fun v hv => by simpa using hv
    filter_upwards [seed_ae, h1] with v hv h2 h3 using h2 (wheel_inj hv hw h3)
  · filter_upwards [seed_ae] with v hv h3 using hz ⟨v,hv,h3⟩

theorem place_ties {k l : ℕ} (hkl : k ≠ l) : ∀ᵐ L ∂placeLaw, L k ≠ L l := by
  have mS : MeasurableSet {L : Ring | L k ≠ L l} := (measurableSet_eq_fun (measurable_pi_apply k) (measurable_pi_apply l)).compl
  unfold placeLaw
  rw [ae_map_iff places_measurable.aemeasurable mS]
  have h1 := (iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw) (X := fun _ => id) fun _ => measurable_id).indepFun hkl
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable (measurable_pi_apply l).aemeasurable).1 h1
  have h3 : ∀ m : ℕ, (Measure.infinitePi fun _ : ℕ => seedLaw).map (fun t : ℕ → ℝ => t m) = seedLaw := fun m =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw) m).map_eq
  rw [h3, h3] at h2
  have h4 : ∀ᵐ q ∂seedLaw.prod seedLaw, wheel q.1 ≠ wheel q.2 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun v => ?_)
    · exact (measurableSet_eq_fun (wheel_continuous.measurable.comp measurable_fst) (wheel_continuous.measurable.comp measurable_snd)).compl
    · exact (seed_point (wheel v)).mono fun w hw => hw.symm
  rw [← h2] at h4
  have h5 := ae_of_ae_map (f := fun t : ℕ → ℝ => (t k,t l)) ((measurable_pi_apply k).prodMk (measurable_pi_apply l)).aemeasurable h4
  exact h5

/-! ### The limit law -/

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i])
variable {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u))
variable {ρ : Measure Block} [IsFiniteMeasure ρ] {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {u : ℕ → (ℕ → ℝ) × (ℕ → ℝ)}
  (hw : S03.WeakLimit (fun j => referencePairLaw c b (P j) (readerOf Ψ (u j) c b)) ρ)

omit [IsFiniteMeasure ρ] in
/-- Closed facts pass to the limit. -/
theorem closed_ae {C : Set Block} (hC : IsClosed C) (hw : S03.WeakLimit (fun j => referencePairLaw c b (P j) (readerOf Ψ (u j) c b)) ρ)
    (hf : ∀ᶠ j in atTop, ∀ᵐ x ∂referencePairLaw c b (P j) (readerOf Ψ (u j) c b), x ∈ C) : ∀ᵐ x ∂ρ, x ∈ C := by
  have h1 := P1295.open_le hw hC.isOpen_compl (ε := 0) (by simp) (hf.mono fun j hj => (le_of_eq (mem_ae_iff.1 hj)))
  exact mem_ae_iff.2 (le_antisymm h1 zero_le)

theorem law_ae {C : Set Block} (hC : IsClosed C) (hm : ∀ u, Measurable (Ψ u)) (v) (Q : ℝ)
    (hf : ∀ᵐ a ∂referenceBlockLaw c b Q, ∀ U, (blockParameter a Q,blockPayload a U Q (readerOf Ψ v c b)) ∈ C) :
    ∀ᵐ x ∂referencePairLaw c b Q (readerOf Ψ v c b), x ∈ C := by
  have := P1298.blockLaw_probability c b Q
  have := P562.blockSeedsLaw_probability
  unfold referencePairLaw augmentedReferenceLaw
  refine (ae_map_iff (atom_measurable hm v Q).aemeasurable hC.measurableSet).2 ?_
  exact (Measure.quasiMeasurePreserving_fst.ae hf).mono fun z hz => hz _

omit [IsFiniteMeasure ρ] in
include h hm hP hw in
theorem weak_ae : ∀ᵐ x ∂ρ, (x.1.1 0 ≤ 0 ∨ Weak (payloadTree x.2 0 0 [])) ∧ ∀ k, k ≠ 0 → payloadTree x.2 k 0 = S12.emptyPrimary := by
  let C : Set Block := {x | x.1.1 0 ≤ 0 ∨ Weak (payloadTree x.2 0 0 [])} ∩ {x | ∀ k, k ≠ 0 → payloadTree x.2 k 0 = S12.emptyPrimary}
  have hC : IsClosed C := by
    refine IsClosed.inter (IsClosed.union (isClosed_le (f := fun x : Block => x.1.1 0) (by fun_prop) continuous_const)
      (weak_closed.preimage ((continuous_apply ([] : S12.Address)).comp tree0_continuous))) ?_
    refine closed_forall fun k => closed_forall fun _ => isClosed_eq ?_ continuous_const
    unfold payloadTree; fun_prop
  refine closed_ae hC hw ?_
  filter_upwards [hP.eventually_gt_atTop 0] with j hj
  refine law_ae hC hm (u j) (P j) ?_
  filter_upwards [size_ae h (P j)] with a ha U
  refine ⟨?_,fun k hk => other_atom h a U _ _ hk⟩
  have h1 := congrArg (fun r : Read => r.2.1) (reading_atom h a U (P j) Ψ (u j))
  change payloadTree (blockPayload a U (P j) (readerOf Ψ (u j) c b)) 0 0 = _ at h1
  change (blockParameter a (P j)).1 0 ≤ 0 ∨ Weak (payloadTree (blockPayload a U (P j) (readerOf Ψ (u j) c b)) 0 0 [])
  rw [h1, param_first h]
  by_cases ho : a.1.2 (theRow h) ≤ 0
  · exact .inl (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ho) hj.le)
  · exact .inr (weak_finite (by rw [ha]; omega) _ _ _ _)

theorem lab_eq {n : Node} (h : Weak n) (k : ℕ) : labN n k = wheel (val (labS n k) - srcN n) := by
  cases n with
  | inl => obtain ⟨y,hy⟩ := (h.1 0).1; cases hy
  | inr v =>
    obtain ⟨y,hy⟩ := (h.1 k).1
    change circ v.2.2.2.1 (v.2.2.2.2.2.2.2.1 k) = wheel (val (v.2.2.2.2.2.2.2.1 k) - v.2.2.2.1)
    rw [show v.2.2.2.2.2.2.2.1 k = .inr y from hy.symm]; rfl

include h hm hP hw in
/-- **The first node in the limit law.** -/
theorem strong_ae (hΨ : Rootless Ψ) : ∀ᵐ x ∂ρ.restrict Pos, Strong (payloadTree x.2 0 0 []) ∧ srcX x ∈ Ico (0:ℝ) 1 ∧
    ∀ k, k ≠ 0 → payloadTree x.2 k 0 = S12.emptyPrimary := by
  have h1 := ae_restrict_of_ae (s := Pos) (weak_ae h hm hP hw)
  have h2 : ∀ᵐ x ∂ρ.restrict Pos, ∀ k l, k ≠ l → labX x k ≠ labX x l := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
    by_cases hkl : k = l
    · exact ae_of_all _ fun _ h => absurd hkl h
    refine ae_restrict_of_ae_restrict_of_subset (s := Pos) (t := {x | 0 < x.1.1 0}) (fun x (hx : 0 < min (x.1.1 0) (durN (payloadTree x.2 0 0 []))) => show 0 < x.1.1 0 from (lt_min_iff.1 hx).1) ?_
    have h3 : ∀ᵐ L ∂(ρ.restrict {x | 0 < x.1.1 0}).map labX, L k ≠ L l := by
      rw [places_law h hm hP hw]; exact Measure.ae_smul_measure (place_ties hkl) _
    exact (ae_of_ae_map labX_continuous.measurable.aemeasurable h3).mono fun x hx _ => hx
  have h4 := fair_law h hm hP hw hΨ
  have m1 : Measurable fun x : Block => ((srcX x,labX x),restX x) :=
    (srcX_continuous.measurable.prodMk labX_continuous.measurable).prodMk restX_continuous.measurable
  have m2 : Measurable fun q : ℝ × Block => ((q.1,labX q.2),restX q.2) :=
    (measurable_fst.prodMk (labX_continuous.measurable.comp measurable_snd)).prodMk (restX_continuous.measurable.comp measurable_snd)
  have h5 : ∀ᵐ p ∂(ρ.restrict Pos).map (fun x => ((srcX x,labX x),restX x)), p.1.1 ∈ Ico (0:ℝ) 1 ∧ ∀ k, p.1.2 k ≠ wheel (1 - p.1.1) := by
    have mw : Measurable fun p : (ℝ × Ring) × Read => wheel (1 - p.1.1) := wheel_continuous.measurable.comp (by fun_prop)
    rw [h4]
    refine (ae_map_iff m2.aemeasurable ?_).2 ?_
    · refine (measurableSet_Ico.preimage measurable_fst.fst).inter ?_
      exact measurable_forall fun k => (measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst.snd) mw).compl
    · have a1 : ∀ᵐ q ∂seedLaw.prod (ρ.restrict Pos), q.1 ∈ Ico (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae seed_ae
      have a2 : ∀ᵐ q ∂seedLaw.prod (ρ.restrict Pos), ∀ k, labX q.2 k ≠ wheel (1 - q.1) := by
        refine ae_all_iff.2 fun k => ?_
        rw [← Measure.prod_swap]
        refine (ae_map_iff measurable_swap.aemeasurable ?_).2 ((Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun x => ?_))
        · exact (measurableSet_eq_fun (((measurable_pi_apply k).comp labX_continuous.measurable).comp measurable_snd)
            (wheel_continuous.measurable.comp (measurable_const.sub measurable_fst))).compl
        · exact (measurableSet_eq_fun (((measurable_pi_apply k).comp labX_continuous.measurable).comp measurable_fst)
            (wheel_continuous.measurable.comp (measurable_const.sub measurable_snd))).compl
        · filter_upwards [seed_point ((starRingEnd ℂ) (labX x k))] with v hv h6
          refine hv ?_
          change labX x k = wheel (1 - v) at h6
          rw [h6]
          unfold wheel
          rw [← Complex.exp_conj]
          refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1,?_⟩
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
          push_cast; ring
      filter_upwards [a1, a2] with q h1 h2 using ⟨h1,h2⟩
  filter_upwards [h1, h2, ae_of_ae_map m1.aemeasurable h5, ae_restrict_mem pos_measurable] with x hx1 hx2 hx3 hx4
  have hW := hx1.1.resolve_left (not_le.2 (lt_min_iff.1 (show 0 < min (x.1.1 0) (durN (payloadTree x.2 0 0 [])) from hx4)).1)
  refine ⟨strong_of hW (fun k hk => hx3.2 k ?_) (fun k l hkl hv => hx2 k l hkl ?_),hx3.1,hx1.2⟩
  · change labN _ k = wheel (1 - srcN _)
    rw [lab_eq hW, hk]
  · change labN _ k = labN _ l
    rw [lab_eq hW, lab_eq hW, hv]

end CriticalFK.P1949
