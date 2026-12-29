import CriticalFK.P587Mass
import CriticalFK.P587Rows

/-! The charges of one exact choice and the scales satisfy the facts in `Plan`. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P587
open I01 F14 S19 S21 P574

variable {d : ℕ} {f : AddressFrame d}

/-- The charge which one test gives. -/
def chargeAt {w : TagTable d f.scales.J} (D : EqualityData (d+w.links) w.links)
    (z : Fin (d+w.links) × Fin (f.scales.J+1)) : Option (AuxiliaryCharge d) :=
  if z.1 ∈ D.singletons (f.scales.r z.2) z.2 then
      (AddressFrame.charged (f := f) D z.2 z.1).bind fun y => match w y.1 y.2 with
        | .auxiliary _ g => some ⟨y.2,y.1,z.2,g⟩
        | _ => none
    else none

/-- What a charge says about the graph and the tags. -/
structure ChargeFacts (w : TagTable d f.scales.J) (D : EqualityData (d+w.links) w.links)
    (y : AuxiliaryCharge d) (z : Fin (d+w.links) × Fin (f.scales.J+1)) : Prop where
  level : y.level = z.2.val
  probe : ∃ i : Fin (f.scales.J+1), f.probeAt w z.2.val = some i ∧ y.probe = i.val ∧
    ∃ b, w i y.base = .auxiliary b y.tag
  node : D.leaves.node (f.scales.r z.2) (Fin.castAdd w.links y.base) = z.1
  origin : chargeAt (f := f) D z = some y

lemma charged_probe {w : TagTable d f.scales.J} {D : EqualityData (d+w.links) w.links} {j : ℕ}
    {v : Fin (d+w.links)} {z : Fin (f.scales.J+1) × Fin d}
    (h : AddressFrame.charged (f := f) D j v = some z) : f.probeAt w j = some z.1 := by
  unfold AddressFrame.charged at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨i,hi,e,he,a,ha,rfl⟩ := h
  exact hi

lemma charge_facts {w : TagTable d f.scales.J} {D : EqualityData (d+w.links) w.links}
    (hdep : ∀ a, D.leaves.depth (Fin.castAdd w.links a) = f.scales.J)
    {z : Fin (d+w.links) × Fin (f.scales.J+1)} {y : AuxiliaryCharge d}
    (hz : chargeAt (f := f) D z = some y) : ChargeFacts w D y z := by
  have hz0 := hz
  unfold chargeAt at hz
  split_ifs at hz with hs
  obtain ⟨u,hu,hz⟩ := Option.bind_eq_some_iff.1 hz
  have h1 := charged_some D hu
  have hn := singleton_node D _ _ hs (Finset.mem_image_of_mem _ (by
      simp only [Leaves.active, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdep]; exact Nat.lt_succ_iff.1 z.2.isLt)) h1.2.2
  rcases htag : w u.1 u.2 with _ | ⟨b,b'⟩ | ⟨b,b'⟩ | ⟨b,g⟩ | _
  · rw [htag] at hz; simp at hz
  · rw [htag] at hz; simp at hz
  · rw [htag] at hz; simp at hz
  · rw [htag] at hz
    obtain rfl := Option.some.inj hz
    exact ⟨rfl,⟨u.1,charged_probe hu,rfl,b,htag⟩,hn,hz0⟩
  · rw [htag] at hz; simp at hz

theorem charges_mem {w : TagTable d f.scales.J} {D : EqualityData (d+w.links) w.links}
    (hdep : ∀ a, D.leaves.depth (Fin.castAdd w.links a) = f.scales.J) {y : AuxiliaryCharge d}
    (hy : y ∈ AddressFrame.chargesOf (f := f) D) : ∃ z, ChargeFacts w D y z := by
  obtain ⟨z,-,hz⟩ := List.mem_filterMap.1 hy
  exact ⟨z,charge_facts hdep hz⟩

theorem charges_nodup {w : TagTable d f.scales.J} {D : EqualityData (d+w.links) w.links}
    (hdep : ∀ a, D.leaves.depth (Fin.castAdd w.links a) = f.scales.J) :
    (AddressFrame.chargesOf (f := f) D).Nodup := by
  refine List.Nodup.filterMap (fun z z' y h h' => ?_) (Finset.nodup_toList _)
  have h1 := charge_facts (z := z) hdep h
  have h2 := charge_facts (z := z') hdep h'
  have h3 : z.2 = z'.2 := Fin.ext (h1.level.symm.trans h2.level)
  refine Prod.ext ?_ h3
  rw [← h1.node, ← h2.node, h3]

/-- Two charges of one probe and one base have the same tag. -/
theorem charges_tag {w : TagTable d f.scales.J} {D : EqualityData (d+w.links) w.links}
    {y y' : AuxiliaryCharge d} {z z' : Fin (d+w.links) × Fin (f.scales.J+1)}
    (h : ChargeFacts w D y z) (h' : ChargeFacts w D y' z') (hp : y.probe = y'.probe)
    (hb : y.base = y'.base) : y.tag = y'.tag := by
  obtain ⟨i,-,h1,b,h2⟩ := h.probe
  obtain ⟨i',-,h1',b',h2'⟩ := h'.probe
  have h3 : i = i' := Fin.ext (h1.symm.trans (hp.trans h1'))
  rw [← h3, ← hb, h2] at h2'
  exact (WitnessTag.auxiliary.inj h2').2

/-- The probes and bases of the charges are auxiliary entries. -/
theorem charges_entries {w : TagTable d f.scales.J} {D : EqualityData (d+w.links) w.links}
    {Y : Finset (AuxiliaryCharge d)} (hY : ∀ y ∈ Y, ∃ z, ChargeFacts w D y z) :
    (Y.image fun y => (y.probe,y.base)).card ≤ w.auxiliaries := by
  have h : Y.image (fun y => (y.probe,y.base)) ⊆
      ((Finset.univ.filter fun z : Fin (f.scales.J+1) × Fin d =>
        ∃ b g, w z.1 z.2 = .auxiliary b g).image fun z => (z.1.val,z.2)) := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨z,hz⟩ := hY y hy
    obtain ⟨i,-,h1,b,h2⟩ := hz.probe
    exact Finset.mem_image.2 ⟨(i,y.base),Finset.mem_filter.2 ⟨Finset.mem_univ _,b,_,h2⟩,by
      rw [h1]⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

/-- Large size, in terms of the constants. -/
structure Large (f : AddressFrame d) (C c α M A Mlog : ℝ) (p₀ : ℕ) : Prop where
  log_one : ∀ j ≤ f.scales.J+1, 1 ≤ Real.log (f.scales.r j)
  log_top : ∀ j ≤ f.scales.J+1, Real.log (f.scales.r 0) ≤ Mlog * Real.log (f.scales.r j)
  ratio : C ≤ f.scales.R
  big : A*Mlog + M*C + 2*α + 10*p₀ + 1 ≤ c * (f.scales.R:ℝ)^f.stride

lemma unit_pos : (1:ℝ)/10 ≤ 2 / Real.pi^2 := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith

theorem plan_facts (h : Regime f) {C c α M A Mlog : ℝ} {p₀ : ℕ}
    (hl : Large f C c α M A Mlog p₀) (hC : 0 < C) (hc : 0 < c) (hα : 0 ≤ α) (hM : 0 < M)
    (hA : 0 < A) (hMl : 1 ≤ Mlog) {w : TagTable d f.scales.J}
    {D : EqualityData (d+w.links) w.links} {t : Fin d → ℤ}
    (ht : ∀ a, D.leaves.time (Fin.castAdd w.links a) = t a) {Y : Finset (AuxiliaryCharge d)}
    (hY : ∀ y ∈ Y, ∃ z, ChargeFacts w D y z) :
    CriticalFK.P587.Plan f.scales t f.L C c α M A p₀ Y := by
  have hT := h.T_pos
  have hR := h.R_two
  have hR1 : (64:ℝ) ≤ f.scales.R := by exact_mod_cast h.ratio
  have hR0 : (0:ℝ) < f.scales.R := by linarith
  have hr : ∀ j, 0 < f.scales.r j := P404.r_pos hT hR
  have hπ : 0 < 2 / Real.pi^2 := by positivity
  have hstep : ∀ j n, f.scales.r j = (f.scales.R:ℝ)^n * f.scales.r (j+n) := by
    intro j n; unfold Scales.r; rw [pow_add]; field_simp
  have hmono : ∀ i j, i ≤ j → f.scales.r j ≤ f.scales.r i := by
    intro i j hij
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [hstep i n]
    exact le_mul_of_one_le_left (hr _).le (one_le_pow₀ (by linarith))
  have hP : ∀ j ≤ f.scales.J+1, 0 < f.scales.P j := fun j hj => (h.small j hj).2
  have hr1 : ∀ j ≤ f.scales.J+1, 1 ≤ f.scales.r j := fun j hj => (h.small j hj).1
  have hanti : ∀ i i', i ≤ i' → i' ≤ f.scales.J+1 → f.scales.P i' ≤ f.scales.P i := by
    intro i i' h1 h2
    unfold Scales.P
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hmono _ _ h1) hπ.le)
      (Real.log_le_log (hr _) (hmono _ _ h1)) (by linarith [hl.log_one i' h2]) ?_
    exact mul_nonneg hπ.le (hr _).le
  have hP10 : ∀ j ≤ f.scales.J+1, 1/10 ≤ f.scales.P j := by
    intro j hj
    unfold Scales.P
    have h1 := hr1 j hj; have h2 := hl.log_one j hj; have h3 := unit_pos
    calc (1:ℝ)/10 ≤ 2/Real.pi^2 := h3
      _ ≤ 2/Real.pi^2 * f.scales.r j := le_mul_of_one_le_right hπ.le h1
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hπ.le (hr j).le) h2
  set Q := (f.scales.R:ℝ)^f.stride with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by linarith)
  have hE : Real.exp (2*f.L) = Q*Q := by
    have : Real.exp f.L = Q := by
      unfold AddressFrame.L Scales.g
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hR0]
    rw [two_mul, Real.exp_add, this]
  have hbig := hl.big
  have hAM : 0 < A*Mlog := by positivity
  have hMC : 0 < M*C := by positivity
  have hp0 : (0:ℝ) ≤ p₀ := Nat.cast_nonneg _
  have hcQ : c*Q ≤ c*(Q*Q) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hQ1) hc.le
  have hprobe : ∀ y ∈ Y, y.level ≤ f.scales.J ∧ y.probe ≤ f.scales.J ∧
      y.probe < y.level + f.stride ∧ y.level + 3 ≤ y.probe := by
    intro y hy
    obtain ⟨z,hz⟩ := hY y hy
    obtain ⟨i,h1,h2,-⟩ := hz.probe
    have h3 := (probeAt_some h1).2.2
    obtain ⟨-,h4,h5⟩ := Finset.mem_filter.1 h3
    have h6 := hz.level
    have h7 := i.isLt; have h8 := z.2.isLt
    refine ⟨by omega,by omega,by omega,by omega⟩
  have hsame : ∀ y ∈ Y, ∀ y' ∈ Y, y.level = y'.level → y.probe = y'.probe := by
    intro y hy y' hy' hl
    obtain ⟨z,hz⟩ := hY y hy
    obtain ⟨z',hz'⟩ := hY y' hy'
    obtain ⟨i,h1,h2,-⟩ := hz.probe
    obtain ⟨i',h1',h2',-⟩ := hz'.probe
    rw [← hz.level, hl, hz'.level, h1'] at h1
    rw [h2, h2', Option.some.inj h1]
  refine ⟨fun y hy => ⟨(hprobe y hy).1,(hprobe y hy).2.1⟩,hsame,?_,?_,?_,?_,?_,?_,
    fun i i' h1 h2 => hanti i i' h1 (by omega),fun j hj => ?_,fun j hj => (hP _ (by omega)).le,
    fun j hj => mul_pos hA (hP _ (by omega))⟩
  · intro y hy y' hy' hne hlev
    have hpr := hsame y hy y' hy' hlev
    obtain ⟨z,hz⟩ := hY y hy
    obtain ⟨z',hz'⟩ := hY y' hy'
    have h1 : z.2 = z'.2 := Fin.ext (hz.level.symm.trans (hlev.trans hz'.level))
    have h3 : D.leaves.node (f.scales.r z.2) (Fin.castAdd w.links y.base) ≠
        D.leaves.node (f.scales.r z.2) (Fin.castAdd w.links y'.base) := by
      intro hn
      -- both charges come from the same singleton
      have h2 : z = z' := Prod.ext (by rw [← hz.node, ← hz'.node, ← h1]; exact hn) h1
      have h0 := hz.origin
      rw [h2, hz'.origin] at h0
      exact hne (Option.some.inj h0).symm
    have h4 := P405.gap_of_node_ne D.leaves _ h3
    rw [ht, ht] at h4
    have h5 := hprobe y hy
    have h6 := hmono z.2 y.probe (by have := hz.level; omega)
    have h7 := hr (z.2:ℕ)
    linarith
  · intro y hy
    obtain ⟨h1,h2,h3,h4⟩ := hprobe y hy
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show y.level ≤ y.probe by omega)
    have h5 : f.scales.P y.level ≤ Q*Mlog*f.scales.P y.probe := by
      unfold Scales.P
      have h6 : f.scales.r y.level ≤ Q * f.scales.r y.probe := by
        rw [hstep y.level n, ← hn]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (hr _).le
      have h7 : Real.log (f.scales.r y.level) ≤ Mlog * Real.log (f.scales.r y.probe) :=
        (Real.log_le_log (hr _) (hmono 0 _ (Nat.zero_le _))).trans (hl.log_top _ (by omega))
      calc _ ≤ 2/Real.pi^2*(Q*f.scales.r y.probe)*(Mlog*Real.log (f.scales.r y.probe)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h6 hπ.le) h7
              (by linarith [hl.log_one y.level (by omega)])
              (mul_nonneg hπ.le (mul_nonneg (by linarith) (hr _).le))
        _ = _ := by ring
    have h8 := hP y.probe (by omega)
    rw [hE]
    calc A*f.scales.P y.level ≤ A*(Q*Mlog*f.scales.P y.probe) := mul_le_mul_of_nonneg_left h5 hA.le
      _ = (A*Mlog)*(Q*f.scales.P y.probe) := by ring
      _ < (c*Q)*(Q*f.scales.P y.probe) :=
          mul_lt_mul_of_pos_right (by linarith) (mul_pos (by linarith) h8)
      _ = _ := by ring
  · intro y hy
    obtain ⟨h1,h2,h3,h4⟩ := hprobe y hy
    have h5 : C*f.scales.r y.probe ≤ f.scales.r (y.level+1) := by
      rw [hstep (y.level+1) 1, pow_one]
      exact mul_le_mul hl.ratio (hmono _ _ (by omega)) (hr _).le hR0.le
    have h6 : Real.log (f.scales.r y.probe) ≤ Real.log (f.scales.r (y.level+1)) :=
      Real.log_le_log (hr _) (hmono _ _ (by omega))
    unfold Scales.P
    calc _ = 2/Real.pi^2*(C*f.scales.r y.probe)*Real.log (f.scales.r y.probe) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h5 hπ.le) h6
          (by linarith [hl.log_one y.probe (by omega)]) (mul_nonneg hπ.le (hr _).le)
  · intro i hi
    rw [hE, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (hP i (by omega)).le
  · intro i hi
    rw [hE, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (hP i (by omega))
  · intro i hi
    rw [hE]
    have h1 := hP10 i (by omega)
    have h2 : 10*(p₀:ℝ) ≤ c*(Q*Q) := by linarith
    calc (p₀:ℝ) = 10*p₀*(1/10) := by ring
      _ ≤ _ := mul_le_mul h2 h1 (by norm_num) (by positivity)
  · have := hmono j (j+1) (by omega); linarith [hr j]

end CriticalFK.P587
