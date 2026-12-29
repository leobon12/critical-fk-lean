import CriticalFK.P584Graph
import CriticalFK.P587Rows

/-! P584: every regular node with a complete window has a test which pays its charge
(L11.5, pp.201--202, and p.210). -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P584
open CriticalFK.I01 CriticalFK.S21

/-- A node which is no singleton has an active row to another node. -/
theorem exists_row {n m : ℕ} (D : EqualityData n m) (r : ℝ) (j : ℕ) {v : Fin n}
    (hv : v ∈ D.leaves.nodes r j) (hs : v ∉ D.singletons r j) :
    ∃ a, j ≤ (D.row a).depth ∧
      D.leaves.node r (D.row a).source ≠ D.leaves.node r (D.row a).target ∧
      (D.leaves.node r (D.row a).source = v ∨ D.leaves.node r (D.row a).target = v) := by
  by_contra hno
  push Not at hno
  have hcon : ∀ u x, D.Connected r j u x → (u = v ↔ x = v) := by
    intro u x h
    induction h with
    | rel u x h =>
      obtain ⟨a, ha, rfl, rfl⟩ := h
      by_cases heq : D.leaves.node r (D.row a).source = D.leaves.node r (D.row a).target
      · rw [heq]
      · have := hno a ha heq
        exact iff_of_false this.1 this.2
    | refl u => rfl
    | symm u x _ ih => exact ih.symm
    | trans u x y _ _ ih1 ih2 => exact ih1.trans ih2
  have hself : D.component r j v = v := (hcon _ _ (component_spec D r j hv).2).1 rfl
  refine hs (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨v, hv, hself⟩, ?_⟩)
  refine Finset.card_eq_one.2 ⟨v, Finset.ext fun x => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, h⟩
    exact (hcon _ _ (component_spec D r j hx).2).2 h
  · rintro rfl
    exact ⟨hv, hself⟩

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

/-- The graph of an exact choice, without the choice. -/
structure Graph (D : EqualityData (d + w.links) w.links) : Prop where
  depth : D.leaves.depth = w.depth
  bases : D.bases = Finset.univ.image (Fin.castAdd w.links)
  source : ∀ e, (D.row e).source = Fin.castAdd w.links (w.link e).2
  target : ∀ e, (D.row e).target = Fin.natAdd d e
  level : ∀ e, (D.row e).depth = (w.link e).1.val
  far : ∀ e, Real.exp (2*f.L) * f.scales.r (w.link e).1 ≤
    2 * |(D.leaves.time (Fin.natAdd d e) : ℝ) - D.leaves.time (Fin.castAdd w.links (w.link e).2)|
  time : ∀ e, 0 ≤ D.leaves.time e ∧ D.leaves.time e ≤ f.horizon

variable {D : EqualityData (d + w.links) w.links}

theorem Graph.valid (h : Graph (f := f) D) : D.Valid f.scales.J := by
  refine ⟨fun e => ?_, fun e he => ?_, fun a => ⟨?_, ?_⟩, fun e he => ?_⟩
  · rw [h.depth]; exact P587.depth_le w e
  · rw [h.bases] at he
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 he
    rw [h.depth, P587.depth_base]
  · rw [h.bases, h.source]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rw [h.level, h.target, h.depth, P587.depth_link]
  · rw [h.bases] at he
    revert he
    refine Fin.addCases (fun a ha => ?_) (fun a _ => ⟨a, h.target a⟩) e
    exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ a)) ha

/-- The far end of a near link is outside the tight block of a singleton. -/
theorem no_link (h : Graph (f := f) D) (hR : 2 ≤ f.scales.R) (hT : 0 < f.scales.T)
    {j : ℕ} {v c : Fin (d + w.links)}
    (hv : v ∈ D.singletons (f.scales.r j) j) (hc : D.leaves.node (f.scales.r j) c = v)
    (hreg : D.leaves.RegularCenter (f.scales.r j) f.scales.R j c) (i : Fin (f.scales.J+1))
    (a : Fin d) (hj : j ∈ assignedNat f.stride f.omission i.val)
    (hcomp : D.component (f.scales.r j) j
      (D.leaves.node (f.scales.r j) (Fin.castAdd w.links a)) = v) (x y : Fin 2) :
    w i a ≠ .nearLink x y := by
  intro htag
  have hm : (i, a) ∈ w.linkSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, x, y, htag⟩
  obtain ⟨e, he⟩ : ∃ e, w.link e = (i, a) :=
    ⟨w.linkSet.equivFin ⟨_, hm⟩, by simp [TagTable.link]⟩
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  have hji : j ≤ i.val := by have := Finset.mem_range.1 hj1; omega
  have hr := P404.r_pos hT hR j
  have hact1 : D.leaves.node (f.scales.r j) (Fin.castAdd w.links a) ∈
      D.leaves.nodes (f.scales.r j) j := by
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [h.depth, P587.depth_base]
    have := i.isLt; omega
  have hact2 : D.leaves.node (f.scales.r j) (Fin.natAdd d e) ∈
      D.leaves.nodes (f.scales.r j) j := by
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [h.depth, P587.depth_link, he]; exact hji
  have hcon : D.Connected (f.scales.r j) j
      (D.leaves.node (f.scales.r j) (Fin.castAdd w.links a))
      (D.leaves.node (f.scales.r j) (Fin.natAdd d e)) :=
    .rel _ _ ⟨e, by rw [h.level, he]; exact hji, by rw [h.source, he], by rw [h.target]⟩
  have hn1 := P587.singleton_node D _ j hv hact1 hcomp
  have hn2 := P587.singleton_node D _ j hv hact2
    ((P405.component_eq_of_connected D _ j hact2 hcon).symm.trans hcomp)
  have h1 := P405.near_center D.leaves hr (by omega : 1 ≤ f.scales.R) hreg (hn1.trans hc.symm)
  have h2 := P405.near_center D.leaves hr (by omega : 1 ≤ f.scales.R) hreg (hn2.trans hc.symm)
  have h3 := abs_sub_le (D.leaves.time (Fin.natAdd d e) : ℝ) (D.leaves.time c)
    (D.leaves.time (Fin.castAdd w.links a))
  rw [abs_sub_comm (D.leaves.time c : ℝ)] at h3
  have h4 := h.far e
  rw [he] at h4
  simp only at h4
  have h5 := (P404.small_radius hr hR).2
  have hR1 : (1:ℝ) < f.scales.R := by exact_mod_cast (by omega : 1 < f.scales.R)
  have hexp : Real.exp (2*f.L) = (f.scales.R:ℝ)^f.stride * (f.scales.R:ℝ)^f.stride := by
    have : 2*f.L = Real.log f.scales.R * f.stride + Real.log f.scales.R * f.stride := by
      unfold AddressFrame.L Scales.g; ring
    rw [this, Real.exp_add, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]
  have hscale : f.scales.r j ≤ (f.scales.R:ℝ)^f.stride * f.scales.r i.val := by
    have h6 : (f.scales.R:ℝ)^i.val ≤ (f.scales.R:ℝ)^f.stride * (f.scales.R:ℝ)^j := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hR1.le (by omega)
    unfold Scales.r
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hone : (1:ℝ) ≤ (f.scales.R:ℝ)^f.stride := one_le_pow₀ hR1.le
  have h7 : f.scales.r j ≤ Real.exp (2*f.L) * f.scales.r i.val := by
    rw [hexp, mul_assoc]
    nlinarith
  linarith

/-- The charged base exists at a covered singleton. -/
theorem charged_exists (h : Graph (f := f) D) {j : ℕ} {v : Fin (d + w.links)}
    (hv : v ∈ coveredSingletons D f.scales j fun _ => coveredAt f.scales f.aPlus f.bMinus
      f.stride f.omission f.phase (f.failed w) j) :
    ∃ z, AddressFrame.charged (f := f) D j v = some z := by
  obtain ⟨hs, e, he, hcov, hcomp⟩ := Finset.mem_filter.1 hv
  obtain ⟨i, hi, hfail, hij⟩ := of_decide_eq_true hcov
  have hiJ : i < f.scales.J + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  obtain ⟨i', hi'⟩ : ∃ i', f.probeAt w j = some i' := by
    have hS : (Finset.univ.filter fun i : Fin (f.scales.J+1) => i.val ∈ f.probes ∧
        i.val ∉ f.failed w ∧ j ∈ assignedNat f.stride f.omission i.val).Nonempty :=
      ⟨⟨i, hiJ⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hfail, hij⟩⟩
    refine ⟨Finset.min' _ hS, ?_⟩
    unfold AddressFrame.probeAt
    exact dite_eq_left hS
  have hsel := P405.U11_2_Selection_of _ _ D f.scales j v fun _ => true
  obtain ⟨e', he'⟩ : ∃ e', selectedBase D f.scales j v (fun _ => true) = some e' := by
    rcases ho : selectedBase D f.scales j v (fun _ => true) with _ | e'
    · exact absurd ⟨e, he, rfl, hcomp⟩ (hsel.1.1 ho)
    · exact ⟨e', rfl⟩
  have hb := (hsel.2 e' he').1
  rw [h.bases] at hb
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
  refine ⟨(i', a), ?_⟩
  unfold AddressFrame.charged
  rw [hi', he']
  simp

/-- The charge of one test. -/
def payOf (lambda θ : ℝ) : Option (S22.ShellTest (d + w.links)) → ℝ
  | some t => if t.singular then θ else lambda * t.bits.card
  | none => 0

/-- The auxiliary charge at one node, as in `chargesOf`. -/
def extra (D : EqualityData (d + w.links) w.links) (v : Fin (d + w.links)) (j : ℕ) :
    Option (AuxiliaryCharge d) :=
  if v ∈ D.singletons (f.scales.r j) j then
    (AddressFrame.charged (f := f) D j v).bind fun y => match w y.1 y.2 with
      | .auxiliary _ g => some ⟨y.2, y.1, j, g⟩
      | _ => none
  else none

/-- The window of the chosen center leaves the timeline. -/
def Outside (D : EqualityData (d + w.links) w.links) (j : ℕ) (v : Fin (d + w.links)) : Prop :=
  ∃ e, D.leaves.center (f.scales.r j) f.scales.R j v = some e ∧
    ¬ ∀ q ∈ S22.testWindow (D.leaves.time e) (f.scales.r j), 0 ≤ q ∧ q ≤ f.horizon

/-- An end of an imprecise row between two nodes. -/
def ImpreciseEnd (D : EqualityData (d + w.links) w.links) (j : ℕ) (v : Fin (d + w.links)) : Prop :=
  ∃ a ∈ D.imprecise f.scales j, D.leaves.node (f.scales.r j) (D.row a).source = v ∨
    D.leaves.node (f.scales.r j) (D.row a).target = v

theorem bitPair_inj {b b' : Bit} (h : bitPair b = bitPair b') : b = b' := by
  obtain ⟨c, s⟩ := b
  obtain ⟨c', s'⟩ := b'
  simp only [bitPair, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  cases s <;> cases s' <;> simp_all

/-- What a covered regular singleton pays. -/
theorem singleton_pays (h : Graph (f := f) D) (hw : f.Proper w) (hR : 2 ≤ f.scales.R)
    (hT : 0 < f.scales.T) {lambda θ : ℝ} (hl : 0 < lambda)
    (hθ : 2 * lambda < θ) {j : ℕ} {v e : Fin (d + w.links)}
    (hv : v ∈ coveredSingletons D f.scales j fun _ => coveredAt f.scales f.aPlus f.bMinus
      f.stride f.omission f.phase (f.failed w) j)
    (he : D.leaves.center (f.scales.r j) f.scales.R j v = some e)
    (hwin : ∀ q ∈ S22.testWindow (D.leaves.time e) (f.scales.r j), 0 ≤ q ∧ q ≤ f.horizon) :
    3/2 * lambda ≤ payOf lambda θ (AddressFrame.testOf (f := f) D v j) +
      lambda / 2 * (if (extra (f := f) D v j).isSome then 1 else 0) := by
  obtain ⟨hev, hreg⟩ := P583.center_some he
  have hs := (Finset.mem_filter.1 hv).1
  obtain ⟨z, hz⟩ := charged_exists h hv
  obtain ⟨⟨hz1, hz2, hz3⟩, -, hz5⟩ := P587.charged_some D hz
  have hnl := no_link h hR hT hs hev hreg z.1 z.2 hz3 hz5
  have hnf : w z.1 z.2 ≠ .failed := fun hf =>
    hz2 (Finset.mem_filter.2 ⟨hz1, z.1.isLt, z.2, hf⟩)
  have htest : ∀ t, tagTest (w z.1 z.2) = some t →
      AddressFrame.testOf (f := f) D v j = some ⟨e, j, false, t.1, t.2⟩ := by
    intro t ht
    unfold AddressFrame.testOf
    simp only [he, Option.bind_eq_bind, Option.bind_some, ite_eq_left hwin, ite_eq_left hs, hz, ht,
      Option.pure_def]
  rcases htag : w z.1 z.2 with _ | ⟨b, b'⟩ | ⟨x, y⟩ | ⟨b, g⟩ | _
  · rw [htest (∅, true) (by rw [htag]; rfl)]
    simp only [payOf, ite_true]
    split_ifs <;> linarith
  · have hne : bitPair b ≠ bitPair b' := fun hb =>
      hw.2.2.1 z.1 z.2 b (by rw [htag, bitPair_inj hb])
    rw [htest ({bitPair b, bitPair b'}, false) (by rw [htag]; rfl)]
    simp only [payOf, Bool.false_eq_true, ite_false, Finset.card_pair hne]
    push_cast
    split_ifs <;> linarith
  · exact absurd htag (hnl x y)
  · rw [htest ({bitPair b}, false) (by rw [htag]; rfl)]
    have hx : (extra (f := f) D v j).isSome := by
      unfold extra
      simp [hs, hz, htag]
    simp only [payOf, Bool.false_eq_true, ite_false, Finset.card_singleton, hx, ite_true]
    push_cast
    linarith
  · exact absurd htag hnf

/-- What a regular node of a larger component pays, if its rows are precise. -/
theorem wall_pays {lambda θ : ℝ} {j : ℕ} {v e : Fin (d + w.links)}
    (hv : v ∈ D.leaves.nodes (f.scales.r j) j) (hs : v ∉ D.singletons (f.scales.r j) j)
    (he : D.leaves.center (f.scales.r j) f.scales.R j v = some e)
    (hwin : ∀ q ∈ S22.testWindow (D.leaves.time e) (f.scales.r j), 0 ≤ q ∧ q ≤ f.horizon)
    (hi : ¬ ImpreciseEnd (f := f) D j v) :
    lambda ≤ payOf lambda θ (AddressFrame.testOf (f := f) D v j) := by
  obtain ⟨a, ha, hne, hor⟩ := exists_row D (f.scales.r j) j hv hs
  have hw : (D.row a).width ≤ f.scales.P (j+1) := by
    by_contra hw
    exact hi ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, not_le.1 hw⟩, hor⟩
  obtain ⟨b, hb⟩ : ∃ b, D.selectedRow f.scales j v = some b := by
    unfold EqualityData.selectedRow
    dsimp only
    rw [dite_eq_left ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hw, hne, hor⟩⟩]
    exact ⟨_, rfl⟩
  have htest : AddressFrame.testOf (f := f) D v j =
      some ⟨e, j, false, wallTest D (f.scales.r j) v b, false⟩ := by
    unfold AddressFrame.testOf
    simp only [he, Option.bind_eq_bind, Option.bind_some, ite_eq_left hwin, ite_eq_right hs, hb,
      Option.pure_def]
  rw [htest]
  simp [payOf, P583.wallTest_card]

end CriticalFK.P584
