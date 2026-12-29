import CriticalFK.P489Tutte
import CriticalFK.P489Disk
import CriticalFK.P481Ring

/-! P489: the ring around a disk with a point outside: values at the vertices, and where the closed side of the seam
ends inside of the flags of the ring. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P489
open ST1 S03 S48 I01

theorem prev_mod {k i : ℕ} (h : i < k) : ((i + (k + 0) - 1) % (k + 0) + 1) % k = i := by
  have : ∀ m, m = k → ((i + m - 1) % m + 1) % k = i := by
    intro m hm
    subst hm
    rw [Nat.mod_add_mod, show i + m - 1 + 1 = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h]
  exact this (k + 0) rfl

section
variable {k : ℕ} {D : Disk k} (hk : 0 < k)

theorem cap_rank (i : Fin (k+0)) : wordRank (capWord k) i true = i.val := by
  unfold wordRank capWord
  have : (Finset.univ.filter fun j : Fin (k+0) => j.val < i.val ∧ (true = true)) = Finset.Iio i := by
    ext j; simp only [and_true, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]; exact Iff.rfl
  rw [this, Fin.card_Iio]

theorem cap_base (i : Fin (k+0)) : ringBase (capWord k) D pointDisk i = some (.inl (.inl (slot D hk i))) := by
  unfold ringBase
  rw [cap_rank, slot_spec D hk i]
  exact ite_eq_left rfl

theorem next_false (i : Fin (k+0)) :
    ringNext (capWord k) D pointDisk (.inr (i, false)) = .inl (.inl (slot D hk i)) := by
  have h : ringNext (capWord k) D pointDisk (.inr (i, false)) =
    if false = (capWord k).val i then .inr (i, !false) else (ringBase (capWord k) D pointDisk i).getD (.inr (i, false)) := rfl
  rw [h, ite_eq_right (by simp [capWord]), cap_base hk]; rfl

theorem next_true (i : Fin (k+0)) : ringNext (capWord k) D pointDisk (.inr (i, true)) = .inr (i, false) :=
  P481.next_true i

theorem next_inner {a : DiskDart D} (h : ¬ Rim D a) :
    ringNext (capWord k) D pointDisk (.inl (.inl a)) = .inl (.inl (diskNext D a)) := by
  have hk := darts_pos a
  have h1 : ¬ ∃ i, ringBase (capWord k) D pointDisk i = some (.inl (.inl a)) := by
    rintro ⟨i, hi⟩
    rw [cap_base hk] at hi
    exact h (Sum.inl.inj (Sum.inl.inj (Option.some.inj hi)) ▸ rim_slot D hk _)
  simp only [ringNext]; rw [dite_eq_right h1]

theorem next_rim (i : Fin (k+0)) :
    ringNext (capWord k) D pointDisk (.inl (.inl (slot D hk i))) = .inr (i, true) := by
  have h1 : ∃ j, ringBase (capWord k) D pointDisk j = some (.inl (.inl (slot D hk i))) := ⟨i, cap_base hk i⟩
  simp only [ringNext]; rw [dite_eq_left h1]
  have h2 := h1.choose_spec
  rw [cap_base hk] at h2
  have h3 := slot_inj hk h1.choose.isLt i.isLt (Sum.inl.inj (Sum.inl.inj (Option.some.inj h2)))
  have h4 : h1.choose = i := Fin.ext h3
  rw [h4]; rfl

/-- Values at the initial vertices in the capped sphere; 0 at the red point. -/
def capV (f : DiskDart D → ℂ) : RingDart D pointDisk → ℂ
  | .inl (.inl a) => f a
  | .inl (.inr a) => Fin.elim0 a
  | .inr (i, true) => f (slot D hk (i.val + 1))
  | .inr (_, false) => 0

theorem capV_vf {f : DiskDart D → ℂ} (hf : VF D f) (x : RingDart D pointDisk) :
    capV hk f (ringNext (capWord k) D pointDisk x) = capV hk f (ringFlip D pointDisk x) := by
  rcases x with (a | a) | ⟨i, _ | _⟩
  · by_cases h : Rim D a
    · obtain ⟨i, hi, rfl⟩ := (rim_iff hk).1 h
      rw [show slot D hk i = slot D hk (⟨i, hi⟩ : Fin (k+0)).val from rfl, next_rim hk]
      change f (slot D hk (i + 1)) = f (diskFlip D (slot D hk i))
      rw [← next_slot]; exact hf _
    · rw [next_inner h]; exact hf a
  · exact Fin.elim0 a
  · rw [next_false hk]
    change f (slot D hk i) = f (slot D hk ((cyclicPrev i).val + 1))
    rw [← slot_mod D hk ((cyclicPrev i).val + 1)]
    congr 2
    exact (prev_mod (k := k) i.isLt).symm
  · rw [next_true]; rfl
end

section
variable {D : S08.Filling} {J : JoinedDisk D.1 D.2}

theorem cap_tvf (h : J.Exact) (hk : 0 < D.1) {f : DiskDart D.2 → ℂ} (hf : VF D.2 f) :
    TVF (representative J.sample.1) (fun s => capV hk f (J.darts s)) := fun s => by
  simp only
  rw [h.2.2.1, h.2.1]; exact capV_vf hk hf _

/-- A flag of the ring. -/
def RFlag (J : JoinedDisk D.1 D.2) (i : Fin (D.1+0)) (b : Bool) (t : ST1.Flag (ST4.size J.index)) : Prop :=
  J.darts (.inl t) = .inr (i, b)

theorem ringFlag_iff {m : ℕ} {b : Bool} {t : ST1.Flag (ST4.size J.index)} :
    ringFlag J m b = some t ↔ ∃ h : m < D.1 + 0, RFlag J ⟨m, h⟩ b t := by
  unfold ringFlag RFlag
  constructor
  · intro h
    split_ifs at h with hm
    refine ⟨hm, ?_⟩
    split at h
    · next t' ht' => cases h; rw [← ht', Equiv.apply_symm_apply]
    · cases h
  · rintro ⟨hm, h⟩
    rw [dite_eq_left hm]
    have : J.darts.symm (.inr (⟨m, hm⟩, b)) = .inl t := by rw [← h, Equiv.symm_apply_apply]
    rw [this]

theorem isCap (h : J.Exact) : P481.IsCap (representative J.sample.1) D.2 J.darts := ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem rflag_eq (h : J.Exact) {i : Fin (D.1+0)} {b : Bool} {t : ST1.Flag (ST4.size J.index)} (ht : RFlag J i b t) :
    t = P481.tf (isCap h) i b := P481.tf_eq (isCap h) ht

theorem rflag_bit (h : J.Exact) {i : Fin (D.1+0)} {b : Bool} {t : ST1.Flag (ST4.size J.index)} (ht : RFlag J i b t) :
    t.2 = !b ∧ occ (representative J.sample.1) t := by
  have hh := h
  obtain ⟨h1, -, -, -, i₀, hi, h0⟩ := hh
  have e : J.anchor = P481.tf (isCap h) i₀ true := P481.tf_eq _ h0
  have hb : (P481.tf (isCap h) i₀ true).2 = false := e ▸ h1
  rw [rflag_eq h ht]
  exact ⟨by rw [P481.tf_bit (isCap h) hi, hb]; simp, (P481.tf_occ (isCap h) hi i b).2 hb⟩

theorem rflag_seam (h : J.Exact) {i : Fin (D.1+0)} {b : Bool} {t : ST1.Flag (ST4.size J.index)} (ht : RFlag J i b t) :
    RFlag J i (!b) (seam (representative J.sample.1) t) := by
  rw [rflag_eq h ht, P481.tf_seam]; exact P481.tf_spec _ _ _

/-- The value at the corner `v` of a ring flag. -/
theorem rflag_v0 (h : J.Exact) (hk : 0 < D.1) (f : DiskDart D.2 → ℂ) {i : Fin (D.1+0)} {b : Bool}
    {t : ST1.Flag (ST4.size J.index)} (ht : RFlag J i b t) :
    w0 (representative J.sample.1) (fun s => capV hk f (J.darts s)) t =
      f (slot D.2 hk (if b then i.val + 1 else i.val)) := by
  have hb := (rflag_bit h ht).1
  unfold w0
  cases b
  · rw [hb]
    change capV hk f (J.darts (tutteFlip (representative J.sample.1) (.inl t))) = _
    rw [h.2.1, ht]
    change f (slot D.2 hk ((cyclicPrev i).val + 1)) = f (slot D.2 hk i)
    rw [← slot_mod D.2 hk ((cyclicPrev i).val + 1)]
    congr 2
    exact prev_mod (k := D.1) i.isLt
  · rw [hb]
    change capV hk f (J.darts (.inl t)) = _
    rw [ht]; rfl

/-! The closed side inside of the ring flags. -/

theorem red_all (h : J.Exact) {i : Fin (D.1+0)} {b : Bool} {t : ST1.Flag (ST4.size J.index)} (ht : RFlag J i b t) :
    spot J t (triangleCorner 2) = redPoint J := by
  have hh := h
  obtain ⟨h1, -, -, -, i₀, hi, h0⟩ := hh
  have hc := isCap h
  have key : ∀ i, spot J (P481.tf hc i true) (triangleCorner 2) = redPoint J := by
    refine P481.cyclic_ind hi ?_ fun i ih => ?_
    · rw [← P481.tf_eq hc h0]; rfl
    · rw [← ih, spot, spot, ← spot_across _ (P481.tf hc i true) (i := 1) (by rw [bary_corner]; simp), P481.tf_across,
        ← show seam _ (P481.tf hc (cyclicNext i) true) = P481.tf hc (cyclicNext i) false from (P481.tf_next hc _).2, seam_eq]
      refine (spot_across _ _ ?_).symm
      rw [si, ite_eq_left (rflag_bit h (P481.tf_spec hc (cyclicNext i) true)).2, bary_corner]; simp
  rw [rflag_eq h ht]
  cases b
  · rw [← (P481.tf_next hc i).2, ← key i, spot, spot, seam_eq]
    refine spot_across _ _ ?_
    rw [si, ite_eq_left (rflag_bit h (P481.tf_spec hc i true)).2, bary_corner]; simp
  · exact key i

theorem trace_bary {t : ST1.Flag (ST4.size J.index)} {p : Triangle}
    (h : spot J t p ∈ interfaceTrace (representative J.sample.1).1.val (representative J.sample.1).2 (capLoop J)) :
    barycentric p 2 ≤ 1 / 3 := by
  obtain ⟨t', -, s, hs⟩ := h
  have := (fiber (fun _ => ()) (fun _ _ _ => rfl) hs).1
  rw [← this]
  have h1 := s.2.1
  unfold segmentPoint
  split_ifs
  · simp [barycentric]
  · simp only [barycentric, Matrix.cons_val]; linarith

theorem side_bary (h : J.Exact) {i : Fin (D.1+0)} {b : Bool} {t : ST1.Flag (ST4.size J.index)} (ht : RFlag J i b t)
    {p : Triangle} (hp : spot J t p ∈ capSide J) : barycentric p 2 ≤ 1 / 3 := by
  by_contra hlt
  rw [not_le] at hlt
  refine hp ?_
  let S : Set Triangle := {q | 1 / 3 < barycentric q 2}
  have hS : IsPreconnected S := by
    refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
    have e : Subtype.val '' S = {q : ℝ × ℝ | 0 ≤ q.1 ∧ 1 / 3 < q.2 ∧ q.1 + q.2 ≤ 1} := by
      ext q; constructor
      · rintro ⟨⟨q, h0, h1, h2⟩, hq, rfl⟩
        exact ⟨h0, by simpa [S, barycentric] using hq, h2⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨⟨q, h0, by linarith, h2⟩, by simpa [S, barycentric] using h1, rfl⟩
    rw [e]
    refine Convex.isPreconnected ?_
    rintro ⟨x, y⟩ ⟨h0, h1, h2⟩ ⟨x', y'⟩ ⟨h0', h1', h2'⟩ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at *
    refine ⟨by positivity, ?_, ?_⟩
    · rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        linarith
      · nlinarith [mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left h1'.le hb]
    · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h2' hb]
  have h1 : spot J t '' S ⊆ (interfaceTrace (representative J.sample.1).1.val
      (representative J.sample.1).2 (capLoop J))ᶜ := by
    rintro _ ⟨q, hq, rfl⟩ hq'
    exact absurd (trace_bary hq') (not_le.2 hq)
  refine (hS.image _ (spot_continuous _ t).continuousOn).subset_connectedComponentIn ?_ h1 ⟨p, hlt, rfl⟩
  exact ⟨triangleCorner 2, by simp only [S, mem_ofPred_eq, bary_corner]; norm_num, red_all h ht⟩

end
end CriticalFK.P489
