import CriticalFK.P1494Repair
import CriticalFK.P1494Fan

/-! P1494: the ring flags in cyclic order, the sectors at the rim between two neighbours, and the half slots. -/
noncomputable section
open Set Function Topology Filter MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1742 P1486

theorem slotHalf_of {n : ℕ+} {M : Decorated n} {T : EmbeddedDisk M} {i : ℕ} {d} (hd : boundaryDart T.filling.2 i = some d)
    (b : Bool) : slotHalf T i b = halfSide M b (T.dart d) := by unfold slotHalf; rw [hd]; rfl
theorem slotTrace_of {n : ℕ+} {M : Decorated n} {T : EmbeddedDisk M} {i : ℕ} {d} (hd : boundaryDart T.filling.2 i = some d) :
    T.slotTrace i = tutteSideTrace M (T.dart d) := by unfold EmbeddedDisk.slotTrace; rw [hd]; rfl

section Ring
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D} (h : Coloured.ExactAt red J)

/-- Corner number `m` of the rim: the vertices are even, the middles odd. -/
def crn (red : Bool) (m : ℕ) : Fin 3 := if m % 2 = 1 then 1 else ot red
theorem crn_ap (m) : crn red m ≠ ap red := by unfold crn; split_ifs; exacts [ap_one red, ot_ap red]

theorem rf_exists (h : Coloured.ExactAt red J) (m : ℕ) (hm : m < 2*p) : ∃ t, J.darts (.inl t) =
    .inr (⟨m/2, by omega⟩, decide (m % 2 = 1)) := P1257.Initial.ring_flag (D := ⟨p, D⟩) h _

/-- Ring flag number `m`: number `2i` at the beginning and number `2i+1` at the end of slot `i`. -/
def rf (h : Coloured.ExactAt red J) (m : ℕ) : Flag (ST4.size J.index) :=
  if hm : m < 2*p then (rf_exists h m hm).choose else J.anchor

theorem rf_darts {m : ℕ} (hm : m < 2*p) : J.darts (.inl (rf h m)) = .inr (⟨m/2, by omega⟩, decide (m % 2 = 1)) := by
  unfold rf; rw [dite_eq_left hm]; exact (rf_exists h m hm).choose_spec

theorem rf_ring {m : ℕ} (hm : m < 2*p) : RingFlag J (rf h m) := ⟨_, rf_darts h hm⟩

theorem rf_eq {m : ℕ} (hm : m < 2*p) {t} (ht : J.darts (.inl t) = .inr (⟨m/2, by omega⟩, decide (m % 2 = 1))) : t = rf h m :=
  Sum.inl.inj (J.darts.injective (ht.trans (rf_darts h hm).symm))

theorem rf_surj {t} (ht : RingFlag J t) : ∃ m < 2*p, t = rf h m := by
  obtain ⟨⟨⟨i, hi⟩, b⟩, ht⟩ := ht
  have hi : i < p := hi
  cases b
  · refine ⟨2*i, by omega, rf_eq h (by omega) (ht.trans ?_)⟩
    simp
  · refine ⟨2*i+1, by omega, rf_eq h (by omega) (ht.trans ?_)⟩
    have h1 : (2*i+1)/2 = i := by omega
    have h2 : (2*i+1)%2 = 1 := by omega
    simp [h1, h2]

theorem rf_inj {m m' : ℕ} (hm : m < 2*p) (hm' : m' < 2*p) (he : rf h m = rf h m') : m = m' := by
  have h1 := (rf_darts h hm).symm.trans ((congrArg (fun t => J.darts (.inl t)) he).trans (rf_darts h hm'))
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at h1
  omega

include h in
theorem seam_ot {t} (ht : RingFlag J t) : seam (mp J) t = across (mp J).1.val (ot red) t :=
  ring_seam_eq h ht (ot_one red) (ot_ap red)

theorem rf_succ {m : ℕ} (hm : m+1 < 2*p) :
    rf h (m+1) = across (mp J).1.val (th red (crn red (m+1))) (rf h m) := by
  have h0 := rf_darts h (m := m) (by omega)
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1
  · have h2 : crn red (m+1) = 1 := by unfold crn; rw [ite_eq_left (by omega)]
    rw [h2, show th red 1 = ot red from rfl, ← seam_ot h ⟨_, h0⟩]
    refine (rf_eq h hm ?_).symm
    have h3 : decide (m % 2 = 1) = false := by simp [h1]
    rw [h3] at h0
    refine (P1257.Initial.ring_seam' (D := ⟨p, D⟩) h h0).trans ?_
    have h4 : (m+1)/2 = m/2 := by omega
    have h5 : (m+1)%2 = 1 := by omega
    simp [h4, h5]
  · have h2 : crn red (m+1) = ot red := by unfold crn; rw [ite_eq_right (by omega)]
    have h3 : th red (ot red) = 1 := by unfold th; rw [ite_eq_right (ot_one red)]
    rw [h2, h3]
    refine (rf_eq h hm ?_).symm
    have h4 : decide (m % 2 = 1) = true := by simp [h1]
    rw [h4] at h0
    have h5 := h.2.1 (.inl (rf h m))
    rw [h0] at h5
    refine h5.trans ?_
    have h6 : (m+1)/2 = m/2+1 := by omega
    have h7 : (m+1)%2 = 0 := by omega
    simp only [ringFlip, cyclicNext, h6, h7, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
    exact ⟨Nat.mod_eq_of_lt (by omega), by simp⟩

theorem rf_wrap (hp : 0 < p) : rf h 0 = across (mp J).1.val 1 (rf h (2*p-1)) := by
  have h0 := rf_darts h (m := 2*p-1) (by omega)
  have h4 : decide ((2*p-1) % 2 = 1) = true := by simp; omega
  rw [h4] at h0
  have h5 := h.2.1 (.inl (rf h (2*p-1)))
  rw [h0] at h5
  refine (rf_eq h (by omega) (h5.trans ?_)).symm
  have h6 : (2*p-1)/2 + 1 = p + 0 := by omega
  simp only [ringFlip, cyclicNext, h6, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
  exact ⟨by simp, by simp⟩

/-- The base of a ring flag. -/
def base (h : Coloured.ExactAt red J) (m : ℕ) : Set (FlagSphere (mp J).1.val) :=
  pt (mp J) (rf h m) '' {q | barycentric q (ap red) = 0}

/-- Rim corner number `m`. -/
def rc' (h : Coloured.ExactAt red J) (m : ℕ) : FlagSphere (mp J).1.val := pt (mp J) (rf h m) (triangleCorner (crn red m))

theorem half_eq {i : ℕ} (hi : i < p) (b : Bool) :
    slotHalf (Coloured.interiorAt red J) i b = base h (2*i + if b then 1 else 0) := by
  have h0 := rf_darts h (m := 2*i) (by omega)
  have h1 : decide (2*i % 2 = 1) = false := by simp
  rw [h1] at h0
  obtain ⟨d, h2, h3⟩ := P1257.Initial.ring_base (D := ⟨p, D⟩) h h0
  have h2 : boundaryDart D i = some d := by simpa using h2
  have hr : RingFlag J (rf h (2*i)) := ⟨_, h0⟩
  have h4 := P1257.Initial.ring_seam (D := ⟨p, D⟩) h (P1257.Initial.ring_seam' (D := ⟨p, D⟩) h h0)
  have hf : ¬ P70.firstFlag (mp J) (rf h (2*i)) := by have := h4.1; rwa [P70.firstFlag_seam] at this
  have h5 : tutteNext (mp J) (.inl (rf h (2*i))) = .inr (triangleOf (mp J) (rf h (2*i))) := ite_eq_right hf
  rw [h5] at h3
  have h6 : (Coloured.interiorAt red J).dart d = .inr (triangleOf (mp J) (rf h (2*i))) := inn_of h3
  have h7 := P70.triangleFlag_of_second (mp J) _ hf
  have h8 : rf h (2*i+1) = seam (mp J) (rf h (2*i)) := by
    rw [rf_succ h (by omega), show crn red (2*i+1) = 1 from by unfold crn; rw [ite_eq_left (by omega)], seam_ot h hr]; rfl
  have h9 : (if (seam (mp J) (rf h (2*i))).1.1 ∈ (mp J).2 then (2 : Fin 3) else 0) = ap red := by
    have := ring_occ h ((ring_seam_iff h _).2 hr)
    cases red
    · rw [ite_eq_left (this.2 rfl)]; rfl
    · rw [ite_eq_right (by simpa using this)]; rfl
  rw [slotHalf_of (T := Coloured.interiorAt red J) h2, h6]
  simp only [halfSide, h7, h9]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact congrArg (fun u => pt (P1742.mp J) u '' {q | barycentric q (ap red) = 0}) (P70.seam_involutive (P1742.mp J) (rf h (2*i)))
  · simp only [ite_true, ← h8]; rfl

theorem slot_eq {i : ℕ} (hi : i < p) : (Coloured.interiorAt red J).slotTrace i = base h (2*i) ∪ base h (2*i+1) := by
  rw [show base h (2*i) = _ from (half_eq h hi false).symm, show base h (2*i+1) = _ from (half_eq h hi true).symm]
  obtain ⟨d, hd⟩ := bd_exists D (by omega) i
  rw [slotHalf_of (T := Coloured.interiorAt red J) hd, slotHalf_of (T := Coloured.interiorAt red J) hd,
    slotTrace_of (T := Coloured.interiorAt red J) hd]
  cases hx : (Coloured.interiorAt red J).dart d with
  | inl t => simp [halfSide]
  | inr q => simp only [halfSide, tutteSideTrace, Bool.false_eq_true, ite_false, ite_true]; exact union_comm _ _

theorem rc_mem_base (m) : rc' h m ∈ base h m := ⟨_, by rw [mem_ofPred_eq, bary_c, ite_eq_right (crn_ap m)], rfl⟩

theorem rc_prev {m : ℕ} (hm : m+1 < 2*p) : rc' h (m+1) = pt (mp J) (rf h m) (triangleCorner (crn red (m+1))) := by
  unfold rc'; rw [rf_succ h hm]
  exact corner_eq (mp J) _ (th_ne red (crn_ap (m+1))).symm

/-- A corner of the base of flag `m` with the same type as corner `m`. -/
theorem base_corner_eq {m : ℕ} {t : Flag (ST4.size J.index)} (hz : pt (mp J) t (triangleCorner (crn red m)) ∈ base h m) :
    pt (mp J) t (triangleCorner (crn red m)) = rc' h m := by
  obtain ⟨q, -, he⟩ := hz
  obtain rfl := share_bary (mp J) he
  exact he.symm

/-! ### Sectors -/

theorem sect_exists (k : Fin 3) (t0 : Flag (ST4.size J.index)) (hk : k ≠ ap red) :
    ∃ R : Set (FlagSphere (mp J).1.val), IsOpen R ∧ ∀ t q, pt (mp J) t q ∈ R ↔
      ((t = t0 ∨ t = across (mp J).1.val (th red k) t0) ∧ 1/2 < barycentric q k ∧ barycentric q (ap red) ≠ 0) := by
  refine P84.region_exists (mp J) (fun z => (z.1 = t0 ∨ z.1 = across (mp J).1.val (th red k) t0) ∧
    1/2 < barycentric z.2 k ∧ barycentric z.2 (ap red) ≠ 0) ?_ ?_
  · rintro t q i hi ⟨h1, h2, h3⟩
    have hik : i ≠ k := by rintro rfl; rw [hi] at h2; norm_num at h2
    have hia : i ≠ ap red := by rintro rfl; exact h3 hi
    have : i = th red k := by
      revert hk hik hia; cases red <;> fin_cases k <;> fin_cases i <;> decide
    subst this
    refine ⟨?_, h2, h3⟩
    rcases h1 with rfl | rfl
    · exact .inr rfl
    · exact .inl (P70.across_involutive _ _ _)
  · intro t
    by_cases h1 : t = t0 ∨ t = across (mp J).1.val (th red k) t0
    · simp only [h1, true_and]
      exact (isOpen_lt continuous_const (bary_cont k)).inter (isOpen_ne_fun (bary_cont _) continuous_const)
    · simp only [h1, false_and, ofPred_false]; exact isOpen_empty

/-- The sector at corner `k` between `t0` and its neighbour. -/
def Sect (red : Bool) (J : JoinedDisk p D) (k : Fin 3) (t0 : Flag (ST4.size J.index)) : Set (FlagSphere (mp J).1.val) :=
  if hk : k ≠ ap red then (sect_exists k t0 hk).choose else ∅

theorem sect_open (k t0) : IsOpen (Sect red J k t0) := by
  unfold Sect; split_ifs with hk
  · exact (sect_exists k t0 hk).choose_spec.1
  · exact isOpen_empty

theorem sect_iff {k t0} (hk : k ≠ ap red) (t q) : pt (mp J) t q ∈ Sect red J k t0 ↔
    ((t = t0 ∨ t = across (mp J).1.val (th red k) t0) ∧ 1/2 < barycentric q k ∧ barycentric q (ap red) ≠ 0) := by
  unfold Sect; rw [dite_eq_left hk]; exact (sect_exists k t0 hk).choose_spec.2 t q

theorem sect_same {k} (hk : k ≠ ap red) {t t0 : Flag (ST4.size J.index)}
    (h1 : t = t0 ∨ t = across (mp J).1.val (th red k) t0) : Sect red J k t = Sect red J k t0 := by
  ext z
  induction z using Quotient.inductionOn with | _ z =>
  change pt (P1742.mp J) z.1 z.2 ∈ _ ↔ pt (P1742.mp J) z.1 z.2 ∈ _
  rw [sect_iff hk, sect_iff hk]
  refine and_congr_left fun _ => ?_
  rcases h1 with rfl | rfl
  · rfl
  · rw [P70.across_involutive, or_comm]

/-- Two sectors are equal or disjoint. -/
theorem sect_or {k k' : Fin 3} {t t' : Flag (ST4.size J.index)} (hk : k ≠ ap red) (hk' : k' ≠ ap red)
    {z} (h1 : z ∈ Sect red J k t) (h2 : z ∈ Sect red J k' t') :
    k = k' ∧ (t = t' ∨ t = across (mp J).1.val (th red k) t') ∧ Sect red J k t = Sect red J k' t' := by
  induction z using Quotient.inductionOn with | _ z =>
  obtain ⟨a1, a2, -⟩ := (sect_iff hk z.1 z.2).1 h1
  obtain ⟨b1, b2, -⟩ := (sect_iff hk' z.1 z.2).1 h2
  have : k = k' := by
    by_contra hne
    have hs := bary_sum z.2
    have h0 := bary_nonneg z.2
    have := h0 0; have := h0 1; have := h0 2
    revert hne a2 b2; fin_cases k <;> fin_cases k' <;> simp <;> intros <;> linarith
  subst this
  have key : t = t' ∨ t = across (mp J).1.val (th red k) t' := by
    rcases a1 with a1 | a1 <;> rcases b1 with b1 | b1
    · exact .inl (a1.symm.trans b1)
    · exact .inr (a1.symm.trans b1)
    · right; rw [← b1, a1, P70.across_involutive]
    · left; have := a1.symm.trans b1
      have := congrArg (across (P1742.mp J).1.val (th red k)) this
      rwa [P70.across_involutive, P70.across_involutive] at this
  exact ⟨rfl, key, sect_same hk key⟩

theorem sect_near {k} (hk : k ≠ ap red) (t : Flag (ST4.size J.index)) :
    ∀ᶠ q in 𝓝 (triangleCorner k), barycentric q (ap red) ≠ 0 → pt (mp J) t q ∈ Sect red J k t := by
  have : {q : Triangle | 1/2 < barycentric q k} ∈ 𝓝 (triangleCorner k) :=
    (isOpen_lt continuous_const (bary_cont k)).mem_nhds (by rw [mem_ofPred_eq, bary_c, ite_eq_left rfl]; norm_num)
  filter_upwards [this] with q hq h1
  exact (sect_iff hk t q).2 ⟨.inl rfl, hq, h1⟩

theorem sect_ne {k} (hk : k ≠ ap red) (t : Flag (ST4.size J.index)) : (Sect red J k t).Nonempty := by
  obtain ⟨q, h1, h2⟩ := ((freq_ap (red := red) (triangleCorner k)).and_eventually (sect_near hk t)).exists
  exact ⟨_, h2 h1⟩

/-- Sector number `m` of the rim. -/
abbrev Sm (h : Coloured.ExactAt red J) (m : ℕ) := Sect red J (crn red m) (rf h m)

theorem Sm_inj {m m' : ℕ} (hm : m < 2*p) (hm' : m' < 2*p) (h0' : 1 ≤ m') (he : Sm h m = Sm h m') : m = m' := by
  obtain ⟨z, hz⟩ := sect_ne (J := J) (crn_ap (red := red) m) (rf h m)
  obtain ⟨h1, h2, -⟩ := sect_or (crn_ap m) (crn_ap m') hz (Set.ext_iff.1 he z |>.1 hz)
  have hpar : m % 2 = m' % 2 := by
    unfold crn at h1
    have := ot_one red
    split_ifs at h1 with a b b
    · omega
    · exact (this h1.symm).elim
    · exact (this h1).elim
    · omega
  rcases h2 with h2 | h2
  · exact rf_inj h hm hm' h2
  · obtain ⟨n, rfl⟩ : ∃ n, m' = n + 1 := ⟨m'-1, by omega⟩
    rw [h1, rf_succ h hm', P70.across_involutive] at h2
    have := rf_inj h hm (by omega) h2
    omega

end Ring
end CriticalFK.P1494
