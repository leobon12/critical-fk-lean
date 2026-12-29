import CriticalFK.P2180Draw

/-! P2180: the common places (`P2153.Block.Common`) are the inner places of the long arcs (`common_iff`), so two drawings with the same common places have the same long arcs (`arcs_same`). A single slot which does not
belong to an arc is found by `Meets` (`mem_lone`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2180
open I01 P2153

variable {P : ℕ → ℝ} {S T : ℕ → List (ℕ × ℕ)} {σ : Bool} {A : Finset Arc} {X : Finset ℝ}

/-- `P2153.Block.Common` for two sequences of interfaces. -/
def ComS (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) (σ : Bool) (o φ : ℝ) : Prop :=
  ∃ L, Tendsto (fun j => ((S j).length : ℝ) / P j) atTop (𝓝 L) ∧ ∃ α β, 0 ≤ α ∧ α < φ ∧ φ < β ∧ β < L ∧ ∃ v : ℕ → ℤ, Tendsto (fun j => (v j : ℝ) / P j) atTop (𝓝 o) ∧
    ∀ᶠ j in atTop, ∀ a ∈ S j, α * P j ≤ a.2 → (a.2 : ℝ) ≤ β * P j → ∃ c ∈ T j, c.1 = a.1 ∧ (c.2 : ℤ) - (if σ then -1 else 1) * (a.2 : ℤ) = v j

theorem common_def {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (σ : Bool) (o φ : ℝ) :
    b.Common y s t σ o φ ↔ ComS y.primary.scale (b.face y s) (b.face y t) σ o φ := Iff.rfl

theorem finite_freq {ι : Type*} {s : Finset ι} {p : ι → ℕ → Prop} (h : ∃ᶠ n in atTop, ∃ i ∈ s, p i n) : ∃ i ∈ s, ∃ᶠ n in atTop, p i n := by
  by_contra H
  push Not at H
  refine h ?_
  have : ∀ᶠ n in atTop, ∀ i ∈ s, ¬ p i n := (Finset.eventually_all s).2 fun i hi => H i hi
  exact this.mono fun n hn ⟨i,hi,hp⟩ => hn i hi hp

/-- Two entries of a sorted list with the same number are equal. -/
theorem same_label {l : List (ℕ × ℕ)} (h : l.Pairwise fun a b => a.2 < b.2) {v w d : ℕ} (h1 : (v,d) ∈ l) (h2 : (w,d) ∈ l) : v = w := by
  obtain ⟨i,hi,e1⟩ := List.mem_iff_getElem.1 h1
  obtain ⟨j,hj,e2⟩ := List.mem_iff_getElem.1 h2
  rcases lt_trichotomy i j with k | rfl | k
  · have := List.pairwise_iff_getElem.1 h i j hi hj k; rw [e1,e2] at this; exact (lt_irrefl _ this).elim
  · exact congrArg Prod.fst (e1.symm.trans e2)
  · have := List.pairwise_iff_getElem.1 h j i hj hi k; rw [e1,e2] at this; exact (lt_irrefl _ this).elim

/-- The number at the place φ. -/
def spot (P : ℕ → ℝ) (φ : ℝ) (n : ℕ) : ℕ := ⌈φ * P n⌉₊

theorem spot_lim (hP : Tendsto P atTop atTop) {φ : ℝ} (hφ : 0 ≤ φ) : Lim P (fun n => (spot P φ n : ℤ)) φ := by
  have one0 : Tendsto (fun n => (1 : ℝ) / P n) atTop (𝓝 0) := hP.const_div_atTop _
  have h2 : Tendsto (fun n => φ + 1 / P n) atTop (𝓝 φ) := by simpa using (tendsto_const_nhds (x := φ)).add one0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [hP.eventually_gt_atTop 0] with n h
    rw [le_div_iff₀ h]; exact_mod_cast Nat.le_ceil _
  · filter_upwards [hP.eventually_gt_atTop 0] with n h
    have := (Nat.ceil_lt_add_one (mul_nonneg hφ h.le)).le
    rw [div_le_iff₀ h, add_mul, one_div, inv_mul_cancel₀ h.ne']
    exact_mod_cast this

/-- **Common places are inner places of arcs.** -/
theorem common_iff (D : Drawn P S T σ A X) (hP : Tendsto P atTop atTop) {L : ℝ} (F : Full P S L) (τ : Bool) (o φ : ℝ) :
    ComS P S T τ o φ ↔ ∃ a ∈ A, a.2.2 = o ∧ τ = σ ∧ a.1 < φ ∧ φ < a.2.1 := by
  obtain ⟨hS,hL,m,hm,hF⟩ := F
  obtain ⟨lo,hi,c,z,h1,h2,h0,h3⟩ := D.read
  have hm' : Lim P (fun n => (m n : ℤ)) L := by unfold Lim; exact_mod_cast hm
  constructor
  · rintro ⟨L',e1,α,β,a1,a2,a3,a4,v,hv,hc⟩
    obtain rfl := tendsto_nhds_unique e1 hL
    -- every place which is not exceptional lies inside an arc with this offset
    have key : ∀ ψ, α < ψ → ψ < β → ψ ∉ X → (∀ a ∈ A, ψ ≠ a.1 ∧ ψ ≠ a.2.1) → ∃ a ∈ A, a.2.2 = o ∧ τ = σ ∧ a.1 < ψ ∧ ψ < a.2.1 := by
      intro ψ p1 p2 p3 p4
      have p0 : 0 ≤ ψ := a1.trans p1.le
      have ls := spot_lim hP p0
      have ex : ∀ᶠ n in atTop, ∃ a ∈ A, lo a n ≤ spot P ψ n ∧ (spot P ψ n : ℤ) + 1 < hi a n ∧ c a n = v n ∧ sg σ = sg τ := by
        have side : ∀ᶠ n in atTop, ∀ a ∈ A, (lo a n ≤ (spot P ψ n : ℤ) + 1 ∧ (spot P ψ n : ℤ) < hi a n) → lo a n ≤ spot P ψ n ∧ (spot P ψ n : ℤ) + 1 < hi a n := by
          refine (Finset.eventually_all A).2 fun a ha => ?_
          rcases lt_or_gt_of_ne (p4 a ha).1 with h | h
          · filter_upwards [ls.big hP (h1 a ha).1 h 1] with n k1 k2; omega
          · rcases lt_or_gt_of_ne (p4 a ha).2 with h' | h'
            · filter_upwards [(h1 a ha).1.lt hP ls h, ls.big hP (h1 a ha).2.1 h' 1] with n k1 k2 k3; omega
            · filter_upwards [(h1 a ha).2.1.lt hP ls h'] with n k1 k2; omega
        have lone : ∀ᶠ n in atTop, ∀ x ∈ X, z x n ≠ spot P ψ n ∧ z x n ≠ (spot P ψ n : ℤ) + 1 := by
          refine (Finset.eventually_all X).2 fun x hx => ?_
          rcases lt_or_gt_of_ne (fun e => p3 (e ▸ hx) : ψ ≠ x) with h | h
          · filter_upwards [ls.big hP (h2 x hx) h 1] with n k1; omega
          · filter_upwards [(h2 x hx).lt hP ls h] with n k1; omega
        have lα : ∀ᶠ n in atTop, α * P n ≤ (spot P ψ n : ℝ) := by
          filter_upwards [hP.eventually_gt_atTop 0] with n k
          exact (mul_le_mul_of_nonneg_right p1.le k.le).trans (Nat.le_ceil _)
        have lβ : ∀ᶠ n in atTop, (spot P ψ n : ℝ) + 1 ≤ β * P n := by
          have h := (show Tendsto (fun n => ((spot P ψ n : ℤ) : ℝ) / P n) atTop (𝓝 ψ) from ls).add (hP.const_div_atTop (1 : ℝ))
          rw [add_zero] at h
          filter_upwards [h.eventually_lt_const p2, hP.eventually_gt_atTop 0] with n k1 k2
          rw [← add_div, div_lt_iff₀ k2] at k1
          exact_mod_cast k1.le
        have pos : ∀ᶠ n in atTop, 0 < spot P ψ n := by
          filter_upwards [hP.eventually_gt_atTop 0] with n k
          exact Nat.ceil_pos.2 (mul_pos (a1.trans_lt p1) k)
        filter_upwards [hc, hF, h3, D.one, side, lone, lα, lβ, pos, ls.big hP hm' (p2.trans a4) 1, h0] with n k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k0
        have con : ∀ d : ℕ, spot P ψ n ≤ d → d ≤ spot P ψ n + 1 → ∃ b : ℕ, Con (S n) (T n) d b ∧ (b : ℤ) - sg τ * d = v n := by
          intro d q1 q2
          obtain ⟨w,hw⟩ := (k2 d (by omega)).2 (by omega)
          have q1' : (spot P ψ n : ℝ) ≤ d := by exact_mod_cast q1
          have q2' : (d : ℝ) ≤ spot P ψ n + 1 := by exact_mod_cast q2
          obtain ⟨⟨w',b⟩,r1,r2,r3⟩ := k1 _ hw (k7.trans q1') (q2'.trans k8)
          dsimp only at r2 r3
          subst r2
          exact ⟨b,⟨_,hw,r1⟩,r3⟩
        obtain ⟨b,b1,b2⟩ := con _ le_rfl (Nat.le_succ _)
        obtain ⟨b',b3,b4⟩ := con _ (Nat.le_succ _) le_rfl
        have arc : ∀ {d b : ℕ}, Con (S n) (T n) d b → (∀ x ∈ X, z x n ≠ d) → ∃ a ∈ A, lo a n ≤ d ∧ (d : ℤ) < hi a n ∧ (b : ℤ) = c a n + sg σ * d := fun {d b} h hx => by
          rcases (k3 d b).1 h with h | ⟨x,hx',h,-⟩
          · exact h
          · exact (hx x hx' h.symm).elim
        obtain ⟨a,ha,q1,q2,q3⟩ := arc b1 fun x hx => (k6 x hx).1
        have q4 := k5 a ha ⟨by omega,q2⟩
        have h5 := (k0.1 a ha).2 (spot P ψ n + 1) (by omega) q4.2
        have b5 : Con (S n) (T n) (spot P ψ n + 1) (c a n + sg σ * (spot P ψ n + 1)).toNat :=
          (k3 _ _).2 (.inl ⟨a,ha,by push_cast; omega,by push_cast; exact q4.2,by rw [Int.toNat_of_nonneg h5]; push_cast; ring⟩)
        have e5 : (b' : ℤ) = c a n + sg σ * (spot P ψ n + 1) := by rw [k4 _ _ _ b3 b5, Int.toNat_of_nonneg h5]
        push_cast at b4
        have e6 : sg σ = sg τ := by rcases sg_cases σ with e | e <;> rcases sg_cases τ with e' | e' <;> rw [e] at q3 e5 ⊢ <;> rw [e'] at b2 b4 ⊢ <;> omega
        refine ⟨a,ha,q4.1,q4.2,?_,e6⟩
        rw [e6] at q3; omega
      obtain ⟨a,ha,hf⟩ := finite_freq ex.frequently
      have hne := frequently_iff_neBot.1 hf
      have le : ∀ {y : ℕ → ℤ} {y' : ℕ → ℤ} {l l' : ℝ}, Lim P y l → Lim P y' l' → (∃ᶠ n in atTop, y n ≤ y' n) → l ≤ l' := fun {y y' l l'} e e' hh => by
        by_contra hlt
        exact hh ((e'.lt hP e (not_le.1 hlt)).mono fun n hn => not_le.2 hn)
      have es : σ = τ := by
        obtain ⟨n,-,-,-,e⟩ := hf.exists
        cases σ <;> cases τ <;> simp [sg] at e ⊢
      refine ⟨a,ha,?_,es.symm,?_,?_⟩
      · exact le_antisymm (le (h1 a ha).2.2 hv (hf.mono fun n h => h.2.2.1.le)) (le hv (h1 a ha).2.2 (hf.mono fun n h => h.2.2.1.ge))
      · exact lt_of_le_of_ne (le (h1 a ha).1 ls (hf.mono fun n h => h.1)) (p4 a ha).1.symm
      · exact lt_of_le_of_ne (le ls (h1 a ha).2.1 (hf.mono fun n h => by omega)) (p4 a ha).2
    -- exceptional places are finitely many
    let E : Finset ℝ := X ∪ A.image (fun a => a.1) ∪ A.image fun a => a.2.1
    have pick : ∀ u w : ℝ, u < w → ∃ ψ ∈ Ioo u w, ψ ∉ E := fun u w h => by
      obtain ⟨ψ,q1,q2⟩ := (Ioo_infinite h).exists_notMem_finset E
      exact ⟨ψ,q1,q2⟩
    have use : ∀ ψ, α < ψ → ψ < β → ψ ∉ E → ∃ a ∈ A, a.2.2 = o ∧ τ = σ ∧ a.1 < ψ ∧ ψ < a.2.1 := fun ψ p1 p2 p3 => by
      simp only [E, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at p3
      exact key ψ p1 p2 p3.1.1 fun a ha => ⟨fun e => p3.1.2 a ha e.symm,fun e => p3.2 a ha e.symm⟩
    obtain ⟨ψ,⟨p1,p2⟩,p3⟩ := pick α φ a2
    obtain ⟨ψ',⟨p1',p2'⟩,p3'⟩ := pick φ β a3
    obtain ⟨a,ha,q1,q2,q3,q4⟩ := use ψ p1 (p2.trans a3) p3
    obtain ⟨a',ha',q1',q2',q3',q4'⟩ := use ψ' (a2.trans p1') p2' p3'
    obtain rfl := D.offsets a ha a' ha' (q1.trans q1'.symm)
    exact ⟨a,ha,q1,q2,q3.trans p2,p1'.trans q4'⟩
  · rintro ⟨a,ha,rfl,hτ,p1,p2⟩
    rw [hτ]
    have a0 : 0 ≤ a.1 := by
      have : Lim P (fun _ => 0) 0 := by simp [Lim]
      by_contra hlt
      obtain ⟨n,k1,k2⟩ := (((h1 a ha).1.lt hP this (not_le.1 hlt)).and h0).exists
      exact absurd (k2.1 a ha).1 (not_le.2 k1)
    have aL : a.2.1 ≤ L := by
      by_contra hlt
      obtain ⟨u,u1,u2⟩ := exists_between (max_lt (not_le.1 hlt) (D.long a ha))
      have u0 : 0 ≤ u := a0.trans ((le_max_right _ _).trans u1.le)
      obtain ⟨n,k1,k2,k3,k4,k5,k6⟩ := ((hm'.lt hP (spot_lim hP u0) ((le_max_left _ _).trans_lt u1)).and (((h1 a ha).1.lt hP (spot_lim hP u0) ((le_max_right _ _).trans_lt u1)).and
        (((spot_lim hP u0).lt hP (h1 a ha).2.1 u2).and (h0.and (h3.and hF))))).exists
      have h := (k4.1 a ha).2 _ k2.le k3
      obtain ⟨v,b1,-⟩ := (k5 (spot P u n) (c a n + sg σ * spot P u n).toNat).2 (.inl ⟨a,ha,k2.le,k3,Int.toNat_of_nonneg h⟩)
      have := (k6 (spot P u n) (by omega)).1 ⟨v,b1⟩
      omega
    refine ⟨L,hL,(a.1 + φ) / 2,(φ + a.2.1) / 2,by linarith,by linarith,by linarith,by linarith,c a,(h1 a ha).2.2,?_⟩
    have l1 := ((h1 a ha).1 : Tendsto _ _ _).eventually_lt_const (show a.1 < (a.1 + φ) / 2 by linarith)
    have l2 := ((h1 a ha).2.1 : Tendsto _ _ _).eventually_const_lt (show (φ + a.2.1) / 2 < a.2.1 by linarith)
    filter_upwards [l1, l2, hP.eventually_gt_atTop 0, h0, h3] with n k1 k2 k3 k4 k5
    rintro ⟨v,d⟩ hv q1 q2
    dsimp only at q1 q2 ⊢
    rw [div_lt_iff₀ k3] at k1
    rw [lt_div_iff₀ k3] at k2
    have r1 : lo a n < d := by exact_mod_cast k1.trans_le q1
    have r2 : (d : ℤ) < hi a n := by exact_mod_cast q2.trans_lt k2
    have h := (k4.1 a ha).2 d r1.le r2
    obtain ⟨v',b1,b2⟩ := (k5 d (c a n + sg σ * d).toNat).2 (.inl ⟨a,ha,r1.le,r2,Int.toNat_of_nonneg h⟩)
    have : v' = v := same_label (hS n) b1 hv
    subst this
    refine ⟨_,b2,rfl,?_⟩
    dsimp only
    rw [Int.toNat_of_nonneg h]; unfold sg; ring

/-- **Equal common places give equal long arcs.** -/
theorem arcs_same {S' T' : ℕ → List (ℕ × ℕ)} {σ' : Bool} {A' : Finset Arc} {X' : Finset ℝ} (D : Drawn P S T σ A X) (D' : Drawn P S' T' σ' A' X') (hP : Tendsto P atTop atTop) {L L' : ℝ}
    (F : Full P S L) (F' : Full P S' L') (h : ∀ τ o φ, ComS P S T τ o φ ↔ ComS P S' T' τ o φ) : A = A' ∧ (A.Nonempty → σ = σ') := by
  have key : ∀ (A A' : Finset Arc) (σ σ' : Bool), (∀ a ∈ A, a.1 < a.2.1) → (∀ a ∈ A, ∀ a' ∈ A, a.2.2 = a'.2.2 → a = a') → (∀ a ∈ A', ∀ a' ∈ A', a.2.2 = a'.2.2 → a = a') →
      (∀ τ o φ, (∃ a ∈ A, a.2.2 = o ∧ τ = σ ∧ a.1 < φ ∧ φ < a.2.1) ↔ ∃ a ∈ A', a.2.2 = o ∧ τ = σ' ∧ a.1 < φ ∧ φ < a.2.1) → ∀ a ∈ A, a ∈ A' ∧ σ = σ' := by
    intro A A' σ σ' l1 l2 l3 H a ha
    obtain ⟨φ,p1,p2⟩ := exists_between (l1 a ha)
    obtain ⟨a',ha',q1,q2,q3,q4⟩ := (H σ a.2.2 φ).1 ⟨a,ha,rfl,rfl,p1,p2⟩
    have hI : Ioo a.1 a.2.1 = Ioo a'.1 a'.2.1 := by
      ext ψ
      constructor
      · rintro ⟨r1,r2⟩
        obtain ⟨a'',ha'',t1,-,t3,t4⟩ := (H σ a.2.2 ψ).1 ⟨a,ha,rfl,rfl,r1,r2⟩
        obtain rfl := l3 a'' ha'' a' ha' (t1.trans q1.symm)
        exact ⟨t3,t4⟩
      · rintro ⟨r1,r2⟩
        obtain ⟨a'',ha'',t1,-,t3,t4⟩ := (H σ a.2.2 ψ).2 ⟨a',ha',q1,q2,r1,r2⟩
        obtain rfl := l2 a'' ha'' a ha t1
        exact ⟨t3,t4⟩
    have e1 := congrArg sInf hI
    have e2 := congrArg sSup hI
    rw [csInf_Ioo (p1.trans p2), csInf_Ioo (q3.trans q4)] at e1
    rw [csSup_Ioo (p1.trans p2), csSup_Ioo (q3.trans q4)] at e2
    obtain rfl : a = a' := Prod.ext e1 (Prod.ext e2 q1.symm)
    exact ⟨ha',q2⟩
  have H : ∀ τ o φ, (∃ a ∈ A, a.2.2 = o ∧ τ = σ ∧ a.1 < φ ∧ φ < a.2.1) ↔ ∃ a ∈ A', a.2.2 = o ∧ τ = σ' ∧ a.1 < φ ∧ φ < a.2.1 := fun τ o φ => by
    rw [← common_iff D hP F, ← common_iff D' hP F', h]
  have k1 := key A A' σ σ' D.long D.offsets D'.offsets H
  have k2 := key A' A σ' σ D'.long D'.offsets D.offsets fun τ o φ => (H τ o φ).symm
  exact ⟨Finset.Subset.antisymm (fun a ha => (k1 a ha).1) fun a ha => (k2 a ha).1,fun ⟨a,ha⟩ => (k1 a ha).2⟩

/-- Without arcs the single slots are found by `Meets`. -/
theorem mem_lone (D : Drawn P S T σ ∅ X) (hP : Tendsto P atTop atTop) (x : ℝ) : x ∈ X ↔ Meets P S T x := by
  obtain ⟨lo,hi,c,z,h1,h2,h0,h3⟩ := D.read
  constructor
  · intro hx
    refine ⟨fun n => (z x n).toNat,?_,?_⟩
    · refine (show Tendsto _ _ _ from h2 x hx).congr' ?_
      filter_upwards [h0] with n k
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (k.2 x hx)]
    · filter_upwards [h0, h3] with n k1 k2
      exact (k2 _ _).2 (.inr ⟨x,hx,Int.toNat_of_nonneg (k1.2 x hx),rfl⟩)
  · rintro ⟨d,hd,hc⟩
    obtain ⟨x',hx',hf⟩ := finite_freq (s := X) (p := fun x n => (d n : ℤ) = z x n) (Eventually.frequently (by
      filter_upwards [hc, h3] with n k1 k2
      rcases (k2 _ _).1 k1 with ⟨a,ha,-⟩ | ⟨x,hx,e,-⟩
      · simp at ha
      · exact ⟨x,hx,e⟩))
    have hd' : Lim P (fun n => (d n : ℤ)) x := by unfold Lim; exact_mod_cast hd
    have : x = x' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hf ((hd'.lt hP (h2 x' hx') h).mono fun n h => h.ne)
      · exact hf (((h2 x' hx').lt hP hd' h).mono fun n h => h.ne')
    exact this ▸ hx'

end CriticalFK.P2180
