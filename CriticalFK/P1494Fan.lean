import CriticalFK.P1494Web

/-! P1494: the ring of a joined disk as a fan of flags round the cap point. `fan_sep`: a partition of the disk off
a closed set, with a label for every ring flag, separates the sphere off the set and the spokes where the label
changes. `Lab`: the side of a curve just outside of a half slot. -/
noncomputable section
open Set Function Topology Filter MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1742 P1486

/-- The index of the sides `seam` of the ring. -/
def ot (red : Bool) : Fin 3 := if red then 2 else 0
theorem ot_ap (red) : ot red ≠ ap red := by cases red <;> decide
theorem ot_one (red) : ot red ≠ 1 := by cases red <;> decide
theorem ap_one (red) : (1 : Fin 3) ≠ ap red := by cases red <;> decide
theorem idx (red) (i : Fin 3) (h : i ≠ ap red) : i = 1 ∨ i = ot red := by revert h; cases red <;> fin_cases i <;> decide
/-- The third index. -/
def th (red : Bool) (k : Fin 3) : Fin 3 := if k = 1 then ot red else 1
theorem th_ap (red k) : th red k ≠ ap red := by unfold th; split_ifs; exacts [ot_ap red, ap_one red]
theorem th_ne (red) {k} (hk : k ≠ ap red) : th red k ≠ k := by
  revert hk; cases red <;> fin_cases k <;> decide

section Fan
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D} (h : Coloured.ExactAt red J)
include h

theorem not_cell {t} (ht : RingFlag J t) {q : Triangle} (hq : barycentric q (ap red) ≠ 0) : pt (mp J) t q ∉ K red J :=
  fun hz => cell_ne_cap h hz hq ht

/-- **Separation by a fan.** -/
theorem fan_sep {A B Z W : Set (FlagSphere (mp J).1.val)} (lab : Flag (ST4.size J.index) → Prop)
    (hK : A ∪ B ∪ Z = K red J) (hAB : Disjoint A B) (hAZ : Disjoint A Z)
    (hAc : IsClosed (A ∪ Z)) (hBc : IsClosed (B ∪ Z)) (hWc : IsClosed W) (hZW : Z ⊆ W)
    (hA : ∀ t q, RingFlag J t → barycentric q (ap red) = 0 → pt (mp J) t q ∈ A → lab t)
    (hB : ∀ t q, RingFlag J t → barycentric q (ap red) = 0 → pt (mp J) t q ∈ B → ¬ lab t)
    (hW : ∀ t i, RingFlag J t → i ≠ ap red → ¬ (lab t ↔ lab (across (mp J).1.val i t)) →
      ∀ q, barycentric q i = 0 → pt (mp J) t q ∈ W) {x y} (hx : x ∈ A) (hy : y ∈ B) : ¬ Off W x y := by
  have hbase : ∀ t q, RingFlag J t → barycentric q (ap red) = 0 → pt (mp J) t q ∉ W → (lab t ↔ pt (mp J) t q ∈ A) := by
    intro t q ht hq hw
    refine ⟨fun hl => ?_, hA t q ht hq⟩
    have : pt (mp J) t q ∈ A ∪ B ∪ Z := hK ▸ base_cell h ht hq
    rcases this with (h1 | h1) | h1
    · exact h1
    · exact (hB t q ht hq h1 hl).elim
    · exact (hw (hZW h1)).elim
  let Q : Flag (ST4.size J.index) × Triangle → Prop := fun z =>
    if RingFlag J z.1 then lab z.1 else pt (mp J) z.1 z.2 ∈ A
  have hQ : ∀ t q i, barycentric q i = 0 → pt (mp J) t q ∉ W → (Q (across (mp J).1.val i t, q) ↔ Q (t, q)) := by
    intro t q i hi hw
    have he : pt (mp J) (across (mp J).1.val i t) q = pt (mp J) t q := glue_eq (mp J) t i hi
    by_cases h1 : i = ap red
    · have key : ∀ u, pt (mp J) u q = pt (mp J) t q → (Q (u, q) ↔ pt (mp J) t q ∈ A) := by
        intro u hu
        simp only [Q]; split_ifs with hr
        · rw [hbase u q hr (h1 ▸ hi) (hu ▸ hw), hu]
        · rw [hu]
      rw [key _ he, key _ rfl]
    · have h2 := P1486.ring_across h (t := t) h1
      simp only [Q, h2, he]
      split_ifs with hr
      · by_contra hn
        exact hw (hW t i hr h1 (fun e => hn e.symm) q hi)
      · exact Iff.rfl
  have hWo : ∀ t, IsOpen {q | pt (mp J) t q ∉ W} := fun t =>
    hWc.isOpen_compl.preimage (P84.inclusion_continuous (mp J).1.val t)
  obtain ⟨R1, o1, m1⟩ := P84.region_exists (mp J) (fun z => pt (mp J) z.1 z.2 ∉ W ∧ Q z)
    (fun t q i hi hq => by
      have he : pt (mp J) (across (mp J).1.val i t) q = pt (mp J) t q := glue_eq (mp J) t i hi
      exact ⟨by simpa only [he] using hq.1, (hQ t q i hi hq.1).2 hq.2⟩)
    (fun t => by
      by_cases hr : RingFlag J t
      · by_cases hl : lab t
        · simpa only [Q, hr, hl, ite_true, and_true] using hWo t
        · simp only [Q, hr, hl, ite_true, and_false, ofPred_false]; exact isOpen_empty
      · have : {q | pt (mp J) t q ∉ W ∧ Q (t, q)} = {q | pt (mp J) t q ∉ W} ∩ {q | pt (mp J) t q ∉ B ∪ Z} := by
          ext q
          simp only [Q, hr, ite_false, mem_ofPred_eq, mem_inter_iff]
          refine and_congr_right fun hw => ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
          · exact h2.elim (disjoint_left.1 hAB h1) (disjoint_left.1 hAZ h1)
          · have : pt (mp J) t q ∈ A ∪ B ∪ Z := hK ▸ flag_cell h hr q
            rcases this with (h3 | h3) | h3
            · exact h3
            · exact (h1 (.inl h3)).elim
            · exact (h1 (.inr h3)).elim
        change IsOpen {q | pt (mp J) t q ∉ W ∧ Q (t, q)}
        rw [this]
        exact (hWo t).inter (hBc.isOpen_compl.preimage (P84.inclusion_continuous (mp J).1.val t)))
  obtain ⟨R2, o2, m2⟩ := P84.region_exists (mp J) (fun z => pt (mp J) z.1 z.2 ∉ W ∧ ¬ Q z)
    (fun t q i hi hq => by
      have he : pt (mp J) (across (mp J).1.val i t) q = pt (mp J) t q := glue_eq (mp J) t i hi
      exact ⟨by simpa only [he] using hq.1, fun h1 => hq.2 ((hQ t q i hi hq.1).1 h1)⟩)
    (fun t => by
      by_cases hr : RingFlag J t
      · by_cases hl : lab t
        · simp only [Q, hr, hl, ite_true, not_true, and_false, ofPred_false]; exact isOpen_empty
        · simpa only [Q, hr, hl, ite_true, not_false_iff, and_true] using hWo t
      · have : {q | pt (mp J) t q ∉ W ∧ ¬ Q (t, q)} = {q | pt (mp J) t q ∉ W} ∩ {q | pt (mp J) t q ∉ A ∪ Z} := by
          ext q
          simp only [Q, hr, ite_false, mem_ofPred_eq, mem_inter_iff]
          exact and_congr_right fun hw => ⟨fun h1 h2 => h2.elim h1 fun h3 => hw (hZW h3), fun h1 h2 => h1 (.inl h2)⟩
        change IsOpen {q | pt (mp J) t q ∉ W ∧ ¬ Q (t, q)}
        rw [this]
        exact (hWo t).inter (hAc.isOpen_compl.preimage (P84.inclusion_continuous (mp J).1.val t)))
  have hdis : Disjoint R1 R2 := by
    rw [disjoint_left]; intro z g1 g2
    induction z using Quotient.inductionOn with | _ z =>
    exact ((m2 z.1 z.2).1 g2).2 ((m1 z.1 z.2).1 g1).2
  have hcov : Wᶜ ⊆ R1 ∪ R2 := by
    intro z hz
    induction z using Quotient.inductionOn with | _ z =>
    by_cases hq : Q z
    · exact .inl ((m1 z.1 z.2).2 ⟨hz, hq⟩)
    · exact .inr ((m2 z.1 z.2).2 ⟨hz, hq⟩)
  have hread : ∀ z ∈ K red J, z ∉ W → (z ∈ R1 ↔ z ∈ A) := by
    intro z hz hw
    induction z using Quotient.inductionOn with | _ z =>
    refine (m1 z.1 z.2).trans ?_
    refine (and_iff_right hw).trans ?_
    by_cases hr : RingFlag J z.1
    · have h1 : barycentric z.2 (ap red) = 0 := by by_contra h1; exact not_cell h hr h1 hz
      simp only [Q, hr, ite_true]
      exact hbase z.1 z.2 hr h1 hw
    · simp only [Q, hr, ite_false]; exact Iff.rfl
  intro hoff
  obtain ⟨E, e1, e2, e3, e4⟩ := off_iff.1 hoff
  have hxK : x ∈ K red J := hK ▸ .inl (.inl hx)
  have hyK : y ∈ K red J := hK ▸ .inl (.inr hy)
  have hyR := e1.subset_left_of_subset_union o1 o2 hdis (fun z hz => hcov fun hz' => disjoint_left.1 e4 hz hz')
    ⟨x, e2, (hread x hxK (disjoint_left.1 e4 e2)).2 hx⟩ e3
  exact disjoint_left.1 hAB ((hread y hyK (disjoint_left.1 e4 e3)).1 hyR) hy

end Fan

/-! ### Segments in the triangle -/

theorem bary_lin (i : Fin 3) (x y : Triangle) {a b : ℝ} (hab : a + b = 1) {z : Triangle} (hz : a • x.val + b • y.val = z.val) :
    barycentric z i = a * barycentric x i + b * barycentric y i := by
  have h1 := congrArg Prod.fst hz
  have h2 := congrArg Prod.snd hz
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  fin_cases i
  · change 1 - z.val.1 - z.val.2 = a * (1 - x.val.1 - x.val.2) + b * (1 - y.val.1 - y.val.2)
    rw [← h1, ← h2]; linear_combination -hab
  · exact h1.symm
  · exact h2.symm

/-- Sets of the triangle which are closed under segments are connected. -/
theorem pre_conv {A : Set Triangle} (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ z : Triangle,
    a • x.val + b • y.val = z.val → z ∈ A) : IsPreconnected A := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 (Convex.isPreconnected ?_)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨⟨_, triangle_convex x.2 y.2 ha hb hab⟩, hA x hx y hy a b ha hb hab _ rfl, rfl⟩

theorem freq_seg (x y : Triangle) {A : Set Triangle} (hA : ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → ∀ z : Triangle,
    a • x.val + b • y.val = z.val → z ∈ A) : ∃ᶠ q in 𝓝 x, q ∈ A := by
  let g : unitInterval → Triangle := fun s => ⟨(1 - (s:ℝ)) • x.val + (s:ℝ) • y.val,
    triangle_convex x.2 y.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hg0 : g 0 = x := Subtype.ext (by simp [g])
  rw [frequently_iff]
  intro U hU
  have h1 : g ⁻¹' U ∈ 𝓝 (0 : unitInterval) := hg.continuousAt (by rwa [hg0])
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  have hm : min (ε/2) (1/2) ∈ Icc (0:ℝ) 1 := ⟨by positivity, (min_le_right _ _).trans (by norm_num)⟩
  refine ⟨g ⟨_, hm⟩, hb ?_, hA (1 - min (ε/2) (1/2)) (min (ε/2) (1/2)) ?_ (by positivity) (by ring) _ rfl⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [Icc.coe_zero, sub_zero]
    rw [abs_of_nonneg hm.1]
    exact (min_le_left _ _).trans_lt (by linarith)
  · linarith [min_le_right (ε/2) (1/2:ℝ)]

section Label
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D}
variable (red) (J) (Γ S : Set (FlagSphere (mp J).1.val))

/-- Just outside of the point `q` of the base of the ring flag `t` the set `S` begins. -/
def Lq (t : Flag (ST4.size J.index)) (q : Triangle) : Prop :=
  ∀ᶠ q' in 𝓝 q, barycentric q' (ap red) ≠ 0 → pt (mp J) t q' ∈ S

/-- Just outside of `q` there is no point of the curve. -/
def Good (t : Flag (ST4.size J.index)) (q : Triangle) : Prop :=
  ∀ᶠ q' in 𝓝 q, barycentric q' (ap red) ≠ 0 → pt (mp J) t q' ∉ Γ

/-- The middle of the base. -/
def ctr : Triangle := if red then ⟨(1/2, 1/2), by norm_num [triangleSet]⟩ else ⟨(1/2, 0), by norm_num [triangleSet]⟩
theorem ctr_bary (i : Fin 3) : barycentric (ctr red) i = if i = ap red then 0 else 1/2 := by
  cases red <;> fin_cases i <;> norm_num [ctr, barycentric, ap, cr]

/-- The label of a ring flag. -/
def Lab (t : Flag (ST4.size J.index)) : Prop := Lq red J S t (ctr red)

variable {red J Γ S}

theorem freq_ap (q : Triangle) : ∃ᶠ q' in 𝓝 q, barycentric q' (ap red) ≠ 0 := by
  refine freq_seg q (triangleCorner (ap red)) fun a b ha hb hab z hz => ?_
  have := bary_lin (ap red) q _ hab hz
  rw [bary_c, ite_eq_left rfl] at this
  have h1 := mul_nonneg ha.le (bary_nonneg q (ap red))
  exact (by linarith : 0 < barycentric z (ap red)).ne'

theorem Lq_not {S' : Set (FlagSphere (mp J).1.val)} (hS : Disjoint S S') {t q} (h1 : Lq red J S t q)
    (h2 : Lq red J S' t q) : False := by
  obtain ⟨q', h3, h4, h5⟩ := ((freq_ap (red := red) q).and_eventually (h1.and h2)).exists
  exact disjoint_left.1 hS (h4 h3) (h5 h3)

theorem Lq_or {S' : Set (FlagSphere (mp J).1.val)} (hS : IsOpen S) (hS' : IsOpen S') (hd : Disjoint S S')
    (hc : Γᶜ ⊆ S ∪ S') {t q} (hg : Good red J Γ t q) : Lq red J S t q ∨ Lq red J S' t q := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hg
  have hpre : IsPreconnected (Metric.ball q ε ∩ {q' : Triangle | barycentric q' (ap red) ≠ 0}) := by
    refine pre_conv fun x hx y hy a b ha hb hab z hz => ⟨?_, ?_⟩
    · exact (convex_ball q.val ε) hx.1 hy.1 ha hb hab |> fun h => by rw [hz] at h; exact h
    · have h1 := bary_lin (ap red) x y hab hz
      have h2 := lt_of_le_of_ne (bary_nonneg x (ap red)) (Ne.symm hx.2)
      have h3 := lt_of_le_of_ne (bary_nonneg y (ap red)) (Ne.symm hy.2)
      have : 0 < barycentric z (ap red) := by
        rw [h1]
        rcases ha.eq_or_lt with rfl | ha
        · have : b = 1 := by linarith
          subst this; linarith
        · have := mul_pos ha h2; have := mul_nonneg hb h3.le; linarith
      exact this.ne'
  have him := hpre.image (pt (mp J) t) (P84.inclusion_continuous (mp J).1.val t).continuousOn
  have hsub : pt (mp J) t '' (Metric.ball q ε ∩ {q' | barycentric q' (ap red) ≠ 0}) ⊆ S ∪ S' := by
    rintro _ ⟨q', hq, rfl⟩; exact hc (hb q' hq.1 hq.2)
  have key : ∀ T T' : Set (FlagSphere (mp J).1.val), IsOpen T → IsOpen T' → Disjoint T T' →
      pt (mp J) t '' (Metric.ball q ε ∩ {q' | barycentric q' (ap red) ≠ 0}) ⊆ T ∪ T' →
      (∃ q' ∈ Metric.ball q ε ∩ {q' | barycentric q' (ap red) ≠ 0}, pt (mp J) t q' ∈ T) → Lq red J T t q := by
    rintro T T' h1 h2 h3 h4 ⟨q', h5, h6⟩
    refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun q'' h7 h8 => ?_⟩
    exact him.subset_left_of_subset_union h1 h2 h3 h4 ⟨_, mem_image_of_mem _ h5, h6⟩ (mem_image_of_mem _ ⟨h7, h8⟩)
  obtain ⟨q', h3, h4⟩ := ((freq_ap (red := red) q).and_eventually (Metric.ball_mem_nhds q hε)).exists
  rcases hsub (mem_image_of_mem _ ⟨h4, h3⟩) with h5 | h5
  · exact .inl (key S S' hS hS' hd hsub ⟨q', ⟨h4, h3⟩, h5⟩)
  · exact .inr (key S' S hS' hS hd.symm (by rwa [union_comm]) ⟨q', ⟨h4, h3⟩, h5⟩)

theorem Lq_open (t : Flag (ST4.size J.index)) : IsOpen {q | Lq red J S t q} := isOpen_setOfPred_eventually_nhds

/-- Constant along good parts of the base. -/
theorem Lq_const {S' : Set (FlagSphere (mp J).1.val)} (hS : IsOpen S) (hS' : IsOpen S') (hd : Disjoint S S')
    (hc : Γᶜ ⊆ S ∪ S') {t} {P : Set Triangle} (hP : IsPreconnected P) (hg : ∀ q ∈ P, Good red J Γ t q) {q q' : Triangle}
    (hq : q ∈ P) (hq' : q' ∈ P) (h1 : Lq red J S t q) : Lq red J S t q' := by
  rcases Lq_or hS hS' hd hc (hg q' hq') with h2 | h2
  · exact h2
  obtain ⟨q'', -, h3, h4⟩ := hP _ _ (Lq_open (S := S) t) (Lq_open (S := S') t)
    (fun x hx => Lq_or hS hS' hd hc (hg x hx)) ⟨q, hq, h1⟩ ⟨q', hq', h2⟩
  exact (Lq_not hd h3 h4).elim

/-- The inner points of the base. -/
def inr (red : Bool) : Set Triangle := {q | barycentric q (ap red) = 0 ∧ ∀ i ≠ ap red, 0 < barycentric q i}
theorem ctr_mem : ctr red ∈ inr red := ⟨by rw [ctr_bary, ite_eq_left rfl], fun i hi => by rw [ctr_bary, ite_eq_right hi]; norm_num⟩
theorem inr_pre : IsPreconnected (inr red) := by
  refine pre_conv fun x hx y hy a b ha hb hab z hz => ⟨?_, fun i hi => ?_⟩
  · rw [bary_lin _ x y hab hz, hx.1, hy.1]; ring
  · rw [bary_lin _ x y hab hz]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; have := hy.2 i hi; linarith
    · have := mul_pos ha (hx.2 i hi); have := mul_nonneg hb (hy.2 i hi).le; linarith
theorem inr_corner_pre (k : Fin 3) (hk : k ≠ ap red) : IsPreconnected (insert (triangleCorner k) (inr red)) := by
  refine inr_pre.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  rw [mem_closure_iff_frequently]
  refine freq_seg _ (ctr red) fun a b ha hb hab z hz => ⟨?_, fun i hi => ?_⟩
  · rw [bary_lin _ _ _ hab hz, bary_c, ite_eq_right hk, ctr_bary, ite_eq_left rfl]; ring
  · rw [bary_lin _ _ _ hab hz, ctr_bary, ite_eq_right hi]
    have := mul_nonneg ha.le (bary_nonneg (triangleCorner k) i); linarith

/-- What the disk shows on the base determines the label. -/
theorem lab_of_mem {S' : Set (FlagSphere (mp J).1.val)} (hS : IsOpen S) (hS' : IsOpen S') (hd : Disjoint S S')
    (hc : Γᶜ ⊆ S ∪ S') {t} (hg : ∀ q ∈ inr red, Good red J Γ t q) {q : Triangle} (hq : barycentric q (ap red) = 0)
    (hz : pt (mp J) t q ∈ S) : Lab red J S t := by
  have h1 : Lq red J S t q := by
    have : pt (mp J) t ⁻¹' S ∈ 𝓝 q := (hS.preimage (P84.inclusion_continuous (mp J).1.val t)).mem_nhds hz
    filter_upwards [this] with q' h _ using h
  have h2 : ∃ᶠ q' in 𝓝 q, q' ∈ inr red := by
    refine freq_seg _ (ctr red) fun a b ha hb hab z hz => ⟨?_, fun i hi => ?_⟩
    · rw [bary_lin _ _ _ hab hz, hq, ctr_bary, ite_eq_left rfl]; ring
    · rw [bary_lin _ _ _ hab hz, ctr_bary, ite_eq_right hi]
      have := mul_nonneg ha.le (bary_nonneg q i); linarith
  obtain ⟨q', h3, h4⟩ := (h2.and_eventually ((Lq_open (S := S) t).mem_nhds h1)).exists
  exact Lq_const hS hS' hd hc inr_pre hg h3 ctr_mem h4

/-- The label does not change at a good corner. -/
theorem lab_across {S' : Set (FlagSphere (mp J).1.val)} (hS : IsOpen S) (hS' : IsOpen S') (hd : Disjoint S S')
    (hc : Γᶜ ⊆ S ∪ S') {t} (k : Fin 3) (hk : k ≠ ap red) (hg : ∀ q ∈ inr red, Good red J Γ t q)
    (hg' : ∀ q ∈ inr red, Good red J Γ (across (mp J).1.val (th red k) t) q) (h1 : Good red J Γ t (triangleCorner k))
    (h2 : Good red J Γ (across (mp J).1.val (th red k) t) (triangleCorner k)) (hl : Lab red J S t) :
    Lab red J S (across (mp J).1.val (th red k) t) := by
  have g1 : ∀ q ∈ insert (triangleCorner k) (inr red), Good red J Γ t q := by rintro q (rfl | hq); exacts [h1, hg q hq]
  have g2 : ∀ q ∈ insert (triangleCorner k) (inr red), Good red J Γ (across (mp J).1.val (th red k) t) q := by
    rintro q (rfl | hq); exacts [h2, hg' q hq]
  have h3 := Lq_const hS hS' hd hc (inr_corner_pre k hk) g1 (.inr ctr_mem) (.inl rfl) hl
  refine Lq_const hS hS' hd hc (inr_corner_pre k hk) g2 (.inl rfl) (.inr ctr_mem) ?_
  refine (Lq_or hS hS' hd hc h2).resolve_right fun h4 => ?_
  have h5 : ∃ᶠ q' in 𝓝 (triangleCorner k), q' ∈ {q : Triangle | barycentric q (th red k) = 0 ∧ barycentric q (ap red) ≠ 0} := by
    refine freq_seg _ (triangleCorner (ap red)) fun a b ha hb hab z hz => ⟨?_, ?_⟩
    · rw [bary_lin _ _ _ hab hz, bary_c, bary_c, ite_eq_right (th_ne red hk).symm, ite_eq_right (th_ap red k).symm]; ring
    · rw [bary_lin _ _ _ hab hz, bary_c, bary_c, ite_eq_right hk, ite_eq_left rfl]
      simpa using hb.ne'
  obtain ⟨q, ⟨h6, h7⟩, h8, h9⟩ := (h5.and_eventually (h3.and h4)).exists
  have := h9 h7
  rw [glue_eq (mp J) t _ h6] at this
  exact disjoint_left.1 hd (h8 h7) this

end Label
end CriticalFK.P1494
