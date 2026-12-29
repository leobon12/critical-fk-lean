import CriticalFK.P1486Flag

/-! P1486: from the disk to the sphere. The ring of a joined disk is pushed radially onto the rim. So the points of
the ring over the separating set, with the set itself, separate the sphere. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486
open ST1 S03 I01 P490 P1742

/-! ### The radial map of one triangle -/

/-- The corner of the ring flags at the cap point. -/
def ap (red : Bool) : Fin 3 := cr (!red)

theorem bary_sum (p : Triangle) : barycentric p 0 + barycentric p 1 + barycentric p 2 = 1 := by
  rw [b0, b1, b2]; ring
theorem bary_nonneg (p : Triangle) (m : Fin 3) : 0 ≤ barycentric p m := by
  obtain ⟨h1, h2, h3⟩ := p.2
  fin_cases m
  · change 0 ≤ 1 - p.val.1 - p.val.2; linarith
  · exact h1
  · exact h2

def prv (red : Bool) (p : Triangle) : ℝ × ℝ :=
  if red then (p.val.1 / (p.val.1 + p.val.2), p.val.2 / (p.val.1 + p.val.2)) else (p.val.1 / (1 - p.val.2), 0)

theorem prv_mem {red : Bool} {p : Triangle} (h : barycentric p (ap red) ≠ 1) : prv red p ∈ triangleSet := by
  obtain ⟨h1, h2, h3⟩ := p.2
  cases red
  · have h : p.val.2 ≠ 1 := h
    have h4 : 0 < 1 - p.val.2 := by
      rcases lt_or_eq_of_le (show p.val.2 ≤ 1 by linarith) with h5 | h5
      · linarith
      · exact absurd h5 h
    simp only [prv, Bool.false_eq_true, ite_false]
    refine ⟨div_nonneg h1 h4.le, le_rfl, ?_⟩
    simp only [add_zero]; rw [div_le_one h4]; linarith
  · have h : 1 - p.val.1 - p.val.2 ≠ 1 := h
    have h4 : 0 < p.val.1 + p.val.2 := lt_of_le_of_ne (add_nonneg h1 h2) fun h5 => h (by linarith)
    simp only [prv, ite_true]
    exact ⟨div_nonneg h1 h4.le, div_nonneg h2 h4.le, by simp only; rw [← add_div, div_self h4.ne']⟩

/-- The radial map from the apex to the opposite side. -/
def pr (red : Bool) (p : Triangle) : Triangle :=
  if h : barycentric p (ap red) ≠ 1 then ⟨prv red p, prv_mem h⟩ else p

theorem pr_ap {red : Bool} {p : Triangle} (h : barycentric p (ap red) ≠ 1) : barycentric (pr red p) (ap red) = 0 := by
  unfold pr; rw [dite_eq_left h]
  cases red
  · simp [ap, cr, prv, barycentric]
  · have h : 1 - p.val.1 - p.val.2 ≠ 1 := h
    have h4 : p.val.1 + p.val.2 ≠ 0 := fun h5 => h (by linarith)
    change 1 - p.val.1 / (p.val.1 + p.val.2) - p.val.2 / (p.val.1 + p.val.2) = 0
    field_simp; ring

theorem pr_zero {red : Bool} {p : Triangle} (h : barycentric p (ap red) ≠ 1) {i : Fin 3} (hi : i ≠ ap red) :
    barycentric (pr red p) i = 0 ↔ barycentric p i = 0 := by
  unfold pr; rw [dite_eq_left h]
  cases red
  · have h : p.val.2 ≠ 1 := h
    have h4 : 1 - p.val.2 ≠ 0 := fun h5 => h (by linarith)
    fin_cases i
    · change 1 - p.val.1 / (1 - p.val.2) - 0 = 0 ↔ 1 - p.val.1 - p.val.2 = 0
      constructor <;> intro h5
      · field_simp at h5; linarith
      · field_simp; linarith
    · change p.val.1 / (1 - p.val.2) = 0 ↔ p.val.1 = 0
      simp [h4]
    · exact (hi rfl).elim
  · have h : 1 - p.val.1 - p.val.2 ≠ 1 := h
    have h4 : p.val.1 + p.val.2 ≠ 0 := fun h5 => h (by linarith)
    fin_cases i
    · exact (hi rfl).elim
    · change p.val.1 / (p.val.1 + p.val.2) = 0 ↔ p.val.1 = 0
      simp [h4]
    · change p.val.2 / (p.val.1 + p.val.2) = 0 ↔ p.val.2 = 0
      simp [h4]

theorem pr_id {red : Bool} {p : Triangle} (h : barycentric p (ap red) = 0) : pr red p = p := by
  unfold pr; rw [dite_eq_left (by rw [h]; exact zero_ne_one)]
  refine Subtype.ext ?_
  cases red
  · have h : p.val.2 = 0 := h
    refine Prod.ext ?_ ?_ <;> simp [prv, h]
  · have h : 1 - p.val.1 - p.val.2 = 0 := h
    have h4 : p.val.1 + p.val.2 = 1 := by linarith
    simp [prv, h4]

theorem pr_cont (red : Bool) : ContinuousOn (pr red) {p | barycentric p (ap red) ≠ 1} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have : ContinuousOn (prv red) {p | barycentric p (ap red) ≠ 1} := by
    cases red
    · have e : prv false = fun p : Triangle => (p.val.1 / (1 - p.val.2), 0) := by funext p; simp [prv]
      rw [e]
      refine ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_) continuousOn_const
      have hp : p.val.2 ≠ 1 := hp
      exact fun h5 => hp (by linarith)
    · have e : prv true = fun p : Triangle => (p.val.1 / (p.val.1 + p.val.2), p.val.2 / (p.val.1 + p.val.2)) := by
        funext p; simp [prv]
      rw [e]
      have h0 : ∀ p ∈ {p : Triangle | barycentric p (ap true) ≠ 1}, p.val.1 + p.val.2 ≠ 0 := by
        intro p hp h5
        have hp : 1 - p.val.1 - p.val.2 ≠ 1 := hp
        exact hp (by linarith)
      exact ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) h0)
        (ContinuousOn.div (by fun_prop) (by fun_prop) h0)
  refine this.congr fun p hp => ?_
  have hp : barycentric p (ap red) ≠ 1 := hp
  simp only [comp_apply, pr]; rw [dite_eq_left hp]

theorem ap_corner {red : Bool} {p : Triangle} (h : barycentric p (ap red) = 1) : p = triangleCorner (ap red) := by
  have h1 := bary_nonneg p
  have h2 := bary_sum p
  have := h1 0; have := h1 1; have := h1 2
  cases red
  · have h : barycentric p 2 = 1 := h
    exact eq_c2 (by change barycentric p 1 = 0; linarith) h
  · have h : barycentric p 0 = 1 := h
    exact eq_c0 (by change barycentric p 1 = 0; linarith) (by change barycentric p 2 = 0; linarith)

/-! ### Components read in a triangle -/

theorem triangle_ball (p : Triangle) (ε : ℝ) : IsPreconnected (Metric.ball p ε) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have : Subtype.val '' Metric.ball p ε = Metric.ball p.val ε ∩ triangleSet := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨hq, q.2⟩
    · rintro ⟨hq, hx⟩; exact ⟨⟨x, hx⟩, hq, rfl⟩
  rw [this]
  exact ((convex_ball _ _).inter triangle_convex).isPreconnected

theorem comp_open {X : Type*} [TopologicalSpace X] {A : Set X} {f : Triangle → X} {U : Set Triangle}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hUA : MapsTo f U A) (x : X) :
    IsOpen {p | p ∈ U ∧ f p ∈ connectedComponentIn A x} ∧
      IsOpen {p | p ∈ U ∧ f p ∈ A ∧ f p ∉ connectedComponentIn A x} := by
  have key : ∀ p ∈ U, ∃ ε > 0, ∀ q ∈ Metric.ball p ε, q ∈ U ∧ f q ∈ connectedComponentIn A (f p) := by
    intro p hp
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU p hp
    refine ⟨ε, hε, fun q hq => ⟨hb hq, ?_⟩⟩
    exact ((triangle_ball p ε).image f (hf.mono hb)).subset_connectedComponentIn
      (mem_image_of_mem f (Metric.mem_ball_self hε)) (by rintro _ ⟨q, hq, rfl⟩; exact hUA (hb hq)) (mem_image_of_mem f hq)
  constructor <;> rw [Metric.isOpen_iff]
  · rintro p ⟨hp, hp'⟩
    obtain ⟨ε, hε, hb⟩ := key p hp
    refine ⟨ε, hε, fun q hq => ⟨(hb q hq).1, ?_⟩⟩
    rw [connectedComponentIn_eq hp']; exact (hb q hq).2
  · rintro p ⟨hp, hpA, hp'⟩
    obtain ⟨ε, hε, hb⟩ := key p hp
    refine ⟨ε, hε, fun q hq => ⟨(hb q hq).1, hUA (hb q hq).1, fun hq' => hp' ?_⟩⟩
    have := connectedComponentIn_eq (hb q hq).2
    rw [connectedComponentIn_eq hq', ← this]
    exact mem_connectedComponentIn hpA

/-! ### Ring and disk -/

section Ring
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D} (h : Coloured.ExactAt red J)
include h

abbrev K (red : Bool) (J : JoinedDisk p D) : Set (FlagSphere (mp J).1.val) := (Coloured.interiorAt red J).cell

theorem ring_occ {t} (ht : RingFlag J t) : t.1.1 ∈ (mp J).2 ↔ red = false := by
  have h1 := P1257.Initial.ring_bit (D := ⟨p, D⟩) h ht
  have h2 := first_iff (mp J) t
  cases red <;> cases hb : t.2 <;> simp_all

theorem ring_seam_eq {t} (ht : RingFlag J t) {i : Fin 3} (h1 : i ≠ 1) (h2 : i ≠ ap red) :
    seam (mp J) t = across (mp J).1.val i t := by
  have h3 := ring_occ h ht
  unfold seam
  cases red
  · rw [ite_eq_left (h3.2 rfl)]
    fin_cases i
    · rfl
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
  · rw [ite_eq_right (by simpa using h3)]
    fin_cases i
    · exact (h2 rfl).elim
    · exact (h1 rfl).elim
    · rfl

theorem ring_across {t} {i : Fin 3} (hi : i ≠ ap red) : RingFlag J (across (mp J).1.val i t) ↔ RingFlag J t := by
  have key : ∀ t, RingFlag J t → RingFlag J (across (mp J).1.val i t) := by
    intro t ht
    by_cases h1 : i = 1
    · subst h1; exact ring_one h ht
    · rw [← ring_seam_eq h ht h1 hi]; exact (ring_seam_iff h t).2 ht
  exact ⟨fun h1 => by have := key _ h1; rwa [P70.across_involutive] at this, key t⟩

/-- Closed flags of the disk. -/
theorem flag_mem {t} (ht : ¬ RingFlag J t) : t ∈ (Coloured.interiorAt red J).flags := by
  obtain ⟨a, ha⟩ := (disk_or_ring h t).resolve_right ht
  refine ⟨a, fun i _ hb => ?_, t, ha, rfl⟩
  obtain ⟨q, hq, -⟩ := (geo h).colour i a hb
  exact absurd (ha.symm.trans hq) (by simp)

theorem flag_cell {t} (ht : ¬ RingFlag J t) (q : Triangle) : pt (mp J) t q ∈ K red J :=
  .inl (.inl (mem_iUnion₂.2 ⟨t, flag_mem h ht, q, rfl⟩))

/-- The side of a ring triangle on the rim is a side of the disk. -/
theorem ring_base {t} (ht : RingFlag J t) : ∃ a, ∀ q, barycentric q (ap red) = 0 →
    pt (mp J) t q ∈ tutteSideTrace (mp J) ((Coloured.interiorAt red J).dart a) ∧
      pt (mp J) (seam (mp J) t) q ∈ tutteSideTrace (mp J) ((Coloured.interiorAt red J).dart a) := by
  obtain ⟨a, ha⟩ := base_in h (triangleOf (mp J) t)
  refine ⟨a, fun q hq => ?_⟩
  change _ ∈ tutteSideTrace (mp J) (inn J a) ∧ _ ∈ tutteSideTrace (mp J) (inn J a)
  rw [ha]
  have hi : (if t.1.1 ∈ (mp J).2 then (2 : Fin 3) else 0) = ap red := by
    have := ring_occ h ht
    cases red
    · rw [ite_eq_left (this.2 rfl)]; rfl
    · rw [ite_eq_right (by simpa using this)]; rfl
  by_cases hf : P70.firstFlag (mp J) t
  · have h1 := P70.triangleFlag_of_first (mp J) t hf
    simp only [tutteSideTrace, h1, hi]
    exact ⟨.inl ⟨q, hq, rfl⟩, .inr ⟨q, hq, rfl⟩⟩
  · have h1 := P70.triangleFlag_of_second (mp J) t hf
    simp only [tutteSideTrace, h1, P70.seam_edge, hi]
    exact ⟨.inr ⟨q, hq, by rw [P70.seam_involutive]⟩, .inl ⟨q, hq, rfl⟩⟩

omit h in
theorem side_cell (a) : tutteSideTrace (mp J) ((Coloured.interiorAt red J).dart a) ⊆ K red J :=
  fun _ hz => .inl (.inr (mem_iUnion.2 ⟨a, hz⟩))

theorem base_cell {t} (ht : RingFlag J t) {q : Triangle} (hq : barycentric q (ap red) = 0) :
    pt (mp J) t q ∈ K red J := by
  obtain ⟨a, ha⟩ := ring_base h ht
  exact side_cell a (ha q hq).1

/-- The radial map in a flag. -/
def rad (_ : Coloured.ExactAt red J) (t : Flag (ST4.size J.index)) (q : Triangle) : Triangle :=
  if RingFlag J t then pr red q else q

theorem rad_cell {t} {q : Triangle} (hq : RingFlag J t → barycentric q (ap red) ≠ 1) :
    pt (mp J) t (rad h t q) ∈ K red J := by
  unfold rad; split_ifs with ht
  · exact base_cell h ht (pr_ap (hq ht))
  · exact flag_cell h ht q

theorem cell_rad {t} {q : Triangle} (hz : pt (mp J) t q ∈ K red J) :
    (RingFlag J t → barycentric q (ap red) = 0) ∧ rad h t q = q := by
  have h1 : RingFlag J t → barycentric q (ap red) = 0 := fun ht => by
    by_contra hq; exact cell_ne_cap h hz hq ht
  refine ⟨h1, ?_⟩
  unfold rad; split_ifs with ht
  · exact pr_id (h1 ht)
  · rfl

theorem rad_glue {t} {i : Fin 3} {q : Triangle} (hi : barycentric q i = 0)
    (hq : RingFlag J t → barycentric q (ap red) ≠ 1) :
    (RingFlag J (across (mp J).1.val i t) → barycentric q (ap red) ≠ 1) ∧
      pt (mp J) (across (mp J).1.val i t) (rad h (across (mp J).1.val i t) q) = pt (mp J) t (rad h t q) := by
  by_cases h1 : i = ap red
  · subst h1
    have h2 : ∀ u, rad h u q = q := fun u => by unfold rad; split_ifs; exacts [pr_id hi, rfl]
    rw [h2, h2]
    exact ⟨fun _ => by rw [hi]; exact zero_ne_one, glue_eq (mp J) t _ hi⟩
  · have h2 := ring_across h (t := t) h1
    refine ⟨fun h3 => hq (h2.1 h3), ?_⟩
    have h3 : rad h (across (mp J).1.val i t) q = rad h t q := by unfold rad; simp only [h2]
    rw [h3]
    refine glue_eq (mp J) t i ?_
    unfold rad; split_ifs with ht
    · exact (pr_zero (hq ht) h1).2 hi
    · exact hi

/-- **The cone over a separating set separates the sphere.** Whole triangles over sides in the set may be left out. -/
theorem cone_sep {Z W : Set (FlagSphere (mp J).1.val)} (hZ : IsClosed Z) {x y} (hx : x ∈ K red J \ Z)
    (hy : y ∈ K red J \ Z) (hxy : y ∉ connectedComponentIn (K red J \ Z) x) (hZW : Z ⊆ W) (hcap : cap J ∈ W)
    (hring : ∀ t q, RingFlag J t → barycentric q (ap red) ≠ 1 → pt (mp J) t (pr red q) ∈ Z →
      (barycentric q 1 = 0 ∨ barycentric q (ap red) = 0 ∨
        ¬ ∀ r, barycentric r (ap red) = 0 → pt (mp J) t r ∈ Z ∧ pt (mp J) (seam (mp J) t) r ∈ Z) →
      pt (mp J) t q ∈ W) : ¬ Off W x y := by
  set A := connectedComponentIn (K red J \ Z) x with hA
  let U : Flag (ST4.size J.index) → Set Triangle := fun t => {q | (RingFlag J t → barycentric q (ap red) ≠ 1) ∧
    pt (mp J) t (rad h t q) ∉ Z}
  have hcont : ∀ t, ContinuousOn (fun q => pt (mp J) t (rad h t q)) {q | RingFlag J t → barycentric q (ap red) ≠ 1} := by
    intro t
    refine (P84.inclusion_continuous (mp J).1.val t).comp_continuousOn ?_
    unfold rad
    by_cases ht : RingFlag J t
    · simp only [ht, ite_true, true_imp_iff]; exact pr_cont red
    · simp only [ht, ite_false]; exact continuousOn_id
  have hU0 : ∀ t, IsOpen {q : Triangle | RingFlag J t → barycentric q (ap red) ≠ 1} := by
    intro t
    by_cases ht : RingFlag J t
    · simp only [ht, true_imp_iff]; exact isOpen_ne_fun (bary_cont _) continuous_const
    · simp only [ht, false_imp_iff, ofPred_true]; exact isOpen_univ
  have hU : ∀ t, IsOpen (U t) := fun t => (hcont t).isOpen_inter_preimage (hU0 t) hZ.isOpen_compl
  have hmaps : ∀ t, MapsTo (fun q => pt (mp J) t (rad h t q)) (U t) (K red J \ Z) := fun t q hq =>
    ⟨rad_cell h hq.1, hq.2⟩
  have hop := fun t => comp_open (hU t) ((hcont t).mono fun q hq => hq.1) (hmaps t) x
  obtain ⟨R1, h1, h1'⟩ := P84.region_exists (mp J) (fun z => z.2 ∈ U z.1 ∧ pt (mp J) z.1 (rad h z.1 z.2) ∈ A)
    (fun t q i hi hq => by
      obtain ⟨h2, h3⟩ := rad_glue h hi hq.1.1
      exact ⟨⟨h2, by rw [h3]; exact hq.1.2⟩, by rw [h3]; exact hq.2⟩) (fun t => (hop t).1)
  obtain ⟨R2, h2, h2'⟩ := P84.region_exists (mp J) (fun z => z.2 ∈ U z.1 ∧ pt (mp J) z.1 (rad h z.1 z.2) ∈ K red J \ Z ∧
      pt (mp J) z.1 (rad h z.1 z.2) ∉ A)
    (fun t q i hi hq => by
      obtain ⟨h2, h3⟩ := rad_glue h hi hq.1.1
      exact ⟨⟨h2, by rw [h3]; exact hq.1.2⟩, by rw [h3]; exact hq.2⟩) (fun t => (hop t).2)
  obtain ⟨R3, h3, h3'⟩ := P84.region_exists (mp J) (fun z => RingFlag J z.1 ∧ barycentric z.2 1 ≠ 0 ∧
      barycentric z.2 (ap red) ≠ 0 ∧ ∀ r, barycentric r (ap red) = 0 → pt (mp J) z.1 r ∈ Z ∧
        pt (mp J) (seam (mp J) z.1) r ∈ Z)
    (fun t q i hi hq => by
      obtain ⟨g1, g2, g3, g4⟩ := hq
      have i1 : i ≠ 1 := fun e => g2 (e ▸ hi)
      have i2 : i ≠ ap red := fun e => g3 (e ▸ hi)
      refine ⟨(ring_across h i2).2 g1, g2, g3, fun r hr => ?_⟩
      rw [← ring_seam_eq h g1 i1 i2, P70.seam_involutive]
      exact (g4 r hr).symm)
    (fun t => by
      by_cases ht : RingFlag J t ∧ ∀ r, barycentric r (ap red) = 0 → pt (mp J) t r ∈ Z ∧ pt (mp J) (seam (mp J) t) r ∈ Z
      · have : {q : Triangle | RingFlag J t ∧ barycentric q 1 ≠ 0 ∧ barycentric q (ap red) ≠ 0 ∧
          ∀ r, barycentric r (ap red) = 0 → pt (mp J) t r ∈ Z ∧ pt (mp J) (seam (mp J) t) r ∈ Z} =
            {q | barycentric q 1 ≠ 0} ∩ {q | barycentric q (ap red) ≠ 0} := by
          ext q; exact ⟨fun hq => ⟨hq.2.1, hq.2.2.1⟩, fun hq => ⟨ht.1, hq.1, hq.2, ht.2⟩⟩
        change IsOpen {q : Triangle | _}
        rw [this]
        exact (isOpen_ne_fun (bary_cont _) continuous_const).inter (isOpen_ne_fun (bary_cont _) continuous_const)
      · convert isOpen_empty (X := Triangle)
        ext q; exact iff_of_false (fun hq => ht ⟨hq.1, hq.2.2.2⟩) (fun hq => hq))
  have hdis : Disjoint R1 (R2 ∪ R3) := by
    rw [disjoint_left]
    intro z
    induction z using Quotient.inductionOn with | _ z =>
    intro g1 g2
    have g1 := (h1' z.1 z.2).1 g1
    rcases g2 with g2 | g2
    · exact ((h2' z.1 z.2).1 g2).2.2 g1.2
    · obtain ⟨g3, -, -, g4⟩ := (h3' z.1 z.2).1 g2
      refine g1.1.2 ?_
      have : rad h z.1 z.2 = pr red z.2 := by unfold rad; rw [ite_eq_left g3]
      simp only [this]
      exact (g4 _ (pr_ap (g1.1.1 g3))).1
  have hcov : Wᶜ ⊆ R1 ∪ (R2 ∪ R3) := by
    intro z hz
    induction z using Quotient.inductionOn with | _ z =>
    obtain ⟨t, q⟩ := z
    by_contra hn
    apply hz
    change pt (mp J) t q ∈ W
    have n1 : ¬ _ := fun e => hn (.inl ((h1' t q).2 e))
    have n2 : ¬ _ := fun e => hn (.inr (.inl ((h2' t q).2 e)))
    have n3 : ¬ _ := fun e => hn (.inr (.inr ((h3' t q).2 e)))
    by_cases ht : RingFlag J t
    · by_cases hq : barycentric q (ap red) = 1
      · rw [ap_corner hq]
        exact (show pt (mp J) t (triangleCorner (ap red)) = cap J from ring_cap h ht) ▸ hcap
      · have e : rad h t q = pr red q := by unfold rad; rw [ite_eq_left ht]
        have hm : pt (mp J) t (pr red q) ∈ Z := by
          by_contra hm
          have hqU : q ∈ U t := ⟨fun _ => hq, by rw [e]; exact hm⟩
          by_cases hA' : pt (mp J) t (rad h t q) ∈ A
          · exact n1 ⟨hqU, hA'⟩
          · exact n2 ⟨hqU, hmaps t hqU, hA'⟩
        refine hring t q ht hq hm ?_
        by_contra hc
        push Not at hc
        exact n3 ⟨ht, hc⟩
    · have e : rad h t q = q := by unfold rad; rw [ite_eq_right ht]
      by_contra hm
      have hm : pt (mp J) t q ∉ Z := fun g => hm (hZW g)
      have hqU : q ∈ U t := ⟨fun g => (ht g).elim, by rw [e]; exact hm⟩
      by_cases hA' : pt (mp J) t (rad h t q) ∈ A
      · exact n1 ⟨hqU, hA'⟩
      · exact n2 ⟨hqU, hmaps t hqU, hA'⟩
  have hread : ∀ z ∈ K red J \ Z, z ∈ R1 → z ∈ A := by
    intro z hz g
    induction z using Quotient.inductionOn with | _ z =>
    have g := (h1' z.1 z.2).1 g
    have e := (cell_rad h (t := z.1) (q := z.2) hz.1).2
    simp only [e] at g
    exact g.2
  intro hoff
  obtain ⟨E, e1, e2, e3, e4⟩ := off_iff.1 hoff
  have hxA : x ∈ A := mem_connectedComponentIn hx
  have hxR : x ∈ R1 := by
    revert hx hxA
    generalize A = A' at h1'
    intro hx hxA
    induction x using Quotient.inductionOn with | _ z =>
    refine (h1' z.1 z.2).2 ?_
    obtain ⟨g1, g2⟩ := cell_rad h (t := z.1) (q := z.2) hx.1
    refine ⟨⟨fun hr => by rw [g1 hr]; exact zero_ne_one, ?_⟩, ?_⟩
    · rw [g2]; exact hx.2
    · simp only [g2]; exact hxA
  exact hxy (hread y hy (e1.subset_left_of_subset_union h1 (h2.union h3) hdis
    (fun z hz => hcov fun hz' => disjoint_left.1 e4 hz hz') ⟨x, e2, hxR⟩ e3))

end Ring
end CriticalFK.P1486
