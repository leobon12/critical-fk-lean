import CriticalFK.P2146Marks
import CriticalFK.P2174

/-! P2146, part 6 (one good sample): **the other pieces stay away.** If all parts of our tiling which meet the open set O are in π, and π is completed to a tiling in any other way, then the new parts do not meet O either (`away`): whatever a new part would show in O,
a part of our tiling shows it too, so it is in π and does the same work twice. (`P1548.Tiles` does not say which completion is used.) -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2146
open P1548
open P598 (BornAt nodeAt kid below' core rest)
open P1996 (span)
open P2067 (Alive ringPath)
open P2082 (loop)
open P2148 (Fine tt kid_two prefix_kid arc_eq point)
open P2149 (Next Grown tm tm_at kid_ne Sign)

variable {r : Full} {V : S12.Address → K13.Visit} {A : Set S12.Address} {M M' : Marks} {a b d : S12.Address} {i : ℕ} {P Q : Part}

/-! ### Bulks -/

theorem bulk_body (h : (bulk r.1.1 P).Nonempty) : body r P = bulk r.1.1 P := by
  cases P <;> first | rfl | exact absurd h not_nonempty_empty

theorem bulk_core (h : P.home = some d) : bulk r.1.1 P ⊆ core .marks r.1.1 d := by
  cases P with
  | sweep a e f => cases h; rintro z ⟨s, t, -, -, hz⟩; exact span_core _ _ _ _ hz
  | rest a e => cases h; rintro z ⟨s, -, hz⟩; exact rest_core _ _ _ hz
  | _ => exact empty_subset _

theorem bulk_closed (h : Fine (tt r) V) (N : Net r.1.1 A M) (G : Grown r.1.1) (hP : All r.1.1 A M P) : IsClosed (bulk r.1.1 P) := by
  cases hP with
  | sweep a e f h1 h2 => rw [P2148.sweep_bulk h.tree (stop_at G N h2.1).1 (stop_at G N h2.2.1).1]; exact isClosed_closure
  | rest a e h1 h2 h3 => rw [P2148.rest_bulk h.tree (stop_at G N h2).1]; exact isClosed_closure
  | _ => exact isClosed_empty

theorem arc_body {e f : Cut} (h : ArcOf P b e f) : body r P = arc r b e.pos f.pos := by
  rcases h with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem sign_positive (h : Fine (tt r) V) (hs : Sign r.1.1 b true) : (V b).positive = true := by
  obtain ⟨c, h2, h3⟩ := hs
  obtain ⟨c', h4, h5⟩ := P2148.kid_positive h.good b
  cases Option.some.inj (h2.symm.trans h4)
  exact h5.symm.trans h3

theorem arc_positive (h : Fine (tt r) V) (N : Net r.1.1 A M) (hP : All r.1.1 A M P) {e f : Cut} (ho : ArcOf P b e f) : b ∈ A ∧ (V b).positive = true := by
  rcases arc_ring hP ho with rfl | ⟨a, i, rfl, h1, h2⟩
  · exact ⟨N.nil, h.good.tour.tour.blue.positive⟩
  · exact ⟨h1, sign_positive h h2⟩

/-- The place of the caller lies in every part which works then. -/
theorem works_point (h : Fine (tt r) V) {τ : ℝ≥0} (ha : Alive r.1.1 a τ) (hw : WorksAt r.1.1 P a τ) : point (tt r) V a τ ∈ bulk r.1.1 P := by
  have k : ∀ {s : ℝ≥0}, s < τ → point (tt r) V a τ ∈ span r.1.1 a s τ := fun hs => P1996.trunk_span a _ τ (P2148.point_trunk h hs ha hs.le le_rfl)
  cases P with
  | sweep b e f => obtain ⟨rfl, s, t, h1, h2, h3, h4⟩ := hw; exact ⟨s, t, h1, h2, P2148.span_mono le_rfl h4.le (k h3)⟩
  | rest b e =>
    obtain ⟨rfl, s, h1, h2⟩ := hw
    refine ⟨s, h1, closure_minimal (iUnion₂_subset fun i hi => ?_) isClosed_closure (k h2)⟩
    obtain ⟨l, σ, k1, k2, -⟩ := hi
    exact fun z hz => subset_closure (mem_iUnion₂.2 ⟨i, ⟨l, σ, k1, k2⟩, hz⟩)
  | _ => exact hw.elim

theorem works_home {v : I01.SurfaceInput} {τ : ℝ≥0} (h : WorksAt v P a τ) : P.home = some (below' a []) := by
  have e : below' a [] = a := by unfold below'; split_ifs with h <;> simp [h]
  rw [e]
  cases P with
  | sweep b e f => exact congrArg some h.1.symm
  | rest b e => exact congrArg some h.1.symm
  | _ => exact h.elim

/-- P works on a at the time τ, or on a caller above. -/
def Above (v : I01.SurfaceInput) (P : Part) (a : S12.Address) (τ : ℝ≥0) : Prop :=
  WorksAt v P a τ ∨ ∃ a₀ j l σ c, BornAt v a₀ j l σ ∧ WorksAt v P a₀ σ ∧ a = below' (kid a₀ j) c

/-- A birth without a cut happens in a part, with all what is behind it. -/
theorem in_part (h : Fine (tt r) V) (G : Grown r.1.1) (N : Net r.1.1 A M) {k : Fin 2} {τ : ℝ≥0} (hb : BornAt r.1.1 a i k τ) (hi : kid a i ∉ A) :
    ∃ P, All r.1.1 A M P ∧ Above r.1.1 P a τ ∧ core .marks r.1.1 (kid a i) ⊆ bulk r.1.1 P ∧ point (tt r) V a τ ∈ bulk r.1.1 P := by
  have t := (P2148.born_alive hb).2
  rcases first_shut N a with ha | ⟨a₀, j, c, h1, h2, h3⟩
  · obtain ⟨P, h1, h2⟩ := (all_busy G N ha hb).resolve_left hi
    exact ⟨P, h1, .inl h2, P2174.works_bulk hb h2, works_point h t h2⟩
  · obtain ⟨l, σ, hσ⟩ := G.born a₀ j
    obtain ⟨P, h4, h5⟩ := (all_busy G N h1 hσ).resolve_left h2
    have h6 : core .marks r.1.1 a ⊆ bulk r.1.1 P := by
      refine Subset.trans ?_ (P2174.works_bulk hσ h5)
      rw [h3]
      refine P1761.core_mono (kid_ne a₀ j).1 ?_
      unfold below'; rw [ite_eq_right (kid_ne a₀ j).1]; exact List.prefix_append _ _
    refine ⟨P, h4, .inr ⟨a₀, j, l, σ, c, hσ, h5, h3⟩, (P1855.core_kid _ _ _).trans h6, h6 ?_⟩
    exact P2082.trunk_core h.good a 0 τ (P2148.point_trunk h (P2148.born_alive hb).1 t zero_le le_rfl)

/-- What works above a part does not stand apart from it. -/
theorem clash {v : I01.SurfaceInput} (hA : Apart v P Q) {τ : ℝ≥0} (h1 : Above v P a τ) (h2 : Q.home = some a) (h3 : Happens v Q a τ) : False := by
  rcases h1 with h1 | ⟨a₀, j, l, σ, c, h4, h5, h6⟩
  · exact hA.1 _ _ h1 h3
  · exact hA.1 _ _ h5 (.inr (.inr ⟨j, l, a, c, h4, h2, h6⟩))

/-- Below a caller with a clock some part shows what is seen in O. -/
theorem below_part (G : Grown r.1.1) (N : Net r.1.1 A M) (hz : ∀ a, core .marks r.1.1 a ⊆ rest .marks r.1.1 a 0) {O : Set ST1.Sphere} (hO : IsOpen O) :
    ∀ b ∈ A, (core .marks r.1.1 b ∩ O).Nonempty → ∃ P, All r.1.1 A M P ∧ (bulk r.1.1 P ∩ O).Nonempty ∧ ∃ c, P.home = some (below' b c) := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ b ∈ A, b.length ≤ m := by
    obtain ⟨m, hm⟩ := (N.finA.image List.length).bddAbove
    exact ⟨m, fun b hb => hm (mem_image_of_mem _ hb)⟩
  suffices H : ∀ n, ∀ b ∈ A, m ≤ b.length + n → (core .marks r.1.1 b ∩ O).Nonempty → ∃ P, All r.1.1 A M P ∧ (bulk r.1.1 P ∩ O).Nonempty ∧ ∃ c, P.home = some (below' b c) from
    fun b hb => H m b hb (Nat.le_add_left _ _)
  intro n
  induction n with
  | zero =>
    rintro b hb hn ⟨z, z1, z2⟩
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 (hz b z1) O hO z2
    obtain ⟨j, ⟨l, σ, hσ, -⟩, w3⟩ := mem_iUnion₂.1 w2
    have hj : kid b j ∉ A := fun k => by
      have := hm _ k
      have h2 : (kid b j).length = b.length + 1 := by
        unfold kid below'; split_ifs with h <;> simp [h]
      omega
    obtain ⟨P, h1, h2⟩ := (all_busy G N hb hσ).resolve_left hj
    exact ⟨P, h1, ⟨w, P2174.works_bulk hσ h2 w3, w1⟩, [], works_home h2⟩
  | succ n ih =>
    rintro b hb hn ⟨z, z1, z2⟩
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 (hz b z1) O hO z2
    obtain ⟨j, ⟨l, σ, hσ, -⟩, w3⟩ := mem_iUnion₂.1 w2
    rcases all_busy G N hb hσ with hj | ⟨P, h1, h2⟩
    · have h2 : (kid b j).length = b.length + 1 := by
        unfold kid below'; split_ifs with h <;> simp [h]
      obtain ⟨P, p1, p2, c, p3⟩ := ih _ hj (by omega) ⟨w, w3, w1⟩
      refine ⟨P, p1, p2, j :: c, p3.trans (congrArg some ?_)⟩
      unfold kid below'; split_ifs with h <;> simp_all
    · exact ⟨P, h1, ⟨w, P2174.works_bulk hσ h2 w3, w1⟩, [], works_home h2⟩

/-- **The other pieces stay away from O.** -/
theorem away (h : Fine (tt r) V) (G : Grown r.1.1) (N : Net r.1.1 A M) (hz : ∀ a, core .marks r.1.1 a ⊆ rest .marks r.1.1 a 0) {O : Set ST1.Sphere} (hO : IsOpen O) {π ρ : List Part} (hπ : ∀ P, All r.1.1 A M P → (body r P ∩ O).Nonempty → P ∈ π)
    (hT : Tiling r π ρ) : ∀ Q ∈ ρ, Disjoint (body r Q) O := by
  intro Q hQ
  have hap : ∀ P ∈ π, Apart r.1.1 P Q := fun P hP => (List.pairwise_append.1 hT.apart).2.2 P hP Q hQ
  have inπ : ∀ {P}, All r.1.1 A M P → (bulk r.1.1 P ∩ O).Nonempty → P ∈ π := fun {P} hP hn => hπ P hP (by rw [bulk_body hn.left]; exact hn)
  have hpr := hT.proper Q hQ
  -- a birth in Q which is seen in O
  have work : ∀ {a j l σ}, Q.home = some a → BornAt r.1.1 a j l σ → WorksAt r.1.1 Q a σ → ¬ (core .marks r.1.1 (kid a j) ∩ O).Nonempty := fun {a j l σ} hh hσ hw hn => by
    by_cases hj : kid a j ∈ A
    · obtain ⟨P, p1, p2, c, p3⟩ := below_part G N hz hO _ hj hn
      exact (hap P (inπ p1 p2)).2.1 _ _ hw (.inr (.inr ⟨j, l, _, c, hσ, p3, rfl⟩))
    · obtain ⟨P, p1, p2, p3, -⟩ := in_part h G N hσ hj
      exact clash (hap P (inπ p1 (hn.mono (inter_subset_inter_left _ p3)))) p2 hh (.inl hw)
  -- an arc which is seen in O
  have ring : ∀ {b e f}, ArcOf Q b e f → CutsOk e f → (V b).positive = true → (b ∉ A → ∃ a i k τ, b = kid a i ∧ BornAt r.1.1 a i k τ ∧ Q.home = some a ∧ Happens r.1.1 Q a τ) →
      (b ∈ A → b = [] ∨ ∃ a i, b = kid a i ∧ b ∈ A ∧ Sign r.1.1 b true) → Disjoint (body r Q) O := fun {b e f} ho ok hpos hout hin => by
    rw [arc_body ho, arc_eq h.good]
    refine disjoint_left.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩ hφO
    -- a place inside of the arc
    obtain ⟨ψ, ψ1, ψ2⟩ : ∃ ψ ∈ Ioo e.pos f.pos, ringPath r.1.1 r.2 V b ψ ∈ O := by
      rw [← closure_Ioo ok.2.2.ne] at hφ
      obtain ⟨ψ, h1, h2⟩ := mem_closure_iff.1 hφ _ (hO.preimage (P2148.ring_cont h.good hpos)) hφO
      exact ⟨ψ, h2, h1⟩
    by_cases hb : b ∈ A
    · have c1 := P2148.cut_mem ok.1
      have c2 := P2148.cut_mem ok.2.1
      obtain ⟨P, p1, e', f', p2, p3, p4⟩ := all_ring N (hin hb) (φ := ψ) ⟨c1.1.trans ψ1.1.le, ψ1.2.le.trans c2.2⟩
      have hP : P ∈ π := hπ P p1 (by rw [arc_body p2, arc_eq h.good]; exact ⟨_, mem_image_of_mem _ ⟨p3, p4⟩, ψ2⟩)
      rcases (hap P hP).2.2.2 _ _ _ _ _ p2 ho with k | k
      · linarith [ψ1.1]
      · linarith [ψ1.2]
    · obtain ⟨a, i, k, τ, rfl, q1, q2, q3⟩ := hout hb
      obtain ⟨P, p1, p2, p3, -⟩ := in_part h G N q1 hb
      have hy : ringPath r.1.1 r.2 V (kid a i) ψ ∈ core .marks r.1.1 (kid a i) := P2148.loop_core h.good hpos (P2082.ring_mem h.good hpos ψ)
      exact clash (hap P (inπ p1 ⟨_, p3 hy, ψ2⟩)) p2 q2 q3
  cases Q with
  | sweep a e f =>
    refine disjoint_left.2 ?_
    rintro z ⟨s, t, h1, h2, h3⟩ hzO
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h3 O hO hzO
    obtain ⟨j, ⟨l, σ, hσ, k1, k2⟩, w3⟩ := mem_iUnion₂.1 w2
    exact work rfl hσ ⟨rfl, s, t, h1, h2, k1, k2⟩ ⟨w, w3, w1⟩
  | rest a e =>
    refine disjoint_left.2 ?_
    rintro z ⟨s, h1, h3⟩ hzO
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h3 O hO hzO
    obtain ⟨j, ⟨l, σ, hσ, k1⟩, w3⟩ := mem_iUnion₂.1 w2
    exact work rfl hσ ⟨rfl, s, h1, k1⟩ ⟨w, w3, w1⟩
  | bridge a i =>
    obtain ⟨k, τ, c, hb, c1, c2⟩ := hpr
    obtain ⟨t0, t1⟩ := P2148.born_alive hb
    have hB : body r (.bridge a i) = {point (tt r) V a τ} := (P2148.bridge_body h.tree hb).trans (P2148.turn_point h t0 t1)
    rw [hB, disjoint_singleton_left]
    intro hy
    by_cases hi : kid a i ∈ A
    · have hP := hπ _ (.bridge a i hi ⟨c, c1, c2⟩) (by rw [hB]; exact ⟨_, rfl, hy⟩)
      exact (hap _ hP).2.2.1 a i rfl rfl
    · obtain ⟨P, p1, p2, -, p4⟩ := in_part h G N hb hi
      exact clash (hap P (inπ p1 ⟨_, p4, hy⟩)) p2 rfl (.inr (.inl ⟨i, k, hb, .inl rfl⟩))
  | slice a i e f =>
    obtain ⟨⟨k, τ, c, hb, c1, c2⟩, ok⟩ := hpr
    exact ring (.inl ⟨a, i, rfl, rfl⟩) ok (sign_positive h ⟨c, c1, c2⟩) (fun _ => ⟨a, i, k, τ, rfl, hb, rfl, .inr (.inl ⟨i, k, hb, .inr ⟨e, f, rfl⟩⟩)⟩) fun hA => .inr ⟨a, i, rfl, hA, c, c1, c2⟩
  | central e f => exact ring (.inr ⟨rfl, rfl⟩) hpr h.good.tour.tour.blue.positive (fun k => absurd N.nil k) fun _ => .inl rfl

end CriticalFK.P2146
