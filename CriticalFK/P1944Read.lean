import CriticalFK.P1944Tree

/-! P1944: disks which read a domain: the domain is the image of the open disk; constants; the way from a birth down to its fresh children, from
the one-step statement `ChartStep`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1944
open P1854
open S10 (heightGap)
open S11 (QuantumChart)

variable {S : Scene} {τ : Tapes} {A : Adr} {D D' : Window} {m m' : ℝ} {T : Fld D}

/-- The part of the plane which the disk at A covers. -/
def region (S : Scene) (τ : Tapes) (A : Adr) : Set ℂ := pt ⁻¹' (emb S τ A '' Metric.ball 0 1)

/-- **One step down**: the piece number i of a disk which reads (D,m,T) reads its own domain, with the constant of the piece. -/
def ChartStep : Prop := ∀ (S : Scene) (τ : Tapes) (A : Adr) (D : Window) (m : ℝ) (T : Fld D) (i : ℕ) (c : S05.PinchDisk S05.D),
  StepFacts (smpAt S τ A) → Read S τ A D m T → piece (smpAt S τ A) i = some c →
    ∃ D' : Window, points D' = region S τ (A.1,A.2 ++ [i]) ∧ D' ≤ D ∧
      Read S τ (A.1,A.2 ++ [i]) D' (m + S44.cutConst 0 c / heightGap) (restrictField D' T)

/-! ### The chart -/

theorem embed_of_inj (hi : InjOn (chartAt S τ A).embed (Metric.closedBall 0 1)) {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) 1) :
    (chartAt S τ A).embed x = emb S τ A x := by
  by_cases hc : Continuous fun z : S07.ClosedDisk => emb S τ A z
  · have h1 : (chartAt S τ A).chart = ⟨fun z : S07.ClosedDisk => emb S τ A z,hc⟩ := dite_eq_left hc
    unfold S11.QuantumChart.embed
    rw [h1]
    show emb S τ A (S11.closedRetraction x) = _
    rw [S11.closedRetraction_of_mem ⟨x,hx⟩]
  · exfalso
    have h1 : (chartAt S τ A).chart = ContinuousMap.const _ pole := dite_eq_right hc
    have h2 : ∀ w, (chartAt S τ A).embed w = pole := fun w => by unfold S11.QuantumChart.embed; rw [h1]; rfl
    have h3 := hi (Metric.mem_closedBall_self zero_le_one) (P1863.circle_closed P1853.one_mem) ((h2 0).trans (h2 1).symm)
    exact zero_ne_one h3

theorem fits_inj {q : QuantumChart} (h : P223.Fits q D) : InjOn q.embed (Metric.closedBall 0 1) := by
  have e : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have := h.2
  change InjOn q.embed (closure IGBlueprint.D) at this
  rwa [e] at this

theorem Read.embed (h : Read S τ A D m T) {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) 1) : (chartAt S τ A).embed x = emb S τ A x :=
  embed_of_inj (fits_inj h.fits) hx

theorem Read.inj (h : Read S τ A D m T) : InjOn (emb S τ A) (Metric.closedBall 0 1) :=
  (fits_inj h.fits).congr fun _ hx => h.embed hx

theorem Read.image (h : Read S τ A D m T) {B : Set ℂ} (hB : B ⊆ Metric.ball 0 1) : (chartAt S τ A).embed '' B = emb S τ A '' B :=
  image_congr fun _ hx => h.embed (Metric.ball_subset_closedBall (hB hx))

/-- **The domain of a reading.** -/
theorem Read.dom (h : Read S τ A D m T) : points D = region S τ A := by
  ext x
  rw [← h.fits.mem_iff]
  change pt x ∈ (chartAt S τ A).embed '' Metric.ball 0 1 ↔ _
  rw [h.image Subset.rfl]
  rfl

theorem win_ext {D D' : Window} (h : points D = points D') : D = D' := TopologicalSpace.Opens.ext h

/-- A constant added to field and mean. -/
theorem Read.shift (h : Read S τ A D m T) {κ : ℝ} (hm : m' * heightGap = m * heightGap + κ) : Read S τ A D m' (IGBlueprint.shift T κ) := by
  refine ⟨h.pos, h.fits, h.liou, ?_⟩
  obtain ⟨h3, h4⟩ := h.scalar
  have hc : MoT.Conf (chartAt S τ A).coord (P223.offPole (chartAt S τ A)) D := P231.coord_into h.fits
  have e : IGBlueprint.shift (giftAt S τ A).field (m' * heightGap) = IGBlueprint.shift (IGBlueprint.shift (giftAt S τ A).field (m * heightGap)) κ := by
    rw [hm, IGBlueprint.Lib.N25_2Pin.shift_shift]
  rw [e]
  refine ⟨?_, fun z hz => P230.noPointPart_shift (h4 z hz) κ⟩
  have h5 := P230.pullAdd_shift hc.diff hc.inj hc.maps h3 κ
  have hle : P223.offPole (chartAt S τ A) ≤ dWin := by
    intro z hz
    have hz' : z ∈ IGBlueprint.D \ (chartAt S τ A).poles := by
      rw [← P223.points_offPole]; exact hz
    exact interior_maximal Subset.rfl (Metric.isOpen_ball : IsOpen IGBlueprint.D) hz'.1
  exact (congrArg (PullAdd _ _ _) (P54.restrict_shift hle _ κ)).mpr h5

/-- The same reading with other names. -/
theorem Read.congr (h : Read S τ A D m T) (hD : D' = D) {T' : Fld D'} (hT : T' = hD ▸ T) (hm : m' = m) : Read S τ A D' m' T' := by
  subst hD hm hT; exact h

/-! ### Down the family -/

/-- The steps at all addresses of one side are good. -/
def Good (S : Scene) (τ : Tapes) : Prop := ∀ A, StepFacts (smpAt S τ A)

theorem emb_rel (b : Bool) (B r : List ℕ) (x : ℂ) : (giftAt S τ (b,B ++ r)).view x = (giftAt S τ (b,B)).view (rel (S.germ b) (τ b) B r x) :=
  congrFun (view_rel B r) x

theorem region_rel (b : Bool) (B r : List ℕ) : region S τ (b,B ++ r) = pt ⁻¹' (emb S τ (b,B) '' (rel (S.germ b) (τ b) B r '' Metric.ball 0 1)) := by
  unfold region
  rw [image_image]
  congr 1
  refine image_congr fun x _ => ?_
  unfold emb
  rw [emb_rel]

/-- Regions below are smaller. -/
theorem region_sub (hG : Good S τ) (b : Bool) (B r : List ℕ) : region S τ (b,B ++ r) ⊆ region S τ (b,B) := by
  rw [region_rel]
  exact preimage_mono (image_mono (rel_maps (z := S.germ b) (τ := τ b) r fun s => hG (b,B ++ s)).2)

/-- **On the rim of the birth B** the constant stays. -/
theorem read_family (hC : ChartStep) (hG : Good S τ) {b : Bool} {B : List ℕ} (h : Read S τ (b,B) D m T) : ∀ r : List ℕ,
    (gift (S.germ b) (τ b) (B ++ r)).rim.birth = B →
    ∃ D' : Window, points D' = region S τ (b,B ++ r) ∧ D' ≤ D ∧ Read S τ (b,B ++ r) D' m (restrictField D' T) := by
  intro r
  induction r using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨D, by rw [List.append_nil]; exact h.dom, le_rfl, ?_⟩
    rw [List.append_nil]
    exact h.congr rfl (P214.restrictField_self' D T) rfl
  | append_singleton r i ih =>
    intro hb
    have hb' := family_prefix (z := S.germ b) (τ := τ b) (r := r) (s := [i]) hb
    obtain ⟨D₁, h1, h2, h3⟩ := ih hb'
    obtain ⟨-, c, -, hc, -⟩ := exists_piece (hG (b,B ++ r)) i
    obtain ⟨D₂, g1, g2, g3⟩ := hC S τ (b,B ++ r) D₁ m _ i c (hG _) h3 hc
    refine ⟨D₂, by rw [g1, List.append_assoc], g2.trans h2, ?_⟩
    have hk : S44.cutConst 0 c = 0 := by
      refine keep_const (hG (b,B ++ r)) ?_ hc
      rw [List.append_assoc, hb, hb']
    rw [hk, zero_div, add_zero, MoT.S03S2.rest_rest g2 h2, List.append_assoc] at g3
    exact g3

/-- **The fresh child** has the constant of its piece. -/
theorem read_fresh (hC : ChartStep) (hG : Good S τ) {b : Bool} {B r : List ℕ} {i : ℕ} (h : Read S τ (b,B) D m T)
    (hf : (gift (S.germ b) (τ b) (B ++ r)).rim.birth = B) {c : S05.PinchDisk S05.D}
    (hc : piece (smpAt S τ (b,B ++ r)) i = some c) (hD : points D' = region S τ (b,B ++ r ++ [i])) :
    D' ≤ D ∧ Read S τ (b,B ++ r ++ [i]) D' (m + S44.cutConst 0 c / heightGap) (restrictField D' T) := by
  obtain ⟨D₁, h1, h2, h3⟩ := read_family hC hG h r hf
  obtain ⟨D₂, g1, g2, g3⟩ := hC S τ (b,B ++ r) D₁ m _ i c (hG _) h3 hc
  obtain rfl : D' = D₂ := win_ext (hD.trans g1.symm)
  rw [MoT.S03S2.rest_rest g2 h2] at g3
  exact ⟨g2.trans h2, g3⟩

/-! ### One region, one birth -/

/-- Every address of a side which is read, is read. -/
theorem read_all (hC : ChartStep) (hG : Good S τ) {b : Bool} (h : Read S τ (b,[]) D m T) : ∀ a : List ℕ,
    ∃ (D' : Window) (m' : ℝ) (T' : Fld D'), Read S τ (b,a) D' m' T' := by
  intro a
  induction a using List.reverseRecOn with
  | nil => exact ⟨D, m, T, h⟩
  | append_singleton a i ih =>
    obtain ⟨D₁, m₁, T₁, h1⟩ := ih
    obtain ⟨-, c, -, hc, -⟩ := exists_piece (hG (b,a)) i
    obtain ⟨D₂, -, -, g3⟩ := hC S τ (b,a) D₁ m₁ T₁ i c (hG _) h1 hc
    exact ⟨D₂, _, _, g3⟩

theorem region_nonempty (h : Read S τ A D m T) : (region S τ A).Nonempty := by
  by_contra hn
  have h1 : emb S τ A '' Metric.ball 0 1 ⊆ {pole} := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hp
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hp
    exact hn ⟨u, x, hx, hu.symm⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have h2 : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
  have h3 := h.inj (Metric.ball_subset_closedBall h0) (Metric.ball_subset_closedBall h2)
    ((h1 (mem_image_of_mem _ h0)).trans (h1 (mem_image_of_mem _ h2)).symm)
  have h4 := congrArg Complex.re h3
  norm_num at h4

/-- Two children do not meet. -/
theorem region_disj (hG : Good S τ) {b : Bool} {a : List ℕ} (h : Read S τ (b,a) D m T) {i k : ℕ} (hik : i ≠ k) :
    Disjoint (region S τ (b,a ++ [i])) (region S τ (b,a ++ [k])) := by
  rw [region_rel, region_rel]
  refine Disjoint.preimage _ ?_
  have e : ∀ l : ℕ, rel (S.germ b) (τ b) a [l] = (P650.step (smpAt S τ (b,a))).map (S48.bySize (P650.path (smpAt S τ (b,a))) l) := fun l => by
    have := rel_snoc (z := S.germ b) (τ := τ b) a [] l
    rw [List.nil_append, List.append_nil] at this
    exact this
  rw [e, e]
  have hs := fun l => step_open (hG (b,a)) (i := l)
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have := h.inj (Metric.ball_subset_closedBall (hs k hy)) (Metric.ball_subset_closedBall (hs i hx)) hxy
  exact disjoint_left.1 (piece_disj (hG (b,a)) hik) hx (this ▸ hy)

/-- **On one side, addresses with one region are equal.** -/
theorem region_inj (hC : ChartStep) (hG : Good S τ) {b : Bool} (h : Read S τ (b,[]) D m T) :
    ∀ {a a' : List ℕ}, region S τ (b,a) = region S τ (b,a') → a = a' := by
  -- a strict descendant is smaller
  have key : ∀ (a : List ℕ) (i : ℕ) (r : List ℕ), region S τ (b,a) ≠ region S τ (b,a ++ (i :: r)) := by
    intro a i r e
    obtain ⟨D₁, m₁, T₁, h1⟩ := read_all hC hG h a
    obtain ⟨D₂, m₂, T₂, h2⟩ := read_all hC hG h (a ++ [i + 1])
    obtain ⟨x, hx⟩ := region_nonempty h2
    have h3 : x ∈ region S τ (b,a) := region_sub hG b a [i + 1] hx
    rw [e, show a ++ (i :: r) = a ++ [i] ++ r by simp] at h3
    exact disjoint_left.1 (region_disj hG h1 (Nat.succ_ne_self i)) hx (region_sub hG b (a ++ [i]) r h3)
  intro a a' e
  obtain ⟨p, s, s', h1, h2, h3⟩ : ∃ p s s' : List ℕ, a = p ++ s ∧ a' = p ++ s' ∧ (s = [] ∨ s' = [] ∨ ∃ i k u v, i ≠ k ∧ s = i :: u ∧ s' = k :: v) := by
    clear e
    induction a generalizing a' with
    | nil => exact ⟨[], [], a', rfl, rfl, .inl rfl⟩
    | cons i u ih =>
      cases a' with
      | nil => exact ⟨[], i :: u, [], rfl, rfl, .inr (.inl rfl)⟩
      | cons k v =>
        by_cases hk : i = k
        · subst hk
          obtain ⟨p, s, s', h1, h2, h3⟩ := ih (a' := v)
          exact ⟨i :: p, s, s', by rw [h1]; rfl, by rw [h2]; rfl, h3⟩
        · exact ⟨[], i :: u, k :: v, rfl, rfl, .inr (.inr ⟨i, k, u, v, hk, rfl, rfl⟩)⟩
  subst h1 h2
  rcases h3 with rfl | rfl | ⟨i, k, u, v, hik, rfl, rfl⟩
  · cases s' with
    | nil => rfl
    | cons k v => rw [List.append_nil] at e; exact absurd e (key p k v)
  · cases s with
    | nil => rfl
    | cons k v => rw [List.append_nil] at e; exact absurd e.symm (key p k v)
  · exfalso
    obtain ⟨D₁, m₁, T₁, h1⟩ := read_all hC hG h p
    obtain ⟨D₂, m₂, T₂, h2⟩ := read_all hC hG h (p ++ i :: u)
    obtain ⟨x, hx⟩ := region_nonempty h2
    have hx' := hx
    rw [e, show p ++ (k :: v) = p ++ [k] ++ v by simp] at hx'
    rw [show p ++ (i :: u) = p ++ [i] ++ u by simp] at hx
    exact disjoint_left.1 (region_disj hG h1 hik) (region_sub hG b (p ++ [i]) u hx) (region_sub hG b (p ++ [k]) v hx')

end CriticalFK.P1944
