import CriticalFK.P2068Sample
import CriticalFK.P2081One

/-! P2105, one pair of samples (deterministic). `rings_affine`: if on every common proper arc in W the places of two rings correspond by the affine map of the two intervals, then the rings match in the sense of
`P2068.RingsMatch`; the slope and the shift are read from the places of two rational points of the arc, so the list is countable. `arc_places`: the affine map, from `P2081.path_affine` and `P2081.length_on`.
`disks_same`: same disk and same direction, from `P2081.same_disk`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2105
open I01 S10 S11 K13 P1832 P1853 P1864 P1855 P1551
open P701 (affineSphere)
open P1622 (inUnit)
open P1998 (reframe seen)
open S04 (DiskAut autMap boundaryCircle boundaryLabel CircleLength)
open P1992 (Rimmed)
open P1480 (turnTo)
open P2068 (RingOf RingsMatch ringPath leftOf)

/-! ### Functions of one variable -/

section Places
variable {φ φ' : ℝ → ST1.Sphere} {z a : ℂ} {W : Set ℂ}

/-- The place of the point φ T on the other ring. -/
def place (φ φ' : ℝ → ST1.Sphere) (T : ℝ) : ℝ := if h : ∃ s ∈ Ioo (0 : ℝ) 1, φ' s = φ T then h.choose else 0

theorem place_eq (hi : InjOn φ' (Ico 0 1)) {T s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (h : φ' s = φ T) : place φ φ' T = s := by
  have hx : ∃ s ∈ Ioo (0 : ℝ) 1, φ' s = φ T := ⟨s,hs,h⟩
  unfold place
  rw [dite_eq_left hx]
  exact hi (Ioo_subset_Ico_self hx.choose_spec.1) (Ioo_subset_Ico_self hs) (hx.choose_spec.2.trans h.symm)

/-- Slope and shift which two rational points show. -/
def slopes (g : ℝ → ℝ) : Set (ℝ × ℝ) := {c | c.1 ≠ 0 ∧ ∃ p q : ℚ, c = ((g q - g p) / ((q : ℝ) - p),g p - (g q - g p) / ((q : ℝ) - p) * p)}

theorem slopes_countable (g : ℝ → ℝ) : (slopes g).Countable := by
  refine (countable_range fun u : ℚ × ℚ => (((g u.2 - g u.1) / ((u.2 : ℝ) - u.1),g u.1 - (g u.2 - g u.1) / ((u.2 : ℝ) - u.1) * u.1) : ℝ × ℝ)).mono ?_
  rintro c ⟨-,p,q,rfl⟩
  exact ⟨(p,q),rfl⟩

/-- **From the affine map on every proper arc to `RingsMatch`.** The ring of y is read in x: ψ s = z + a φ' s. -/
theorem rings_affine (ha : a ≠ 0) (i1 : InjOn φ (Ico 0 1)) (i2 : InjOn φ' (Ico 0 1)) (e1 : φ' 1 = φ' 0)
    (h : ∀ T T' s s' : ℝ, 0 ≤ T → T < T' → T' ≤ 1 → ¬(T = 0 ∧ T' = 1) → 0 ≤ s → s < s' → s' ≤ 1 → φ '' Icc T T' ⊆ pt '' W → φ' '' Icc s s' = affineSphere z a ⁻¹' (φ '' Icc T T') →
      ∀ u ∈ Icc T T', affineSphere z a (φ' (s + (u - T) * ((s' - s) / (T' - T)))) = φ u) :
    ∃ g N B, RingsMatch z a W φ φ' g N B := by
  have inj : Function.Injective (affineSphere z a) := by
    rw [← P1991.move_coe ha]; exact (P1991.move z a ha).injective
  set ψ : ℝ → ST1.Sphere := fun s => affineSphere z a (φ' s) with hψ
  have i3 : InjOn ψ (Ico 0 1) := fun u hu w hw e => i2 hu hw (inj e)
  set g := place φ ψ with hg
  refine ⟨g,{0,1} ∪ {T | T ∈ Ico (0 : ℝ) 1 ∧ φ T = ψ 0},slopes g,?_,slopes_countable g,fun c hc => hc.1,?_⟩
  · refine (countable_singleton (1 : ℝ)).insert 0 |>.union (Set.Subsingleton.countable ?_)
    rintro u ⟨hu,eu⟩ w ⟨hw,ew⟩
    exact i1 hu hw (eu.trans ew.symm)
  intro T T' s s' t0 t1 t2 s0 s1 s2 hin he
  have hd := sub_pos.2 t1
  have hd' := sub_pos.2 s1
  set k := (s' - s) / (T' - T) with hk
  have k0 : 0 < k := div_pos hd' hd
  have kd : (T' - T) * k = s' - s := by rw [hk]; field_simp
  -- a proper arc
  have main : ¬(T = 0 ∧ T' = 1) → (∀ u ∈ Icc T T', ψ (s + (u - T) * k) = φ u) ∧ ∃ c ∈ slopes g, s = c.1 * T + c.2 ∧ s' = c.1 * T' + c.2 := by
    intro hne
    have key := h T T' s s' t0 t1 t2 hne s0 s1 s2 hin he
    refine ⟨key,?_⟩
    have mid : ∀ u : ℝ, T < u → u < T' → g u = s + (u - T) * k := fun u h1 h2 => by
      refine place_eq i3 ⟨?_,?_⟩ (key u ⟨h1.le,h2.le⟩)
      · have := mul_pos (sub_pos.2 h1) k0; linarith
      · have := mul_lt_mul_of_pos_right (show u - T < T' - T by linarith) k0; linarith
    obtain ⟨p,p1,p2⟩ := exists_rat_btwn t1
    obtain ⟨q,q1,q2⟩ := exists_rat_btwn p2
    have hpq := sub_pos.2 q1
    have ek : (g q - g p) / ((q : ℝ) - p) = k := by
      rw [mid p p1 p2, mid q (p1.trans q1) q2, div_eq_iff hpq.ne']; ring
    refine ⟨_,⟨?_,p,q,rfl⟩,?_,?_⟩
    · dsimp only; rw [ek]; exact k0.ne'
    · dsimp only; rw [ek, mid p p1 p2]; ring
    · dsimp only; rw [ek, mid p p1 p2]; linarith
  refine ⟨fun hT => ?_,fun hT => ?_⟩
  · have n0 : T ≠ 0 := fun e => hT (.inl (.inl e))
    obtain ⟨m1,c,c1,c2,-⟩ := main fun e => n0 e.1
    have e0 : ψ s = φ T := by have := m1 T ⟨le_rfl,t1.le⟩; rwa [sub_self, zero_mul, add_zero] at this
    have hs : s ≠ 0 := fun e => hT (.inr ⟨⟨t0,t1.trans_le t2⟩,by rw [← e0, e]⟩)
    exact ⟨(place_eq i3 ⟨s0.lt_of_ne hs.symm,s1.trans_le s2⟩ e0).symm,c,c1,c2⟩
  · have n0 : T' ≠ 1 := fun e => hT (.inl (.inr e))
    obtain ⟨m1,c,c1,-,c2⟩ := main fun e => n0 e.2
    have e0 : ψ s' = φ T' := by have := m1 T' ⟨t1.le,le_rfl⟩; rwa [kd, add_sub_cancel] at this
    have hs : s' ≠ 1 := fun e => hT (.inr ⟨⟨t0.trans t1.le,t2.lt_of_ne n0⟩,by rw [← e0, e]; exact congrArg (affineSphere z a) e1⟩)
    exact ⟨(place_eq i3 ⟨s0.trans_lt s1,s2.lt_of_ne hs⟩ e0).symm,c,c1,c2⟩

/-- An empty relation matches. -/
theorem rings_none (h : ∀ T T' s s' : ℝ, 0 ≤ T → T < T' → T' ≤ 1 → 0 ≤ s → s < s' → s' ≤ 1 → φ '' Icc T T' ⊆ pt '' W → φ' '' Icc s s' ≠ affineSphere z a ⁻¹' (φ '' Icc T T')) :
    ∃ g N B, RingsMatch z a W φ φ' g N B :=
  ⟨id,∅,∅,countable_empty,countable_empty,fun _ hc => hc.elim,fun T T' s s' t0 t1 t2 s0 s1 s2 hin he => absurd he (h T T' s s' t0 t1 t2 s0 s1 s2 hin)⟩

end Places

/-! ### Rims -/

variable {r r' : Tour}

/-- A rim runs once through the circle. -/
theorem path_inj (h : Rimmed r) {n : ℕ} (m : Met r.2.1 n) {x : ℂ} (hx : x ∈ boundaryCircle) (l : Bool) : InjOn (ringPath r.2 n x l) (Ico 0 1) := by
  intro u hu w hw e
  obtain ⟨σ,hs,H⟩ := h.tour.length m
  have e1 : boundaryLabel (rim r.2.1 n) x (turnTo l u) = boundaryLabel (rim r.2.1 n) x (turnTo l w) :=
    P1863.embed_inj h.tour.charts m (P1863.circle_closed (P91.label_mem _ hx _)) (P1863.circle_closed (P91.label_mem _ hx _)) e
  have e2 : Int.fract (turnTo l u) = Int.fract (turnTo l w) := by rw [← P468.coord_label hs H hx, e1, P468.coord_label hs H hx]
  cases l with
  | false =>
    simp only [turnTo, Bool.false_eq_true, ite_false] at e2
    rwa [Int.fract_eq_self.2 hu, Int.fract_eq_self.2 hw] at e2
  | true =>
    simp only [turnTo, ite_true] at e2
    obtain ⟨k,hk⟩ := Int.fract_eq_fract.1 e2
    have h1 : (k : ℝ) < 1 := by linarith [hu.1, hw.2]
    have h2 : (-1 : ℝ) < k := by linarith [hu.2, hw.1]
    have h3 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast h1
      have h2 : -1 < k := by exact_mod_cast h2
      omega
    rw [h3, Int.cast_zero] at hk
    linarith

theorem path_one (D : Data) (n : ℕ) (x : ℂ) (l : Bool) : ringPath D n x l 1 = ringPath D n x l 0 := by
  have e : boundaryLabel (rim D.1 n) x 1 = boundaryLabel (rim D.1 n) x 0 := by have := P91.label_add_one (rim D.1 n) x 0; rwa [zero_add] at this
  unfold ringPath
  cases l
  · simp only [turnTo, Bool.false_eq_true, ite_false]; rw [e]
  · simp only [turnTo, ite_true, sub_self, sub_zero]; rw [e]

/-- **Places on a common proper arc** (the first half of `P2081.rim_parts`, with the affine map as the conclusion). -/
theorem arc_places (h : Rimmed r) (h' : Rimmed r') {z a : ℂ} (ha : a ≠ 0) {n n' : ℕ} (m : Met r.2.1 n) (m' : Met r'.2.1 n')
    (hR : closure (region r' n') = affineSphere z a ⁻¹' closure (region r n)) {O : Window} {τ : ℝ}
    (hL : restrictField O r'.2.1.1.2.1 = restrictField O (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ)))
    {x x' : ℂ} (hx : x ∈ boundaryCircle) (hx' : x' ∈ boundaryCircle) (l : Bool) {U W U' W' : ℝ} (h0 : 0 ≤ U) (h1 : U < W) (h2 : W ≤ 1) (hne : ¬(U = 0 ∧ W = 1))
    (h0' : 0 ≤ U') (h1' : U' < W') (h2' : W' ≤ 1) (hS : ringPath r'.2 n' x' l '' Icc U' W' = affineSphere z a ⁻¹' (ringPath r.2 n x l '' Icc U W))
    (hO : ringPath r'.2 n' x' l '' Icc U' W' ⊆ onSphere O) :
    ∀ T ∈ Icc U W, affineSphere z a (ringPath r'.2 n' x' l (U' + (T - U) * ((W' - U') / (W - U)))) = ringPath r.2 n x l T := by
  have f := P231.fits_slot (h.tour.charts.charts n m)
  have f' := P231.fits_slot (h'.tour.charts.charts n' m')
  have eF : (P1917.aff z a ha : Sph → Sph) = affineSphere z a := P1991.move_coe ha
  obtain ⟨A,hA⟩ := P2067.exists_change f f' ha hR
  rw [← eF] at hA hS hR ⊢
  set F := P1917.aff z a ha
  have hreg : region r' n' = F ⁻¹' region r n := by
    have e1 : interior (closure (region r n)) = region r n := P2067.fits_regular f
    have e2 : interior (closure (region r' n')) = region r' n' := P2067.fits_regular f'
    rw [← e2, hR, ← F.preimage_interior, e1]
  obtain ⟨σ,hs,H⟩ := h.tour.length m
  obtain ⟨σ',hs',H'⟩ := h'.tour.length m'
  have hAx := P88.autMap_circle A hx'
  have H1 := P470.circle_map H' A
  have circ (T : ℝ) : boundaryLabel (rim r.2.1 n) x T ∈ boundaryCircle := P91.label_mem _ hx T
  have circ' (T : ℝ) : boundaryLabel ((rim r'.2.1 n').map (autMap A)) (autMap A x') T ∈ boundaryCircle := P91.label_mem _ hAx T
  have go (T : ℝ) : F (ringPath r'.2 n' x' l T) = (quantum r.2.1 n).embed (boundaryLabel ((rim r'.2.1 n').map (autMap A)) (autMap A x') (turnTo l T)) := by
    rw [P2067.label_move hs' H' A hx']
    exact hA _ (P1863.circle_closed (P91.label_mem _ hx' _))
  have hJ : (fun T => boundaryLabel (rim r.2.1 n) x (turnTo l T)) '' Icc U W = (fun T => boundaryLabel ((rim r'.2.1 n').map (autMap A)) (autMap A x') (turnTo l T)) '' Icc U' W' := by
    have e : F '' (ringPath r'.2 n' x' l '' Icc U' W') = ringPath r.2 n x l '' Icc U W := by rw [hS]; exact image_preimage_eq _ F.surjective
    rw [image_image, image_congr fun T _ => go T] at e
    refine ((P1863.embed_inj h.tour.charts m).image_eq_image_iff ?_ ?_).1 (by rw [image_image, image_image]; exact e.symm)
    · rintro _ ⟨T,-,rfl⟩; exact P1863.circle_closed (circ _)
    · rintro _ ⟨T,-,rfl⟩; exact P1863.circle_closed (circ' _)
  have hc : ∀ E : Set ℂ, MeasurableSet E → E ⊆ (fun T => boundaryLabel (rim r.2.1 n) x (turnTo l T)) '' Icc U W →
      (rim r'.2.1 n').map (autMap A) E = ENNReal.ofReal (Real.exp τ) * rim r.2.1 n E := by
    intro E mE hE
    refine P2081.length_on h h' ha m m' hreg hL hA mE (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨T,-,rfl⟩ := hE hv; exact circ _
    · rw [hJ] at hE
      obtain ⟨T,hT,rfl⟩ := hE hv
      exact ⟨_,hO (mem_image_of_mem _ hT),go T⟩
  intro T hT
  rw [go, P2081.path_affine hs H hx hs' H1 hAx l h0 h1 h2 hne h0' h1' h2' hJ hc T hT]
  rfl

/-! ### Disks -/

/-- The address of a ring is there and positive. -/
theorem ring_node (h : Rimmed r) {b : S12.Address} {n : ℕ} {c : ℂ} (R : RingOf r.1 r.2 b n c) : ∃ p, K13.nodeAt r.1 b = some p ∧ p.2.1 = true := by
  obtain ⟨V,hV,hc⟩ := h.sound.fine.shown.tour
  obtain ⟨⟨p,hp,S⟩,-⟩ := hc b
  refine ⟨p,hp,?_⟩
  rcases R.node with rfl | k
  · exact (congrArg Prod.fst S.sign).trans hV.blue.positive
  · unfold P1823.SignAt at k
    rw [P2036.nodeAt_inr hp] at k
    exact k

theorem bit_of {w : SurfaceInput} {b : S12.Address} {p : S12.PrimaryNode} (h : K13.nodeAt w b = some p) : P1867.leftBit w.1 b = !(K13.signOf p).2 := by
  unfold P1867.leftBit; rw [P2036.nodeAt_inr h]; rfl

/-- **Same direction** of two rings with a common point in W (`P2081.disks_match` for `RingOf`). -/
theorem disks_same {t : ℝ} {z a : ℂ} (ha : a ≠ 0) {W : Window} (h : Rimmed r) (h' : Rimmed r') (hd : ST2.DistinctMarks r.1.2.1.1.1.2)
    (hM : ∀ X, S10.Occurs (walls false (signs r)) X → ∃ Y, S10.Occurs (walls false (signs r')) Y ∧ Y.loop.trace = (P1917.aff z a ha).symm '' X.loop.trace)
    (hr : (inUnit t (reframe z a r.1),r'.1) ∈ P598.Rings .marks (points W)) {b b' : S12.Address} {n n' : ℕ} {c c' : ℂ} (R : RingOf r.1 r.2 b n c) (R' : RingOf r'.1 r'.2 b' n' c')
    (e : b' = [] ↔ b = []) {l l' : Bool} {v : ST1.Sphere} (hv : v ∈ pt '' points W) {T T' : ℝ} (v1 : affineSphere z a v = ringPath r.2 n c l T) (v2 : v = ringPath r'.2 n' c' l' T') :
    leftOf r'.1 b' = leftOf r.1 b := by
  obtain ⟨p,hp,p1⟩ := ring_node h R
  obtain ⟨p',hp',p1'⟩ := ring_node h' R'
  have eF : ((P1917.aff z a ha) : ST1.Sphere → ST1.Sphere) = affineSphere z a := P1991.move_coe ha
  have C : K13.core r.1 b = closure (region r n) := R.cell
  have C' : K13.core r'.1 b' = closure (region r' n') := R'.cell
  have front : affineSphere z a v ∈ frontier (K13.core r.1 b) := by
    rw [v1, C]; exact P2081.rim_frontier h R.met (P91.label_mem _ R.circle _)
  have front' : v ∈ frontier (K13.core r'.1 b') := by
    rw [v2, C']; exact P2081.rim_frontier h' R'.met (P91.label_mem _ R'.circle _)
  have cr : P598.core .marks (inUnit t (reframe z a r.1)) b = affineSphere z a ⁻¹' K13.core r.1 b := by
    rw [P1992.core_unit, P1991.core_reframe ha hd]; rfl
  have back (S : Set ST1.Sphere) : (P1917.aff z a ha).symm '' S = affineSphere z a ⁻¹' S := by rw [Homeomorph.image_symm, eF]
  have front2 : v ∈ frontier (affineSphere z a ⁻¹' K13.core r.1 b) := by
    rw [← eF, ← (P1917.aff z a ha).preimage_frontier, eF]; exact front
  have hcl : IsClosed (K13.core r.1 b) := by rw [C]; exact isClosed_closure
  have front3 : v ∈ P598.core .marks (inUnit t (reframe z a r.1)) b := by rw [cr]; exact hcl.frontier_subset front
  have hnu : P598.nodeAt (inUnit t (reframe z a r.1)) b = some (I01.convertNode t p) := by
    rw [P1996.node_unit]; exact congrArg (Option.map (I01.convertNode t)) hp
  obtain ⟨a',q,q1,q2,q3,q4,-⟩ := hr b _ hnu p1 ⟨v,front3,hv⟩
  obtain ⟨-,r2⟩ := P2081.same_disk (P1917.aff z a ha) h.sound h'.sound hM hp p1 hp' p1' q1 q2 e q4.symm (P223.open_on W)
    (by rw [back]; exact (congrArg (· ∩ _) cr).symm.trans q3) hv (by rw [back]; exact front2) front'
  unfold leftOf
  by_cases h0 : b = []
  · rw [ite_eq_left h0, ite_eq_left (e.2 h0)]
  · rw [ite_eq_right h0, ite_eq_right (mt e.1 h0), bit_of hp', bit_of hp, r2 h0]

/-- **Two corresponding rings.** -/
theorem rings_of {t τ : ℝ} {z a : ℂ} (ha : a ≠ 0) {U W : Window} (hWU : points W ⊆ points U) (h : Rimmed r) (h' : Rimmed r') (hd : ST2.DistinctMarks r.1.2.1.1.1.2)
    (hM : ∀ X, S10.Occurs (walls false (signs r)) X → ∃ Y, S10.Occurs (walls false (signs r')) Y ∧ Y.loop.trace = (P1917.aff z a ha).symm '' X.loop.trace)
    (hr : (inUnit t (reframe z a r.1),r'.1) ∈ P598.Rings .marks (points W))
    (hL : restrictField U r'.2.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ)))
    {b b' : S12.Address} {n n' : ℕ} {c c' : ℂ} (R : RingOf r.1 r.2 b n c) (R' : RingOf r'.1 r'.2 b' n' c') (e : b' = [] ↔ b = [])
    (hcore : K13.core r'.1 b' = affineSphere z a ⁻¹' K13.core r.1 b) :
    ∃ g N B, RingsMatch z a (points (seen z a W)) (ringPath r.2 n c (leftOf r.1 b)) (ringPath r'.2 n' c' (leftOf r'.1 b')) g N B := by
  have inW : ∀ {l l' : Bool} {T T' s s' : ℝ}, ringPath r.2 n c l '' Icc T T' ⊆ pt '' points (seen z a W) →
      ringPath r'.2 n' c' l' '' Icc s s' = affineSphere z a ⁻¹' (ringPath r.2 n c l '' Icc T T') → ringPath r'.2 n' c' l' '' Icc s s' ⊆ pt '' points W := fun h1 h2 => by
    rw [h2, ← P1996.window_seen ha W]; exact preimage_mono h1
  by_cases hx : ∃ T T' s s' : ℝ, s < s' ∧ ringPath r.2 n c (leftOf r.1 b) '' Icc T T' ⊆ pt '' points (seen z a W) ∧
      ringPath r'.2 n' c' (leftOf r'.1 b') '' Icc s s' = affineSphere z a ⁻¹' (ringPath r.2 n c (leftOf r.1 b) '' Icc T T')
  · obtain ⟨T,T',s,s',h1,h2,h3⟩ := hx
    have hv : ringPath r'.2 n' c' (leftOf r'.1 b') s ∈ ringPath r'.2 n' c' (leftOf r'.1 b') '' Icc s s' := mem_image_of_mem _ ⟨le_rfl,h1.le⟩
    obtain ⟨T0,-,eT⟩ := h3.subset hv
    have hl := disks_same ha h h' hd hM hr R R' e (inW h2 h3 hv) eT.symm rfl
    rw [hl]
    have hR : closure (region r' n') = affineSphere z a ⁻¹' closure (region r n) :=
      (show K13.core r'.1 b' = closure (region r' n') from R'.cell).symm.trans (hcore.trans (congrArg _ (show K13.core r.1 b = closure (region r n) from R.cell)))
    exact rings_affine ha (path_inj h R.met R.circle _) (path_inj h' R'.met R'.circle _) (path_one _ _ _ _) fun T T' s s' t0 t1 t2 hne s0 s1 s2 hin he =>
      arc_places h h' ha R.met R'.met hR hL R.circle R'.circle _ t0 t1 t2 hne s0 s1 s2 he ((inW hin he).trans (image_mono hWU))
  · exact rings_none fun T T' s s' _ _ _ _ s1 _ hin he => hx ⟨T,T',s,s',s1,hin,he⟩

end CriticalFK.P2105
#print axioms CriticalFK.P2105.rings_of
