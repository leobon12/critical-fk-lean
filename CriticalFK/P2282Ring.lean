import CriticalFK.P2282Run

/-! P2282, one scene: the central ring is a loop of triangles, the rims which it leaves are the bases of one colour in cyclic order (`cut_exists`); all triangles between two bases which follow each other
on a rim have a common corner (`fan_point`); a triangle of the ring lies in pieces of the central ring only (`central_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2282
open I01 S03 P1856 P2051 P2052 P2128 P2129 P2246
open P865 (request_eq)

section loop
variable {n : ℕ+} {M : ST1.Decorated n} {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide M}

/-- The label of the base of the triangle number i. -/
def lab (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide M) (i : Fin N) : ℕ := sideNumber (tutteNext M (δ i (!w i)))

/-- Half, colour and base of a flag of the ring. -/
theorem flag_read (H : Loop M w δ true) {j b t} (h : δ j b = .inl t) : t.2 = (!b) ∧ (t.1.1 ∈ M.2 ↔ w j = true) ∧ lab w δ j = sideNumber (P2129.bs M t) ∧ δ j (!b) = .inl (seam M t) := by
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := H.tri j
  have e1 : (seam M u).2 = !u.2 := P70.across_bit _ _ _
  have e2 : (seam M u).1.1 ∈ M.2 ↔ u.1.1 ∈ M.2 := by
    have : (seam M u).1.1 = u.1.1 := by unfold seam; split <;> simp [ST1.across, ST1.edgeFlip]
    rw [this]
  have hl : lab w δ j = sideNumber (P2129.bs M u) := by unfold lab; rw [h3]; rfl
  have h5' : u.1.1 ∈ M.2 ↔ w j = true := by rw [h5]; cases w j <;> simp
  have h4' : u.2 = !w j := by rw [h4]; cases w j <;> rfl
  rcases Bool.eq_or_eq_not b (w j) with rfl | rfl
  · obtain rfl := Sum.inl_injective (h1.symm.trans h)
    exact ⟨h4', h5', hl, h2⟩
  · obtain rfl := Sum.inl_injective (h2.symm.trans h)
    refine ⟨by rw [e1, h4'], e2.trans h5', by rw [hl, P2129.bs, P2129.bs, P70.triangleOf_seam], ?_⟩
    rw [Bool.not_not, h1]; exact congrArg Sum.inl (P70.seam_involutive M u).symm

/-- The flag over the crossed side. -/
theorem flag_next (H : Loop M w δ true) {j t} (h : δ j true = .inl t) : δ (cyclicNext j) false = .inl (ST1.across M.1.val 1 t) := by
  rw [← H.flip, h]; rfl

theorem corner_across (t : ST1.Flag n) {i k : Fin 3} (h : k ≠ i) :
    ST1.flagInclusion M.1.val (ST1.across M.1.val i t) (ST1.triangleCorner k) = ST1.flagInclusion M.1.val t (ST1.triangleCorner k) :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, by rw [P490.bary_corner]; exact ite_eq_right h, rfl⟩)).symm

/-- The corner of a triangle of colour b which is not on its base. -/
def tip (b : Bool) : Fin 3 := if b then 2 else 0

theorem tip_seam (t : ST1.Flag n) {b : Bool} (h : t.1.1 ∈ M.2 ↔ b = true) :
    ST1.flagInclusion M.1.val (seam M t) (ST1.triangleCorner (tip b)) = ST1.flagInclusion M.1.val t (ST1.triangleCorner (tip b)) := by
  unfold seam
  refine corner_across t ?_
  cases b <;> simp [tip, h]

theorem tip_next (t : ST1.Flag n) (b : Bool) :
    ST1.flagInclusion M.1.val (ST1.across M.1.val 1 t) (ST1.triangleCorner (tip b)) = ST1.flagInclusion M.1.val t (ST1.triangleCorner (tip b)) :=
  corner_across t (by cases b <;> simp [tip])
end loop

section scene
variable {S : Scene}

/-- The central ring as a loop, with the two rims which it leaves. -/
structure Cut (S : Scene) {N : ℕ} (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) : Prop where
  loop : Loop S.map w δ true
  panel : ∃ k f, centralPanel S.real.sample = panelOf w δ k f
  rim : ∀ E c, Central S E → (∀ v ∈ rear S E c, ∃ i, w i = (!c) ∧ lab w δ i = v) ∧
    ∀ i j, w i = (!c) → w j = (!c) → (Run w (!c) i j ↔ Cyc (rear S E c) (lab w δ (if c then j else i)) (lab w δ (if c then i else j)))

theorem rear_central {pair} (hp : embeddedCut (markedLoop S.real.sample) = some pair) {E} (h : Central S E) (c : Bool) : rear S E c = (if c then pair.2 else pair.1).boundary := by
  obtain ⟨t, u, hr⟩ := h
  obtain ⟨i, H⟩ := num_of_request hr
  unfold rear
  rw [H.piece, Option.bind_some, request_eq]
  simp only [hp, Option.map_some, Option.getD_some]

theorem cut_exists (hF : S.Fit) {E₀} (h₀ : Central S E₀) : ∃ (N : ℕ) (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map), Cut S w δ := by
  obtain ⟨N, w, δ, h1, h2, -⟩ := central_loop hF.1.2
  obtain ⟨pair, hp⟩ : ∃ pair, embeddedCut (markedLoop S.real.sample) = some pair := by
    obtain ⟨t, u, hr⟩ := h₀
    obtain ⟨i, H⟩ := num_of_request hr
    exact P1803.roots hF.2 (List.mem_of_getElem? H.2)
  obtain ⟨-, l1, l2, -⟩ := P874.central_split S.real.sample hp
  obtain ⟨n1, n2⟩ := P505.embeddedCut_injective _ hp
  have H := P1646.central_ring hp
  rw [h1] at H
  obtain ⟨R, Q, hR, hQ, -, -, -, k1, k2⟩ := H.ex
  have k1 : ∀ i, w i = true → lab w δ i = pair.1.boundary[R i]?.getD 0 := fun i hi => Option.some.inj (k1 i hi)
  have k2 : ∀ i, w i = false → lab w δ i = pair.2.boundary[(palmRed S.real.sample - Q i) % palmRed S.real.sample]?.getD 0 := fun i hi => Option.some.inj (k2 i hi)
  rw [← P656.boundary_length] at l1 l2
  refine ⟨N, w, δ, h2, ⟨_, _, h1⟩, fun E c hE => ?_⟩
  rw [rear_central hp hE]
  cases c with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.not_false]
    refine ⟨fun v hv => ?_, fun i j hi hj => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
      obtain ⟨i, hi, e⟩ := hR.surj r (l1 ▸ hr)
      exact ⟨i, hi, by rw [k1 i hi, e, List.getElem?_eq_getElem hr]; rfl⟩
    · rw [k1 i hi, k1 j hj, cyc_iff (P656.boundary_nodup _ n1) (l1 ▸ hR.lt i hi) (l1 ▸ hR.lt j hj), l1]
      exact run_iff hR hi hj
  | true =>
    simp only [ite_true, Bool.not_true]
    refine ⟨fun v hv => ?_, fun i j hi hj => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
      rw [l2] at hr
      obtain ⟨i, hi, e⟩ := hQ.surj _ (Nat.mod_lt (palmRed S.real.sample - r) (Nat.zero_lt_of_lt hr))
      refine ⟨i, hi, ?_⟩
      have h3 : (palmRed S.real.sample - Q i) % palmRed S.real.sample = r := by
        rw [e]
        rcases Nat.eq_zero_or_pos r with rfl | h0
        · simp
        · rw [Nat.mod_eq_of_lt (a := palmRed S.real.sample - r) (by omega), Nat.sub_sub_self hr.le, Nat.mod_eq_of_lt hr]
      rw [k2 i hi, h3, List.getElem?_eq_getElem (l2 ▸ hr)]; rfl
    · have m (x) : (palmRed S.real.sample - x) % palmRed S.real.sample < pair.2.boundary.length := by
        rw [l2]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt (hQ.lt i hi))
      rw [k2 i hi, k2 j hj, cyc_iff (P656.boundary_nodup _ n2) (m _) (m _), l2, back_step (hQ.lt i hi) (hQ.lt j hj)]
      exact run_iff hQ hi hj

variable {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map}

theorem Cut.lab_eq (K : Cut S w δ) {j b t} (h : δ j b = .inl t) : label S t = lab w δ j := (flag_read K.loop h).2.2.1.symm

/-- A flag with the label of the triangle number i is one of its two flags. -/
theorem Cut.at_label (K : Cut S w δ) {i t} (h : label S t = lab w δ i) : ∃ b, δ i b = .inl t := by
  obtain ⟨u, hu⟩ := K.loop.cross i true
  rcases label_cases S ((K.lab_eq hu).trans h.symm) with rfl | rfl
  · exact ⟨_, hu⟩
  · exact ⟨_, (flag_read K.loop hu).2.2.2⟩

/-- The flags of a piece of the central ring. -/
theorem Cut.read (K : Cut S w δ) {a t} (h : S.flag a = some t) (hC : Central S a.1) : ∃ j b, δ j b = .inl t := by
  obtain ⟨i, r, H, g⟩ := num_of_flag h
  obtain ⟨x, y, hr⟩ := hC
  obtain rfl := Option.some.inj (H.req.symm.trans hr)
  rw [side_perm (raw_perm (request_eq ..))] at g
  have hp : (pc S i (.central x y)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]
  obtain ⟨k, f, h1⟩ := K.panel
  rw [hp, h1, sides_panel K.loop] at g
  obtain ⟨u, h2, h3⟩ := g
  obtain ⟨j, -, h4⟩ := List.mem_map.1 h2
  rcases h3 with rfl | rfl
  · exact ⟨j, _, h4⟩
  · exact ⟨j, _, (flag_read K.loop h4).2.2.2⟩

/-- A triangle of the central ring lies in no other piece. -/
theorem Cut.central (K : Cut S w δ) (hF : S.Fit) {a t j b} (h : S.flag a = some t) (hj : δ j b = .inl t) : Central S a.1 := by
  obtain ⟨i, r, H, g⟩ := num_of_flag h
  by_contra hn
  have hc : ∀ x y, r ≠ .central x y := by rintro x y rfl; exact hn ⟨x, y, H.req⟩
  obtain ⟨c, hc', h1⟩ := cons_sub ((adm hF).valid i r H.2) (H.real hF g hc) (H.side_cons hF hc g)
  obtain ⟨pair, hp⟩ := P865.cut_of hc'
  obtain ⟨k, f, h1'⟩ := K.panel
  have hs : P2045.Side ((centralPanel S.real.sample).sides 0 (f j + 1)) t := by
    rw [h1', sides_panel K.loop]
    have hm : ∀ {b u}, δ j b = .inl u → b = w j → (.inl u : TutteSide S.map) ∈ rl w δ ((List.finRange N).filter fun i => 0 ≤ f i ∧ f i < f j + 1) := fun h e =>
      List.mem_map.2 ⟨j, by simp, by rw [← e]; exact h⟩
    rcases Bool.eq_or_eq_not b (w j) with e | e
    · exact ⟨t, hm hj e, .inl rfl⟩
    · exact ⟨_, hm (flag_read K.loop hj).2.2.2 (by rw [e, Bool.not_not]), .inr (P70.seam_involutive _ _).symm⟩
  exact (P874.central_split S.real.sample hp).2.2.2 _ _ t (slice_range hs ⟨P874.centre, rfl⟩) (P865.in_roots hp hc' h1)

/-- The point of the drawing at the corner of t which is not on its base, for a triangle of colour b. -/
def top (S : Scene) (b : Bool) (t : Fl S) : ST1.Sphere := S.real.placement (ST1.flagInclusion S.map.1.val t (ST1.triangleCorner (tip b)))

theorem top_mem (b : Bool) (t : Fl S) : top S b t ∈ S.tile t := ⟨_, ⟨_, rfl⟩, rfl⟩

/-- **The fan.** All triangles between two bases which follow each other on a rim have a common corner. -/
theorem fan_point (H : Loop S.map w δ true) {b i m t} (hi : δ i true = .inl t) (hm : ∀ l < m, w (cyclicNext^[l+1] i) = !b) :
    ∀ l ≤ m, ∀ v, δ (cyclicNext^[l] i) true = .inl v → top S (!b) v = top S (!b) t := by
  intro l
  induction l with
  | zero => intro _ v hv; rw [Sum.inl_injective (hv.symm.trans hi)]
  | succ l ih =>
    intro hl v hv
    obtain ⟨u, hu⟩ := H.cross (cyclicNext^[l] i) true
    have h1 := flag_next H hu
    rw [← Function.iterate_succ_apply' (f := cyclicNext)] at h1
    obtain ⟨-, h2, -, h3⟩ := flag_read H h1
    obtain rfl := Sum.inl_injective (hv.symm.trans h3)
    rw [← ih (by omega) u hu]
    unfold top
    rw [tip_seam _ (by rw [h2, hm l (by omega)]), tip_next]
end scene
end CriticalFK.P2282
