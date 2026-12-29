import CriticalFK.P2204Way
import CriticalFK.P2204Dep
import CriticalFK.P1801Walk

/-! P2204, part 9, one finite map: what a consumer reads. `Side`: the slots of one side at its first state, without gaps; `Whole`: the whole rim of a fresh disk. `Reads.fill`: a slot of the rim at a place between two common slots with equal values is consumed too. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2204
open I01 S08 S03 P799 P873 P872 P1649 P1514 P1886
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth freshAt sourceAt rightAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain SameType)
open P965 (rimLen sideLen)
open P1793 (sd)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop} {T : List (ℕ × ℕ)} {k f : ℕ}

/-- The slots of the side number k at the state f, from the active slot on, without gaps. -/
structure Side (x : PalmSample) (n : S12.Address) (f k : ℕ) (T : List (ℕ × ℕ)) : Prop where
  alive : Alive x n
  rd : ∀ v b, (v, b) ∈ T → Dep x n f (sd k) b v ∧ Bd x n f v ∧ (k = 1 → ¬ IsT x n f v)
  fill : ∀ w b, (w, b) ∈ T → 0 < b → ∀ v g, On x n f (sd k) g v → sideLen x n f (sd k) < g + b → ∃ b', (v, b') ∈ T

/-- The whole rim. -/
def Whole (x : PalmSample) (n : S12.Address) (k : ℕ) (T : List (ℕ × ℕ)) : Prop := k = 0 ∧ ∀ v b, (v, b) ∈ T ↔ Rim x n b v

theorem reads (hx : c.Realized x P m) {i : ℕ} {r} (hi : (reqs c)[i]? = some r) (H : Alive x r.address) (hc : ¬ IsCentral r) (hb : ∀ a ε, r ≠ .bridge a ε) (hk : k = 0 ∨ k = 1)
    (hne : ∃ v b, (v, b) ∈ chartInterface x P c.key.requests m (i, false, k)) :
    Side x r.address (firstAt x P m (reqs c) i) k (chartInterface x P c.key.requests m (i, false, k)) ∨
      (∃ a, r = .terminal a .start) ∧ Whole x r.address k (chartInterface x P c.key.requests m (i, false, k)) := by
  have AA := adm_of hx.1
  have hv := AA.valid i r hi
  obtain ⟨v0, b0, h0⟩ := hne
  have go : r.isSweep = true ∨ isRing r = true → Side x r.address (firstAt x P m (reqs c) i) k (chartInterface x P c.key.requests m (i, false, k)) := by
    intro hr
    obtain ⟨U, G⟩ := P1801.gone_at hx hi hr hk
    refine ⟨G.alive, fun v b h => ?_, fun w b hw hb0 v g hv hg => ?_⟩
    · obtain ⟨-, -, g3, g4, g5⟩ := P1793.consumer_dep hx.1 hi hk h (by rintro a rfl; rcases hr with hr | hr <;> cases hr)
      rcases g5 with ⟨-, h⟩ | ⟨⟨a, ε, h⟩, -⟩
      · exact ⟨h, g4, g3⟩
      · exact (hb a ε h).elim
    · obtain ⟨gw, h1, h2, h3⟩ := G.mem w b hw (by omega)
      have h2 : gw + b = sideLen x r.address (firstAt x P m (reqs c) i) (sd k) := h2
      exact G.back (List.ne_nil_of_mem hw) v g hv (P1801.above G.alive G.lt G.next h1 hv (by omega) h3)
  cases r with
  | central a b => exact (hc ⟨_, _, rfl⟩).elim
  | fresh a => rw [P1647.interface_eq x P hi] at h0; simp [MosaicPiece.inputs, request_eq] at h0
  | bridge a ε => exact (hb a ε rfl).elim
  | sweep a t u => exact .inl (go (.inl rfl))
  | face a ε => exact .inl (go (.inr rfl))
  | chunk a ε t u => exact .inl (go (.inr rfl))
  | terminal a t =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
    change mosaicState x a (requestStep x P (mosaicRequests c.key.requests) m a t) = some z at hz
    have e := P1338.read_terminal hi k hz
    have e1 : firstAt x P m (reqs c) i = requestStep x P (mosaicRequests c.key.requests) m a t := by rw [firstAt_eq hi]; rfl
    rw [e1]
    change Side x a _ k _ ∨ _ ∧ Whole x a k _
    have hts : requestStep x P (mosaicRequests c.key.requests) m a t = 0 → t = .start := fun h => by
      by_contra h'
      have h4 := hv.2.2.2
      rw [request_eq] at h4
      have h5 : 0 < requestStep x P (mosaicRequests c.key.requests) m a t := h4.2 h'
      omega
    split_ifs at e with hf
    · refine .inr ⟨⟨a, by rw [hts hf.1]⟩, ?_⟩
      rcases hk with rfl | rfl
      swap
      · rw [e] at h0; simp at h0
      refine ⟨rfl, fun v b => ?_⟩
      have e : chartInterface x P c.key.requests m (i, false, 0) = z.disk.boundary.zipIdx := e
      rw [e, List.mk_mem_zipIdx_iff_getElem?]
      obtain ⟨d, hd⟩ := P865.caller_of hv (by rintro ⟨_, _, h⟩; cases h)
      have hd : mosaicCaller x a = some d := hd
      have hz0 := P874.requestState_zero hd
      rw [hf.1] at hz
      cases hz.symm.trans hz0
      exact ⟨fun h => ⟨d, hd, h⟩, fun ⟨d', h1, h2⟩ => by cases hd.symm.trans h1; exact h2⟩
    · left
      have cs : ∀ v b, (v, b) ∈ chartInterface x P c.key.requests m (i, false, k) ↔ (v, b) ∈ sideLabels z.frame (sd k) ∨ k = 0 ∧ v = z.frame.target ∧ b = z.frame.left.length + 1 := by
        intro v b
        rw [e]
        rcases hk with rfl | rfl
        · change (v, b) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx ↔ _
          rw [P1338.left_target]; simp [sd]
        · change (v, b) ∈ sideLabels z.frame .right ↔ _
          simp [sd]
      refine ⟨H, fun v b h => ?_, fun w b hw hb0 v g hv hg => ?_⟩
      · rcases (cs v b).1 h with h | ⟨rfl, rfl, rfl⟩
        · refine ⟨P1793.labels_dep hz h, ?_, fun _ => P1793.labels_target H hz h⟩
          rcases mem_sideLabels.1 h with ⟨-, rfl⟩ | ⟨g, -, h2⟩
          · exact IsA.bd H ⟨z, hz, rfl⟩
          · exact On.bd H ⟨z, hz, h2⟩
        · have hT : IsT x a (requestStep x P (mosaicRequests c.key.requests) m a t) z.frame.target := ⟨z, hz, rfl⟩
          exact ⟨.inr (.inl ⟨by rw [sideLen_eq hz]; simp [sd, SlotFrame.sideList], hT⟩), hT.bd H, by simp⟩
      · have hl := hv.len
        obtain ⟨z', h1, h2⟩ := hv
        cases hz.symm.trans h1
        refine ⟨(z.frame.sideList (sd k)).length - g, (cs _ _).2 (.inl (mem_sideLabels.2 (.inr ⟨g, ?_, h2⟩)))⟩
        rw [sideLen_eq hz] at hl; omega

/-! ### The two uses -/

theorem ds_sd (hk : k = 0 ∨ k = 1) : ds (sd k) = sgn k := by rcases hk with rfl | rfl <;> simp [ds, sd, sgn]

/-- A slot which comes from the other side is the crossing one. -/
theorem cross_of (H : Alive x (adr c t)) (hk : t.2.2 = 0 ∨ t.2.2 = 1) (hA : ¬ A) {y : (ℕ × ℕ) × (ℕ × ℕ)} {g : ℕ} (h : On x (adr c t) 0 (opp (sd t.2.2)) g y.1.1) : Cross c t A x y := by
  refine ⟨hA, ?_⟩
  rw [P1793.right_iff]
  rcases hk with hk | hk <;> simp only [hk, sd, opp, ite_true, one_ne_zero, ite_false, iff_true, iff_false] at h ⊢
  · exact ⟨g, h⟩
  · rintro ⟨g', h'⟩; cases (h.uniq H h').1

theorem on_rim (H : Alive x n) {σ : F14.Side} {g v : ℕ} (h : On x n 0 σ g v) : v ∈ rim x n := by
  obtain ⟨R, T, S, F⟩ := start_of H caller_valid
  cases σ
  · exact (P1805.rim_place ((F.left _ _).1 h).2).1
  · exact (P1805.rim_place ((F.right _ _).1 h).2).1

theorem pos_inj {v w : ℕ} (hv : v ∈ rim x n) (hw : w ∈ rim x n) (h : rimPos x n v = rimPos x n w) : v = w := by
  obtain ⟨p, hp⟩ := P1805.place_rim hv
  obtain ⟨q, hq⟩ := P1805.place_rim hw
  rw [(P1805.rim_place hp).2, (P1805.rim_place hq).2] at h
  obtain ⟨d, hd, h1⟩ := hp
  obtain ⟨d', hd', h2⟩ := hq
  cases hd.symm.trans hd'
  rw [show p = q by exact_mod_cast h] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem pos_mod {v w : ℕ} (hv : v ∈ rim x n) (hw : w ∈ rim x n) (h : ∃ i : ℤ, rimPos x n v = rimPos x n w + i * rimLen x n) : v = w := by
  refine pos_inj hv hw ?_
  have := pos_nonneg (x := x) (a := n) v
  have := pos_nonneg (x := x) (a := n) w
  have := pos_lt hv
  have := pos_lt hw
  exact small_mod (by omega) (by omega) (by omega) h

/-- **Between two slots of the consumer.** -/
theorem Side.between {f : ℕ} (S : Side x n f k T) (hk : k = 0 ∨ k = 1) {y w v by' bw : ℕ} (hy : (y, by') ∈ T) (hw : (w, bw) ∈ T) (ry : y ∈ rim x n) (rw' : w ∈ rim x n) (rv : v ∈ rim x n)
    (cy : ∀ g, 0 < f → ¬ On x n 0 (opp (sd k)) g y) (cw : ∀ g, 0 < f → ¬ On x n 0 (opp (sd k)) g w) {b : ℤ} (h1 : (by' : ℤ) < b) (h2 : b < bw)
    (hv : ∃ i : ℤ, rimPos x n v = rimPos x n w + sgn k * (b - bw) + i * rimLen x n) : ∃ b', (v, b') ∈ T := by
  have H := S.alive
  obtain ⟨dy, ly, ty⟩ := S.rd _ _ hy
  obtain ⟨dw, lw, tw⟩ := S.rd _ _ hw
  have rgw := dep_range dw
  obtain ⟨g, hg⟩ : ∃ g : ℕ, (g : ℤ) = sideLen x n f (sd k) - b := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨v', ov⟩ := on_exists (x := x) (n := n) (l := f) (s := sd k) (g := g) (by omega)
  obtain ⟨b', hb'⟩ := S.fill w bw hw (by omega) v' g ov (by omega)
  have Dy := (dep_zero H dy ly ry).resolve_right fun ⟨a1, _, _, a4⟩ => cy _ a1 a4
  have Dw := (dep_zero H dw lw rw').resolve_right fun ⟨a1, _, _, a4⟩ => cw _ a1 a4
  have ty' : ¬ IsT x n f y := fun h => by
    rcases dy with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨g', -, h'⟩
    · exact h'.not_t H h
    · omega
    · exact h'.not_t H h
  have ov0 := persist H dy Dy ty' (P1805.rim_bd ry) ov (by omega)
  have rv' := on_rim H ov0
  obtain ⟨i1, e1⟩ := dep_up H rv' (on_dep ov0)
  obtain ⟨i2, e2⟩ := dep_up H rw' Dw
  obtain ⟨i3, e3⟩ := up_pos (x := x) (n := n) v'
  obtain ⟨i4, e4⟩ := up_pos (x := x) (n := n) w
  obtain ⟨i, hi⟩ := hv
  rw [ds_sd hk] at e1 e2
  obtain rfl : v = v' := pos_mod rv rv' ⟨i + i4 + i2 - i1 - i3, by
    rw [hi, e4, e2, e3, e1, hg]; ring⟩
  exact ⟨b', hb'⟩

/-- **The slots between two common slots with equal values are common.** -/
theorem fill_common (F : First c s t a0 Z) (hW : Way a0 (adr c t :: l)) (hp : Ports s t) (hx : c.Realized x P m) (H : Alive x (adr c t)) (hb : ∀ a ε, (reqs c)[t.1]? ≠ some (.bridge a ε))
    (hA : A ↔ firstAt x P m (reqs c) t.1 = 0) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) (he : pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w)
    (cy : ¬ Cross c t A x y) (cw : ¬ Cross c t A x w) (hwt : ∀ b ∈ adr c t :: l, wt c t a0 Z A x y b = wt c t a0 Z A x w b) {v e : ℕ} (hv : (v, e) ∈ Src c s x P m) (h1 : y.1.2 < e) (h2 : e < w.1.2) :
    ∃ b, (v, b) ∈ chartInterface x P c.key.requests m t := by
  obtain ⟨rv, i, hi⟩ := way_fill F hp hx hy hw hv h1 h2 hW _ _ rfl .refl hwt
  have e0 : t = (t.1, false, t.2.2) := by rw [← hp.consumer]
  have ry := (way_rims F hp hx hW hy List.prefix_rfl).2 List.mem_cons_self
  have rw' := (way_rims F hp hx hW hw List.prefix_rfl).2 List.mem_cons_self
  obtain ⟨r, hr, hnc, ha, -, -, -, ty, -⟩ := comm_data hp hx hy
  obtain ⟨-, -, -, -, -, -, -, tw, -⟩ := comm_data hp hx hw
  have q1 := sgn_nat hp y
  have q2 := sgn_nat hp w
  rw [he] at q1
  rw [← ha] at H rv ry rw' hi
  rw [e0]
  have R := reads hx hr H hnc (fun a ε h => hb a ε (h ▸ hr)) hp.consumer_kind ⟨_, _, ty⟩
  obtain ⟨b, hbe⟩ : ∃ b : ℤ, sgn s.2.2 * ((e : ℤ) - w.1.2) = sgn t.2.2 * (b - w.2.2) := by
    rcases sgn_cases s.2.2 with h | h <;> rcases sgn_cases t.2.2 with h' | h' <;> rw [h, h']
    exacts [⟨w.2.2 + (e - w.1.2), by ring⟩, ⟨w.2.2 - (e - w.1.2), by ring⟩, ⟨w.2.2 - (e - w.1.2), by ring⟩, ⟨w.2.2 + (e - w.1.2), by ring⟩]
  have hbt : (y.2.2 : ℤ) < b ∧ b < w.2.2 ∨ (w.2.2 : ℤ) < b ∧ b < y.2.2 := by
    rcases sgn_cases s.2.2 with h | h <;> rcases sgn_cases t.2.2 with h' | h' <;> rw [h, h'] at hbe <;> rw [h, h'] at q1 q2 <;> omega
  rw [hbe] at hi
  rcases R with S | ⟨-, h0, W⟩
  · have cr : ∀ {y : (ℕ × ℕ) × (ℕ × ℕ)}, ¬ Cross c t A x y → ∀ g, 0 < firstAt x P m (reqs c) t.1 → ¬ On x r.address 0 (opp (sd t.2.2)) g y.1.1 := fun h g h0 hO =>
      h (cross_of (ha ▸ H) hp.consumer_kind (fun h => by have := hA.1 h; omega) (ha ▸ hO))
    rcases hbt with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact S.between hp.consumer_kind ty tw ry rw' rv (cr cy) (cr cw) b1 b2 ⟨i, hi⟩
    · obtain ⟨dy, ly, -⟩ := S.rd _ _ ty
      obtain ⟨dw, lw, -⟩ := S.rd _ _ tw
      have Dy := (dep_zero H dy ly ry).resolve_right fun ⟨a1, _, _, a4⟩ => cr cy _ a1 a4
      have Dw := (dep_zero H dw lw rw').resolve_right fun ⟨a1, _, _, a4⟩ => cr cw _ a1 a4
      obtain ⟨i1, e1⟩ := dep_up H ry Dy
      obtain ⟨i2, e2⟩ := dep_up H rw' Dw
      obtain ⟨i3, e3⟩ := up_pos (x := x) (n := r.address) y.1.1
      obtain ⟨i4, e4⟩ := up_pos (x := x) (n := r.address) w.1.1
      rw [ds_sd hp.consumer_kind] at e1 e2
      exact S.between hp.consumer_kind tw ty rw' ry rv (cr cw) (cr cy) b1 b2 ⟨i + i4 + i2 - i1 - i3, by rw [hi, e4, e2, e3, e1]; ring⟩
  · obtain ⟨d, hd, k1⟩ := id ((W _ _).1 ty)
    obtain ⟨d', hd', k2⟩ := id ((W _ _).1 tw)
    cases hd.symm.trans hd'
    have l1 := (List.getElem?_eq_some_iff.1 k1).1
    have l2 := (List.getElem?_eq_some_iff.1 k2).1
    obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = b' := ⟨b.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have k3 : Rim x r.address b' d.disk.boundary[b'] := ⟨d, hd, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨b', (W _ _).2 ?_⟩
    obtain ⟨r1, r2⟩ := P1805.rim_place k3
    rw [pos_mod rv r1 ⟨i, by rw [hi, (P1805.rim_place ((W _ _).1 tw)).2, r2, h0]; simp [sgn]⟩]
    exact k3

end CriticalFK.P2204
