import CriticalFK.P1682Value
import CriticalFK.P1682Elim

/-! P1682: **the limit of an item, seen from one caller**: at its own caller, at another caller which is not deeper, and for a slice of the central ring. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1682
open I01 S08 P965 P1153 P1374 P1513 P1645 P1680 P1681

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks} {n : S12.Address}

/-- Everything which is used at one sample. -/
structure Full (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  spot : Spot p ω h m
  elim : ∀ (A : S12.Address) (c : Lv) (C : Tree), (∀ q ∈ C.2, ¬ Below A q.1) →
    Elim h m (pathAt (p.limit ω) A) ((p.limit ω).sources (Encodable.encode A)) ((p.limit ω).perimeter A) (treeVal h m (p.limit ω) C) c
  place : ∀ n, (Item.target n).Ok p (ω, m) h → ∃ ε q f y, Place p ω h m n ε q f y
  own : OwnFree p (ω, m) h

theorem lowSum_append (w : S12.SidePath) (c c' : Lows) : lowSum h m w (c ++ c') = lowSum h m w c + lowSum h m w c' := by simp [lowSum]

theorem own_nil {e : ℤ} {x : Item} (hx : ¬ x.On h n) : ownOf h n e x = [] := by
  cases x with
  | sweep i s =>
    simp only [ownOf]
    split
    · rename_i n' t u hr
      exact ite_eq_right fun hn => hx ⟨_, hr, hn⟩
    · rfl
  | bridge i =>
    simp only [ownOf]
    split
    · rename_i n' ε hr
      exact ite_eq_right fun hn => hx ⟨_, hr, hn⟩
    · rfl
  | ring i =>
    simp only [ownOf]
    split
    · rename_i n' ε hr
      exact ite_eq_right fun hn => hx (.inl ⟨ε, by rw [hr, hn]⟩)
    · rename_i n' ε t u hr
      exact ite_eq_right fun hn => hx (.inr ⟨ε, t, u, by rw [hr, hn]⟩)
    · rfl
  | _ => rfl

theorem own_zero (w : S12.SidePath) (x : Item) : lowSum h m w (ownOf h n 0 x) = 0 := by
  have b : ∀ (e : ℤ) t, e = 0 → lowSum h m w (atBoth e t) = 0 := fun e t he => by simp [lowSum, atBoth, at1, he]
  cases x with
  | sweep i s =>
    simp only [ownOf]; split
    · split_ifs <;> simp [lowSum, at1]
    · simp [lowSum]
  | bridge i =>
    simp only [ownOf]; split
    · split_ifs
      · rw [lowSum_append, b _ _ rfl, b _ _ (by simp), add_zero]
      · simp [lowSum]
    · simp [lowSum]
  | ring i =>
    simp only [ownOf]; split
    · split_ifs
      · rw [lowSum_append, b _ _ rfl, b _ _ (by simp), add_zero]
      · simp [lowSum]
    · split_ifs
      · rw [lowSum_append, b _ _ (by simp), b _ _ (by simp), add_zero]
      · simp [lowSum]
    · simp [lowSum]
  | _ => simp [ownOf, lowSum]

/-- An item on the path of `n` is its own list of side readings, up to a constant. -/
theorem Spot.on_eq (S : Spot p ω h m) (e : ℤ) {x : Item} (hx : x.On h n) (hok : x.Ok p (ω, m) h) :
    ∃ d : ℤ, ∀ᶠ j in atTop, e * x.bare (p.finite j ω) (p.scale j) h m = lowsAt p ω h m n (ownOf h n e x) j + d := by
  cases x with
  | sweep i s =>
    obtain ⟨n', t, u, hr⟩ := hok
    obtain ⟨r, hr', hn⟩ := hx
    cases hr.symm.trans hr'
    obtain rfl : n' = n := hn
    refine ⟨0, .of_forall fun j => ?_⟩
    simp only [Item.bare, Item.num, ownOf, hr, ite_true]
    rw [show [at1 e s u, at1 (-e) s t] = [at1 e s u] ++ [at1 (-e) s t] from rfl, lows_append, lows_one, lows_one]
    ring
  | bridge i =>
    obtain ⟨n', ε, hr⟩ := hok
    obtain ⟨r, hr', hn⟩ := hx
    cases hr.symm.trans hr'
    obtain rfl : n' = n := hn
    refine ⟨-2 * e, .of_forall fun j => ?_⟩
    simp only [Item.bare, Item.num, ownOf, hr, ite_true]
    rw [lows_append, lows_both, lows_both]
    ring
  | ring i =>
    rcases hx with ⟨ε, hr⟩ | ⟨ε, t, u, hr⟩
    · refine ⟨2 * e, .of_forall fun j => ?_⟩
      simp only [Item.bare, Item.num, ownOf, hr, ite_true]
      rw [lows_append, lows_both, lows_both]
      ring
    · refine ⟨2 * (e * stopCoeff t u), (S.ring_both hr).mono fun j hj => ?_⟩
      simp only [Item.bare, ownOf, hr, ite_true]
      rw [lows_append, lows_both, lows_both, hj]
      ring
  | source n' => exact hx.elim
  | target n' => exact hx.elim

theorem zero_start (w : S12.SidePath) (c : Lows) :
    lowSum h m w ([at1 ((fun _ => 0 : F14.Side → ℤ) .left) .left .start, at1 ((fun _ => 0 : F14.Side → ℤ) .right) .right .start] ++ c) = lowSum h m w c := by
  simp [lowSum, at1]

/-- **The limit of an item at its caller.** -/
theorem own_val (S : Spot p ω h m) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) (hf : P873.Follows p ω n A) {ε q f f' : ℤ} {y : ℕ → ℤ}
    (hT : (Item.target n).Ok p (ω, m) h → Place p ω h m n ε q f y)
    (hs : Tendsto (fun j => (f : ℝ) * (sourceAt (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 (f' * (p.limit ω).sources (Encodable.encode A) * (p.limit ω).perimeter A)))
    {x : Item} (hok : x.Ok p (ω, m) h) (hx : x.On h n ∨ x = .source n ∨ x = .target n) (e : ℤ) : ∃ c g C, Own p ω h m n A ε f' e x c g C ∧ ∀ q ∈ C.2, dep q.1 < dep A := by
  obtain ⟨e1, e2⟩ := pathAt_eq hv
  have hP := S.site.ready.base.scale
  have dl : ∀ C : Tree, (∀ q ∈ C.2, dep q.1 < dep A) → ∀ q ∈ C.2, ¬ Below A q.1 := fun C hC q hq => not_below (hC q hq).le fun e => absurd (hC q hq) (by rw [e]; exact lt_irrefl _)
  rcases hx with hx | rfl | rfl
  · obtain ⟨d, hd⟩ := S.on_eq e hx hok
    refine ⟨fun _ => 0, 0, (0, []), ⟨by simp, ?_, ?_, ?_⟩, by simp⟩
    · rw [ite_eq_right fun h1 => by rw [h1] at hx; exact hx]; simp
    · rw [ite_eq_right fun h1 => by rw [h1] at hx; exact hx, ite_eq_right fun h1 => by rw [h1] at hx; exact hx]
    · have h1 := (lows_lim S.site hv hf (ownOf h n e x) own_cuts).add (tendsto_const_nhds (x := (d : ℝ)).div_atTop hP)
      refine (h1.congr' (hd.mono fun j hj => ?_)).trans_eq (congrArg 𝓝 ?_)
      · have : (e : ℝ) * (x.bare (p.finite j ω) (p.scale j) h m : ℝ) = lowsAt p ω h m n (ownOf h n e x) j + d := by exact_mod_cast hj
        rw [this, add_div]
      · rw [zero_start, e1]; simp [treeVal]
  · refine ⟨fun _ => 0, e, (0, []), ⟨by simp, ?_, ?_, ?_⟩, by simp⟩
    · rw [ite_eq_right (by simp)]; simp
    · rw [ite_eq_left rfl]
    · refine (((fresh_lim S hv hf hok.2).const_mul (e : ℝ)).congr fun j => ?_).trans_eq (congrArg 𝓝 ?_)
      · simp only [Item.bare, Item.num]; ring
      · rw [zero_start, e2]; simp [treeVal, ownOf, lowSum, mul_assoc]
  · obtain ⟨-, hy, h1⟩ := hT hok
    obtain ⟨C, hC, h2⟩ := above_lim S hf (y := fun j => e * y j) (hy.imp (fun ⟨d, hd⟩ => ⟨e * d, hd.mono fun j hj => by simp only [hj]⟩)
      fun ⟨n₁, H, hs⟩ => ⟨n₁, H, hs.zsmul e⟩)
    let c : F14.Side → ℤ := fun s => if s = .left then e * ε + e * q else e * q
    have cl : c .left = e * ε + e * q := by simp [c]
    have cr : c .right = e * q := by simp [c]
    refine ⟨c, e * f', C, ⟨dl C hC, ?_, ?_, ?_⟩, hC⟩
    · rw [ite_eq_left rfl, cl, cr]; ring
    · rw [ite_eq_right (by simp), ite_eq_left rfl]
    · have hn : Here p ω n := hok.2.mono fun j hj => Option.isSome_iff_exists.1 hj.1
      have h3 := (((lows_lim S.site hv hf _ (start_cuts (h := h) (n := n) c)).add (hs.const_mul (e : ℝ))).add h2).add
        (tendsto_const_nhds (x := (2 * e * q : ℝ)).div_atTop hP)
      refine (h3.congr' ?_).trans_eq (congrArg 𝓝 ?_)
      · filter_upwards [h1, rim_ev S.site.ready hn] with j h4 h5
        have h6 : lowsAt p ω h m n [at1 (c .left) .left .start, at1 (c .right) .right .start] j =
            c .left * sideLen (p.finite j ω) n 0 .left + c .right * sideLen (p.finite j ω) n 0 .right := by
          rw [show [at1 (c .left) .left .start, at1 (c .right) .right .start] = [at1 (c .left) .left .start] ++ [at1 (c .right) .right .start] from rfl,
            lows_append, lows_one, lows_one]
          rfl
        have h7 : Item.bare (p.finite j ω) (p.scale j) h m (.target n) = birthMarkValue (p.finite j ω) (targetKey (p.finite j ω) n) := rfl
        rw [h7, h4, h5.1, h6, cl, cr]
        push_cast; ring
      · rw [lowSum_append, e1]
        simp only [ownOf]
        simp [lowSum]; ring

theorem on_unique {n n' : S12.Address} {x : Item} (h1 : x.On h n) (h2 : x.On h n') : n = n' := by
  cases x with
  | sweep i s | bridge i => obtain ⟨r, q1, q2⟩ := h1; obtain ⟨r', q3, q4⟩ := h2; cases q1.symm.trans q3; exact q2.symm.trans q4
  | ring i =>
    rcases h1 with ⟨_, h1⟩ | ⟨_, _, _, h1⟩ <;> rcases h2 with ⟨_, h2⟩ | ⟨_, _, _, h2⟩ <;> cases h1.symm.trans h2 <;> rfl
  | _ => exact h1.elim

/-- The caller of an item, with its place in the limit tree. -/
def Owner (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (x : Item) (n A : S12.Address) : Prop :=
  (x.On h n ∨ x = .source n ∨ x = .target n) ∧ (∃ r ∈ mosaicRequests h, n <+: r.address) ∧ (∃ v, (p.limit ω).tree A = .inr v) ∧ P873.Follows p ω n A

/-- An item of ANOTHER caller which is not deeper is given. -/
theorem other_val (S : Spot p ω h m) (hT : ∀ n, (Item.target n).Ok p (ω, m) h → ∃ ε q f y, Place p ω h m n ε q f y) {A A' n' : S12.Address} {x : Item} (hok : x.Ok p (ω, m) h)
    (hO : Owner p ω h x n' A') (hd : dep A' ≤ dep A) (hA : A' ≠ A) (hn : n' ≠ n) (ε f' e : ℤ) : ∃ c g C, Own p ω h m n A ε f' e x c g C := by
  obtain ⟨hx, -, ⟨v, hv⟩, hf⟩ := hO
  obtain ⟨ε₁, q, f, y, h1⟩ : ∃ ε q f y, (Item.target n').Ok p (ω, m) h → Place p ω h m n' ε q f y := by
    by_cases h1 : (Item.target n').Ok p (ω, m) h
    · obtain ⟨ε, q, f, y, h2⟩ := hT n' h1; exact ⟨ε, q, f, y, fun _ => h2⟩
    · exact ⟨0, 0, 0, fun _ => 0, fun h2 => absurd h2 h1⟩
  obtain ⟨e1, e2⟩ := pathAt_eq hv
  obtain ⟨f₁, h2⟩ : ∃ f₁ : ℤ, Tendsto (fun j => (f : ℝ) * (sourceAt (p.finite j ω) n' : ℝ) / p.scale j) atTop
      (𝓝 (f₁ * (p.limit ω).sources (Encodable.encode A') * (p.limit ω).perimeter A')) := by
    rcases source_lim S.site hv hf with h2 | h2
    · exact ⟨0, tendsto_const_nhds.congr' (h2.mono fun j hj => by simp [hj])⟩
    · exact ⟨f, ((h2.const_mul (f : ℝ)).congr fun j => by ring).trans_eq (by rw [e2, mul_assoc])⟩
  obtain ⟨c, g, C, H, hC⟩ := own_val S hv hf h1 h2 hok hx e
  have no : ¬ x.On h n := fun h3 => by
    rcases hx with hx | rfl | rfl
    exacts [hn (on_unique hx h3), h3, h3]
  have no' : x ≠ .source n ∧ x ≠ .target n := by
    rcases hx with hx | rfl | rfl
    · constructor <;> rintro rfl <;> exact hx
    · exact ⟨fun h => hn (by injection h), by simp⟩
    · exact ⟨by simp, fun h => hn (by injection h)⟩
  refine ⟨fun _ => 0, 0, (C.1, (A', ([at1 (c .left) .left .start, at1 (c .right) .right .start] ++ ownOf h n' e x, g)) :: C.2), fun q hq => ?_, ?_, ?_, ?_⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact not_below hd hA
    · have := hC q hq
      exact not_below (this.le.trans hd) fun e => by rw [e] at this; omega
  · rw [ite_eq_right no'.2]; simp
  · rw [ite_eq_right no'.1, ite_eq_right no'.2]
  · refine H.lim.trans_eq (congrArg 𝓝 ?_)
    rw [zero_start, own_nil no]
    simp only [treeVal, List.map_cons, List.sum_cons, lvVal]
    rw [e2, e1]
    simp [lowSum]; ring

/-- A slice of the central ring is given. -/
theorem central_val (S : Spot p ω h m) {A : S12.Address} {x : Item} (hx : x.Central h) (ε f' e : ℤ) : ∃ c g C, Own p ω h m n A ε f' e x c g C := by
  cases x with
  | ring i =>
    obtain ⟨t, u, hr⟩ := hx
    refine ⟨fun _ => 0, 0, (e * stopCoeff t u, []), ⟨by simp, by simp, by simp, ?_⟩⟩
    refine ((S.site.ready.base.blue.const_mul ((e * stopCoeff t u : ℤ) : ℝ)).congr fun j => ?_).trans_eq (congrArg 𝓝 ?_)
    · simp only [Item.bare, hr, ringLen_central hr]; push_cast; ring
    · rw [zero_start]; simp [treeVal, ownOf, hr, lowSum]
  | _ => exact hx.elim

theorem zero_val (A : S12.Address) (x : Item) (ε f' : ℤ) : ∃ c g C, Own p ω h m n A ε f' 0 x c g C :=
  ⟨fun _ => 0, 0, (0, []), ⟨by simp, by simp, by simp, by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr (fun j => by simp) |>.trans_eq (congrArg 𝓝 ?_)
    rw [zero_start, own_zero]; simp [treeVal]⟩⟩

/-- A combination of items, seen from one caller. -/
theorem sum_val {A : S12.Address} {ε f' : ℤ} (l : List (ℤ × Item)) (hl : ∀ q ∈ l, ∃ c g C, Own p ω h m n A ε f' q.1 q.2 c g C) :
    ∃ (c : F14.Side → ℤ) (g : ℤ) (C : Tree), (∀ q ∈ C.2, ¬ Below A q.1) ∧ c .left - c .right = (l.map fun q => if q.2 = .target n then q.1 * ε else 0).sum ∧
      g = (l.map fun q => if q.2 = .source n then q.1 else if q.2 = .target n then q.1 * f' else 0).sum ∧
      Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.bare (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j).sum) atTop
        (𝓝 (lowSum h m (pathAt (p.limit ω) A) (own h n c l) + g * (p.limit ω).sources (Encodable.encode A) * (p.limit ω).perimeter A + treeVal h m (p.limit ω) C)) := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0, 0, (0, []), by simp, by simp, by simp, ?_⟩
    simp [own, lowSum, at1, treeVal]
  | cons q l ih =>
    obtain ⟨c, g, C, h1, h2, h3, h4⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨c', g', C', H⟩ := hl q List.mem_cons_self
    refine ⟨fun s => c' s + c s, g' + g, (C'.1 + C.1, C'.2 ++ C.2), fun r hr => (List.mem_append.1 hr).elim (H.up r) (h1 r), ?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, ← H.start, ← h2]; ring
    · rw [List.map_cons, List.sum_cons, ← H.src, ← h3]
    · refine ((H.lim.add h4).congr fun j => by rw [List.map_cons, List.sum_cons]).trans_eq (congrArg 𝓝 ?_)
      simp only [own, lowSum_append, List.flatMap_cons, treeVal, List.map_append, List.sum_append]
      simp only [lowSum, at1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring

end CriticalFK.P1682
#print axioms CriticalFK.P1682.sum_val
