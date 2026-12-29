import CriticalFK.P2144Two
import CriticalFK.P2144Room

/-! P2144: what is used of one entry which continues a list: its labels, their fate at the callers below it, and room for the births. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2144
open S08 I01 P1153 P1159 P1163 P1696 P1694 P1624 P1771
open P560 hiding below subtree rekey
open P1691 (side)
open P1879 (lim Neat)
open P1697 (Typ)

abbrev labs (v : S12.PrimaryNode) : ℕ → Unit ⊕ ℝ := v.2.2.2.2.2.2.2.1

/-- What is used of an entry with mode e and tree T, if it is not fresh. -/
structure Facts (e : EntryMode) (T : S12.PrimaryInput) : Prop where
  pos : ∀ j x, e.2.2.1 j = .inr x → x < 1 → 0 < x
  two : ∃ i j x y, e.2.2.1 i = .inr x ∧ e.2.2.1 j = .inr y ∧ x < 1 ∧ y < 1 ∧ x ≠ y
  near : ∀ a v, T a = .inr v → P2046.Old T a → ∀ j x, e.2.2.1 j = .inr x → x < 1 → ∃ δ : ℝ, 0 < δ ∧
    ∀ l y, e.2.2.1 l = .inr y → y < 1 → |x - y| ≤ δ → onRim (labs v j) = onRim (labs v l)
  seen : ∀ a v, T a = .inr v → P2046.Old T a → ∃ j, onRim (labs v j) = true ∧ onRim (e.2.2.1 j) = true
  room : ∀ a v, T a = .inr v → Room (path v) (life v)

theorem onRim_iff {t : S12.PrimaryInput} {a : S12.Address} {v} (hv : t a = .inr v) (j : ℕ) : onRim (labs v j) = true ↔ Present t a j := by
  unfold Present labelAt
  rw [hv]
  change onRim (v.2.2.2.2.2.2.2.1 j) = true ↔ (v.2.2.2.2.2.2.2.1 j).elim (fun _ => (1 : ℝ)) id < 1
  cases v.2.2.2.2.2.2.2.1 j <;> simp [onRim]

theorem onRim_same {t : S12.PrimaryInput} {a : S12.Address} {v} (hv : t a = .inr v) {j l : ℕ} (h : Present t a j ↔ Present t a l) :
    onRim (labs v j) = onRim (labs v l) := by
  rw [Bool.eq_iff_iff, onRim_iff hv, onRim_iff hv]; exact h

theorem seen_of {e : EntryMode} {T : S12.PrimaryInput} (h : EntryOK e T) (he : e.1 = false) {a v} (hv : T a = .inr v) (ho : P2046.Old T a) :
    ∃ j, onRim (labs v j) = true ∧ onRim (e.2.2.1 j) = true := by
  obtain ⟨k, r, ⟨h1, h2, h3, -⟩, -⟩ := h.first a v hv
  exact ⟨k, by simp [labs, h1, onRim, h3], h.keep he a v hv ho k r h1 h2 h3⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem two_labels (T : Typ p ω) (hN : ∀ s, Neat (lim p ω s)) (l : S12.Address) :
    ∃ i i', i ≠ i' ∧ Present (p.limit ω).tree l i ∧ Present (p.limit ω).tree l i' := by
  obtain ⟨s, a, rfl⟩ := P1691.exists_side l
  obtain ⟨b, hb⟩ := exists_born T s a
  obtain ⟨m, hm, -⟩ := (hN s).labels.target a
  obtain ⟨i, i', -, h1, h2, h3⟩ := (hN s).sharp a b hb m
  have here : ∀ i, P1691.Here (lim p ω s) a i → Present (p.limit ω).tree (S48.sideAddress s a) i := fun i h => by
    unfold Present; rw [P1691.lab_eq]; exact h
  rcases h3 with ⟨k1, -, k2⟩ | ⟨-, k, -⟩
  · exact ⟨i, i', fun h => absurd (h1.trans h2) (by rw [h]; exact lt_irrefl _), here _ k1, here _ k2⟩
  · exact absurd hm k

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

/-- **An entry which stands at a node.** -/
theorem subtree_facts (r : Run c P x m t C) (K : Known t) (hF : ∀ s, Fair (side t s)) {l : S12.Address}
    (h2 : ∃ i i', i ≠ i' ∧ Present t l i ∧ Present t l i') {e : EntryMode} {u : S12.PrimaryNode} (hu : t l = .inr u) (he : e.2.2.1 = labs u)
    (hok : EntryOK e (subtree l t)) (h0 : e.1 = false) : Facts e (subtree l t) := by
  have hL := r.fine.extra.labels
  have lab : ∀ {j x}, e.2.2.1 j = .inr x → labelAt t l j = x := fun h => label_of hu (by rw [he] at h; exact h)
  refine ⟨fun j x hj hx => ?_, ?_, fun a v hv ho j x hj hx => ?_, fun a v hv ho => seen_of hok h0 hv ho, fun a v hv => ?_⟩
  · rw [← lab hj]; exact hL.pos l j (by unfold Present; rw [lab hj]; exact hx)
  · obtain ⟨i, i', h, h3, h4⟩ := h2
    refine ⟨i, i', _, _, by rw [he]; exact of_present hu h3, by rw [he]; exact of_present hu h4, h3, h4, fun h' => h (hL.inj l i i' h3 h')⟩
  · obtain ⟨v', hv', rfl⟩ := rekey_inr hv
    have hc : ∀ c, c ≠ [] → c <+: a → Inherits t (below l c) := fun c h1 h2 => by
      have h3 := ho c.length h2.length_le
      rw [List.prefix_iff_eq_take.1 h2 |>.symm, subtree, rekey_source] at h3
      obtain ⟨w, hw, -⟩ := r.fine.good.node (below l c)
      exact ⟨by rw [hw]; rfl, h3⟩
    obtain ⟨n, hn⟩ := loc_tree hF l a hc (j := j) (by unfold Present; rw [lab hj]; exact hx)
    refine ⟨1 / ((n : ℝ) + 1) / 2, by positivity, fun i y hi hy hd => ?_⟩
    refine onRim_same hv' (hn i (by unfold Present; rw [lab hi]; exact hy) ?_)
    rw [lab hj, lab hi]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · obtain ⟨v', hv', rfl⟩ := rekey_inr hv
    have := node_room r K hv'
    exact this

end

section
variable {c : FiniteChartCode} {N : ℕ} {m : MosaicMarks} {C : ChartCut c}
    {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- The signed distance from the target is the difference of the labels, up to whole numbers. -/
theorem gap_int (t : S12.PrimaryInput) (a : S12.Address) (v : S12.PrimaryNode) (j : ℕ) : ∃ z : ℤ, labelAt t a j - labelAt t a (aim t a) = gap t a v j + z := by
  unfold gap
  split_ifs
  · refine ⟨-⌊labelAt t a (aim t a) - labelAt t a j⌋, ?_⟩
    rw [Int.fract]; push_cast; ring
  · exact ⟨⌊labelAt t a j - labelAt t a (aim t a)⌋, by rw [Int.fract]; ring⟩

/-- **The entry of a stopped caller.** -/
theorem site_facts (T : Typ p ω) (H : P1878.Hold p ω) (hF : ∀ s, Fair (side (p.limit ω).tree s))
    (S : Site c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) (p.limit ω).tree C i e s a v b ι θ)
    (K : Known (p.limit ω).tree) (hv : Level (seen ((p.limit ω).tree a)))
    (hg : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutSign c x P m b ι = terminalSign x (piece c x P m i (.terminal e s))) :
    Facts (C.2.1 b ι) (C.2.2 b ι) := by
  have hN : ∀ s, Neat (lim p ω s) := fun s => (hF s).neat
  have hL := S.ctx.run.fine.extra.labels
  have hok := site_ok S K hv hg
  obtain ⟨w, hw, -⟩ := S.root
  have hu0 := sides_pos S K hw 0
  have hu := add_pos hu0 (sides_pos S K hw 1)
  obtain ⟨l1, -⟩ := S.labels hw hu
  set t := (p.limit ω).tree with ht
  set A := After c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) e s a
  set u := path w 0
  have hm := S.mode hg hw
  have h0 : (C.2.1 b ι).1 = false := by rw [hm]
  have hlab : (C.2.1 b ι).2.2.1 = labs w := by rw [hm]
  have hT : 0 < tot (path v) 0 := (node_good S.ctx.run S.ctx.node).start
  -- labels on the rim are kept
  have kept : ∀ {j x}, labs w j = .inr x → x < 1 → Keeps t a A j ∧ x = place t a v u j := fun {j x} h1 h2 => by
    have h3 : labs w j = _ := l1 j
    rw [h1] at h3
    have h3 := Sum.inr.inj h3
    by_cases hk : Keeps t a A j
    · exact ⟨hk, by rw [h3, ite_eq_left hk]⟩
    · rw [ite_eq_right hk] at h3; linarith
  have small : ∀ {j}, Keeps t a A j → labs w j = .inr (place t a v u j) ∧ place t a v u j < 1 := fun {j} hk => by
    refine ⟨(l1 j).trans (by rw [ite_eq_left hk]), ?_⟩
    by_cases hj : j = aim t a
    · unfold place
      rw [hj, gap_aim hL, zero_mul, add_zero, div_lt_one hu]
      linarith [sides_pos S K hw 1]
    · exact place_lt S K hv hw hk hj
  have diff : ∀ j l, (place t a v u j - place t a v u l) * (u 0 + u 1) = (gap t a v j - gap t a v l) * tot (path v) 0 := fun j l => by
    unfold place; field_simp; ring
  -- labels at close places
  have close : ∀ {j}, Present t a j → ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ l, Present t a l → |place t a v u j - place t a v u l| ≤ δ →
      |labelAt t a j - labelAt t a l| < η := fun {j} hj η hη => by
    have p1 := hL.pos a j hj
    have p2 : labelAt t a j < 1 := hj
    set κ := min η (min (labelAt t a j) (1 - labelAt t a j))
    have hκ : 0 < κ := lt_min hη (lt_min p1 (by linarith))
    refine ⟨κ * tot (path v) 0 / (u 0 + u 1) / 2, by positivity, fun l hl hd => ?_⟩
    have q1 := hL.pos a l hl
    have q2 : labelAt t a l < 1 := hl
    have h1 : |gap t a v j - gap t a v l| < κ := by
      have h2 : |place t a v u j - place t a v u l| * (u 0 + u 1) = |gap t a v j - gap t a v l| * tot (path v) 0 := by
        rw [← abs_of_pos hu, ← abs_mul, diff, abs_mul, abs_of_pos hT]
      have h3 : |gap t a v j - gap t a v l| * tot (path v) 0 ≤ κ / 2 * tot (path v) 0 := by
        rw [← h2]
        calc _ ≤ κ * tot (path v) 0 / (u 0 + u 1) / 2 * (u 0 + u 1) := mul_le_mul_of_nonneg_right hd hu.le
          _ = _ := by field_simp
      linarith [le_of_mul_le_mul_right h3 hT]
    obtain ⟨z, hz⟩ := gap_int t a v j
    obtain ⟨z', hz'⟩ := gap_int t a v l
    have e1 : labelAt t a j - labelAt t a l = gap t a v j - gap t a v l + ((z - z' : ℤ) : ℝ) := by push_cast; linarith
    have k1 : κ ≤ labelAt t a j := (min_le_right _ _).trans (min_le_left _ _)
    have k2 : κ ≤ 1 - labelAt t a j := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_lt] at h1
    have z1 : ((z - z' : ℤ) : ℝ) < 1 := by linarith
    have z2 : (-1 : ℝ) < ((z - z' : ℤ) : ℝ) := by linarith
    have z3 : z - z' = 0 := by
      have : z - z' < 1 := by exact_mod_cast z1
      have : -1 < z - z' := by exact_mod_cast z2
      omega
    rw [e1, z3, Int.cast_zero, add_zero, abs_lt]
    have := min_le_left η (min (labelAt t a j) (1 - labelAt t a j))
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine ⟨fun j x hj hx => ?_, ?_, fun l v' hy ho j x hj hx => ?_, fun l y hy ho => seen_of hok h0 hy ho, fun l y hy => ?_⟩
  · rw [hlab] at hj
    exact label_pos T H hN S hw hj (kept hj hx).1
  · obtain ⟨l, l', h1, h2, h3⟩ := keeps_two T H hN S
    refine ⟨l, l', _, _, by rw [hlab]; exact (small h2).1, by rw [hlab]; exact (small h3).1, (small h2).2, (small h3).2, fun h => ?_⟩
    have h4 := diff l l'
    rw [h, sub_self, zero_mul] at h4
    have h5 := (mul_eq_zero.1 h4.symm).resolve_right hT.ne'
    obtain ⟨z, hz⟩ := gap_int t a v l
    obtain ⟨z', hz'⟩ := gap_int t a v l'
    exact label_apart hL h2.1 h3.1 h1 (z - z') (by push_cast; linarith)
  · rw [hlab] at hj ⊢
    cases l with
    | nil =>
      cases hw.symm.trans hy
      refine ⟨1, one_pos, fun l y hl hy _ => ?_⟩
      rw [hj, hl]; simp [onRim, hx, hy]
    | cons q l =>
      obtain ⟨hk, rfl⟩ := kept hj hx
      have hsub : ∀ l, rekey (Encodable.encode l) (C.2.2 b ι (q :: l)) = rekey (Encodable.encode l) (t (below a (Nat.nth A q :: l))) := fun l => by
        have h1 := congrFun (kids S q) l
        have h2 : below (P873.child a (Nat.nth A q)) l = below a (Nat.nth A q :: l) := by
          unfold below P873.child
          cases a <;> simp
        have h1 : rekey (Encodable.encode l) (C.2.2 b ι (q :: l)) = rekey (Encodable.encode l) (t (below (P873.child a (Nat.nth A q)) l)) := by
          simpa only [subtree, below, List.cons_ne_nil, ite_false, List.singleton_append] using h1
        rw [h1, h2]
      obtain ⟨y', q1, q2⟩ := (rekey_same (hsub l)).2.2.2 _ hy
      have hc : ∀ d, d ≠ [] → d <+: Nat.nth A q :: l → Inherits t (below a d) := fun d h1 h2 => by
        obtain ⟨d', rfl, h3⟩ : ∃ d', d = Nat.nth A q :: d' ∧ d' <+: l := by
          cases d with
          | nil => exact absurd rfl h1
          | cons q' d' => obtain ⟨rfl, h3⟩ := List.cons_prefix_cons.1 h2; exact ⟨d', rfl, h3⟩
        have h4 := ho (d'.length + 1) (by simpa using h3.length_le)
        rw [List.take_succ_cons, ← List.prefix_iff_eq_take.1 h3, (rekey_same (hsub d')).2.2.1] at h4
        obtain ⟨w', hw', -⟩ := S.ctx.run.fine.good.node (below a (Nat.nth A q :: d'))
        exact ⟨by rw [hw']; rfl, h4⟩
      obtain ⟨n, hn⟩ := loc_tree hF a (Nat.nth A q :: l) hc hk.1
      obtain ⟨δ, h1, h2⟩ := close hk.1 (1 / ((n : ℝ) + 1)) (by positivity)
      refine ⟨δ, h1, fun j' y hj' hy hd => ?_⟩
      obtain ⟨hk', rfl⟩ := kept hj' hy
      have e1 : labs v' = labs y' := by change v'.2.2.2.2.2.2.2.1 = y'.2.2.2.2.2.2.2.1; rw [q2]
      rw [e1]
      exact onRim_same q1 (hn j' hk'.1 (h2 j' hk'.1 hd))
  · cases l with
    | nil => cases hw.symm.trans hy; exact site_room S K hw
    | cons q l =>
      have h1 := congrFun (kids S q) l
      have h1 : rekey (Encodable.encode l) (C.2.2 b ι (q :: l)) = rekey (Encodable.encode l) (t (below (P873.child a (Nat.nth A q)) l)) := by
        simpa only [subtree, below, List.cons_ne_nil, ite_false, List.singleton_append] using h1
      obtain ⟨y', q1, q2⟩ := (rekey_same h1).2.2.2 y hy
      have h2 := node_room S.ctx.run K q1
      have e1 : path y = path y' := by change y.2.2.2.2.2.2.1 = y'.2.2.2.2.2.2.1; rw [q2]
      have e2 : life y = life y' := by change y.2.2.2.2.1 = y'.2.2.2.2.1; rw [q2]
      rw [e1, e2]; exact h2

end
end CriticalFK.P2144
#print axioms CriticalFK.P2144.site_facts
