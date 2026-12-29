import CriticalFK.P2115Base
import CriticalFK.P1989Rim

/-! P2115: a label on the rim of a caller, after `P1989Rim`. `RimLoc`, `RimPair`: which marked places a label is in front of, and the order of two labels, settle. For a reader both follow from the first frame
(`Loc`, `Pair`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2115
open I01 S08 P965 P873 P1514 P1649
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex place_cls on_left on_right)

theorem Settles.cases {ι : Type} {F : Filter ι} {c p : ι → Prop} (hc : Settles F c) (h1 : (∀ᶠ j in F, c j) → Settles F p)
    (h2 : (∀ᶠ j in F, ¬ c j) → Settles F p) : Settles F p := hc.elim h1 h2

variable (W : World)

/-- What settles for a label at a cut, whether its own place is marked or not. -/
structure Loc (n : W.ι → S12.Address) (t : W.ι → ℕ) (v : W.ι → ℕ) : Prop where
  act : Settles W.F fun j => IsA (W.x j) (n j) (t j) (v j)
  tgt : Settles W.F fun j => IsT (W.x j) (n j) (t j) (v j)
  on : ∀ s y, W.HP n s t y → Settles W.F fun j => ∃ g : ℕ, (g : ℤ) < y j ∧ On (W.x j) (n j) (t j) s g (v j)

/-- The order of two labels on each side settles. -/
def Pair (n : W.ι → S12.Address) (t : W.ι → ℕ) (v v' : W.ι → ℕ) : Prop := ∀ s, Settles W.F fun j =>
  ∃ g g', g < g' ∧ On (W.x j) (n j) (t j) s g (v j) ∧ On (W.x j) (n j) (t j) s g' (v' j)

/-- Which marked places a label stands in front of settles. -/
def RimLoc (n : W.ι → S12.Address) (v : W.ι → ℕ) : Prop := ∀ y, W.RP n y → Settles W.F fun j => ∃ p : ℕ, (p : ℤ) < y j ∧ Rim (W.x j) (n j) p (v j)

/-- The order of two labels on the rim settles. -/
def RimPair (n : W.ι → S12.Address) (v v' : W.ι → ℕ) : Prop := Settles W.F fun j => ∃ p p', p < p' ∧ Rim (W.x j) (n j) p (v j) ∧ Rim (W.x j) (n j) p' (v' j)

variable {W} {n : W.ι → S12.Address} {s : F14.Side} {y y' : W.ι → ℤ} {t u : W.ι → ℕ} {v v' : W.ι → ℕ}

variable (W) in
/-- `v` is in the class `k` on the rim of the reader `n`. -/
def Cl (n : W.ι → S12.Address) (k : Fin 6) (v : W.ι → ℕ) (j : W.ι) : Prop := ∃ (p : ℕ) (g : ℤ), Rim (W.x j) (n j) p (v j) ∧
  P1649.Num k (rimLen (W.x j) (n j)) (targetAt (W.x j) (n j)) (sourceAt (W.x j) (n j)) (sideLen (W.x j) (n j) 0 .left) (sideLen (W.x j) (n j) 0 .right) g p ∧ Lab6 k (W.x j) (n j) (v j) g

theorem Ctx.bounds (C : Ctx W) (hn : W.Rd n) : ∀ᶠ j in W.F, 0 ≤ targetAt (W.x j) (n j) ∧ targetAt (W.x j) (n j) < rimLen (W.x j) (n j) ∧
    0 ≤ sourceAt (W.x j) (n j) ∧ sourceAt (W.x j) (n j) < rimLen (W.x j) (n j) := by
  filter_upwards [C.first hn] with j ⟨_, R, T, S, F⟩
  have := F.hT; have := F.hS
  rw [F.tgt_eq, F.rim_eq, F.src_eq]; omega

/-- The target, as a height on the left side of the first frame, and the root, as a height on the right side. -/
theorem Ctx.target (C : Ctx W) (hn : W.Rd n) : W.HP n .left (fun _ => 0) (fun j => targetAt (W.x j) (n j)) ∧
    W.HP n .right (fun _ => 0) (fun j => rimLen (W.x j) (n j) - targetAt (W.x j) (n j) - 1) := by
  have hk := C.caller n hn
  have b := C.bounds hn
  have h0 := C.rp_const hk 0
  refine ⟨?_, C.hp_congr (C.hp_right hn (C.rp_full hk) (b.mono fun j h => ⟨h.2.1, le_rfl⟩)) (.of_forall fun j => by ring)⟩
  rcases C.rp_lt hk h0 (C.rp_tgt hn) with q | q
  · exact C.hp_congr (C.hp_add (C.hp_left hn h0 (q.mono fun j q => ⟨le_rfl, q⟩)) 1) (.of_forall fun j => by ring)
  · exact C.hp_congr (C.hp_const hn (C.start n hn) 0) ((q.and b).mono fun j ⟨q, h⟩ => by omega)

theorem Loc.sideS (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (L : Loc W n t v) (s : F14.Side) :
    Settles W.F fun j => ∃ g, On (W.x j) (n j) (t j) s g (v j) :=
  (L.on s _ (C.hp_side hn ht s)).congr (.of_forall fun j => ⟨fun ⟨g, h⟩ => ⟨g, by exact_mod_cast h.len, h⟩, fun ⟨g, _, h⟩ => ⟨g, h⟩⟩)

theorem cl_settles (C : Ctx W) (hn : W.Rd n) (L : Loc W n (fun _ => 0) v) (k : Fin 6) : Settles W.F (Cl W n k v) := by
  have F := C.first hn
  have l0 := L.on .left _ (C.target hn).1
  have r0 := L.on .right _ (C.target hn).2
  have l1 := L.sideS C hn (C.start n hn) .left
  have r1 := L.sideS C hn (C.start n hn) .right
  fin_cases k
  · refine L.tgt.congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, b, d⟩ => d, fun d => ⟨T, 0, (F.tgt _).1 d, ?_, d⟩⟩)
    simp only [P1649.Num, F.tgt_eq]
  · refine L.act.congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, b, d⟩ => d, fun d => ⟨S, 0, (F.act _).1 d, ?_, d⟩⟩)
    simp only [P1649.Num, F.src_eq]
  · refine l0.congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, ⟨b1, b2, b3⟩, k, e, d⟩ => ⟨k, by omega, d⟩, fun ⟨g, e, d⟩ => ?_⟩)
    obtain ⟨p, q1, q2⟩ := on_left F H d
    have : g < sideLen (W.x j) (n j) 0 .left := d.len
    rw [F.tgt_eq] at e
    refine ⟨p, g, q1, ?_, g, rfl, d⟩
    simp only [P1649.Num, F.tgt_eq]; omega
  · refine (l1.and l0.not).congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, ⟨b1, b2, b3⟩, k, e, d⟩ => ⟨⟨k, d⟩, fun ⟨k', e', d'⟩ => ?_⟩, fun ⟨⟨g, d⟩, e⟩ => ?_⟩)
    · have := (d.uniq H d').2; have := F.lt a; have := F.rim_eq; omega
    · obtain ⟨p, q1, q2⟩ := on_left F H d
      have : g < sideLen (W.x j) (n j) 0 .left := d.len
      refine ⟨p, g, q1, ?_, g, rfl, d⟩
      have : ¬ g < T := fun h => e ⟨g, by rw [F.tgt_eq]; exact_mod_cast h, d⟩
      simp only [P1649.Num, F.tgt_eq, F.rim_eq]; omega
  · refine r0.congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, ⟨b1, b2, b3⟩, k, e, d⟩ => ⟨k, ?_, d⟩, fun ⟨g, e, d⟩ => ?_⟩)
    · have := F.lt a; have := F.rim_eq; omega
    · obtain ⟨p, q1, q2⟩ := on_right F H d
      have : g < sideLen (W.x j) (n j) 0 .right := d.len
      rw [F.tgt_eq, F.rim_eq] at e
      refine ⟨p, g, q1, ?_, g, rfl, d⟩
      simp only [P1649.Num, F.tgt_eq]; omega
  · refine (r1.and r0.not).congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, ⟨b1, b2, b3⟩, k, e, d⟩ => ⟨⟨k, d⟩, fun ⟨k', e', d'⟩ => ?_⟩, fun ⟨⟨g, d⟩, e⟩ => ?_⟩)
    · have := (d.uniq H d').2; omega
    · obtain ⟨p, q1, q2⟩ := on_right F H d
      have : g < sideLen (W.x j) (n j) 0 .right := d.len
      refine ⟨p, g, q1, ?_, g, rfl, d⟩
      have : ¬ T + 1 + g < R := fun h => e ⟨g, by rw [F.tgt_eq, F.rim_eq]; omega, d⟩
      simp only [P1649.Num, F.tgt_eq, F.rim_eq]; omega

/-- The class of a label settles, if it is on the rim. -/
theorem cl_cases (C : Ctx W) (hn : W.Rd n) (L : Loc W n (fun _ => 0) v) :
    (∀ᶠ j in W.F, ∀ p, ¬ Rim (W.x j) (n j) p (v j)) ∨ ∃ k, ∀ᶠ j in W.F, Cl W n k v j := by
  by_cases hc : ∃ k, ∀ᶠ j in W.F, Cl W n k v j
  · exact .inr hc
  · refine .inl ?_
    have : ∀ᶠ j in W.F, ∀ k, ¬ Cl W n k v j := eventually_all.2 fun k => (cl_settles C hn L k).resolve_left fun h => hc ⟨k, h⟩
    filter_upwards [this, C.first hn] with j a ⟨H, R, T, S, F⟩ p hp
    obtain ⟨k, g, d1, d2⟩ := place_cls F hp
    exact a k ⟨p, g, hp, by rw [F.rim_eq, F.tgt_eq, F.src_eq]; exact d1, d2⟩

/-- **From the first frame to the rim.** -/
theorem Loc.rim (C : Ctx W) (hn : W.Rd n) (L : Loc W n (fun _ => 0) v) : RimLoc W n v := by
  intro y hy
  have hk := C.caller n hn
  have F := C.first hn
  have hT := C.rp_tgt hn
  have hR := C.rp_full hk
  rcases cl_cases C hn L with q | ⟨k, q⟩
  · exact .inr (q.mono fun j q ⟨p, _, h⟩ => q p h)
  have sp : ∀ {j : W.ι} {s : F14.Side} {k : ℕ} {z : ℤ}, Alive (W.x j) (n j) → On (W.x j) (n j) 0 s k (v j) → ((∃ g : ℕ, (g : ℤ) < z ∧ On (W.x j) (n j) 0 s g (v j)) ↔ (k : ℤ) < z) :=
    fun H d => ⟨fun ⟨g, h1, h2⟩ => (d.uniq H h2).2 ▸ h1, fun h => ⟨_, h, d⟩⟩
  -- a place in front of an interval, behind it, or in it
  have three : ∀ {q' : W.ι → Prop} {A B : W.ι → ℤ}, W.RP n A → W.RP n B → (∀ᶠ j in W.F, y j ≤ A j → ¬ q' j) → (∀ᶠ j in W.F, B j ≤ y j → q' j) →
      ((∀ᶠ j in W.F, A j < y j ∧ y j < B j) → Settles W.F q') → Settles W.F q' := fun hA hB a c m =>
    (C.rp_lt hk hA hy).cases (fun h1 => (C.rp_lt hk hy hB).cases (fun h2 => m (h1.and h2)) fun h2 => .inl ((h2.and c).mono fun j h => h.2 (not_lt.1 h.1)))
      fun h1 => .inr ((h1.and a).mono fun j h => h.2 (not_lt.1 h.1))
  have h1 := C.rp_const hk (-1)
  -- the place p of the label is compared with y
  let q' : W.ι → Prop := fun j => ∃ p : ℕ, (p : ℤ) < y j ∧ Rim (W.x j) (n j) p (v j)
  have e : ∀ᶠ j in W.F, Alive (W.x j) (n j) ∧ rimLen (W.x j) (n j) = sideLen (W.x j) (n j) 0 .left + sideLen (W.x j) (n j) 0 .right + 2 ∧ ∃ (p : ℕ) (g : ℤ), (q' j ↔ (p : ℤ) < y j) ∧ (p : ℤ) < rimLen (W.x j) (n j) ∧
      P1649.Num k (rimLen (W.x j) (n j)) (targetAt (W.x j) (n j)) (sourceAt (W.x j) (n j)) (sideLen (W.x j) (n j) 0 .left) (sideLen (W.x j) (n j) 0 .right) g p ∧ Lab6 k (W.x j) (n j) (v j) g := by
    filter_upwards [q, F] with j ⟨p, g, a, b, d⟩ ⟨H, R, T, S, F⟩
    exact ⟨H, by have := F.len; have := F.rim_eq; omega, p, g, ⟨fun ⟨p', h1, h2⟩ => rim_inj h2 a ▸ h1, fun h => ⟨p, h, a⟩⟩, P1989.rim_len a, b, d⟩
  change Settles W.F q'
  fin_cases k
  · exact (C.rp_lt hk hT hy).congr (e.mono fun j ⟨_, len, p, g, e, _, b, _⟩ => by change (p : ℤ) = _ at b; rw [e, b])
  · exact (C.rp_lt hk (C.rp_src hn) hy).congr (e.mono fun j ⟨_, len, p, g, e, _, b, _⟩ => by change (p : ℤ) = _ at b; rw [e, b])
  · refine three h1 hT ?_ ?_ fun m => ?_
    · exact e.mono fun j ⟨_, len, p, g, e, _⟩ h => by rw [e]; omega
    · exact e.mono fun j ⟨_, len, p, g, e, _, ⟨b1, b2, b3⟩, _⟩ h => by rw [e]; omega
    · refine (L.on .left _ (C.hp_add (C.hp_left hn hy (m.mono fun j h => by omega)) 1)).not.congr (e.mono fun j ⟨H, len, p, g, e, _, ⟨b1, b2, b3⟩, k, e', d⟩ => ?_)
      rw [e, sp H d]; omega
  · refine three hT hR ?_ ?_ fun m => ?_
    · exact e.mono fun j ⟨_, len, p, g, e, _, ⟨b1, b2, b3⟩, _⟩ h => by rw [e]; omega
    · exact e.mono fun j ⟨_, len, p, g, e, _⟩ h => by rw [e]; omega
    · refine (L.on .left _ (C.hp_add (C.hp_left' hn hy m) 1)).not.congr (e.mono fun j ⟨H, len, p, g, e, _, ⟨b1, b2, b3⟩, k, e', d⟩ => ?_)
      rw [e, sp H d]; omega
  · refine three hT hR ?_ ?_ fun m => ?_
    · exact e.mono fun j ⟨_, len, p, g, e, _, ⟨b1, b2, b3⟩, _⟩ h => by rw [e]; omega
    · exact e.mono fun j ⟨_, len, p, g, e, _⟩ h => by rw [e]; omega
    · refine (L.on .right _ (C.hp_right hn hy (m.mono fun j h => ⟨h.1, h.2.le⟩))).congr (e.mono fun j ⟨H, len, p, g, e, _, ⟨b1, b2, b3⟩, k, e', d⟩ => ?_)
      rw [e, sp H d]; omega
  · refine three h1 hT ?_ ?_ fun m => ?_
    · exact e.mono fun j ⟨_, len, p, g, e, _⟩ h => by rw [e]; omega
    · exact e.mono fun j ⟨_, len, p, g, e, _, ⟨b1, b2, b3⟩, _⟩ h => by rw [e]; omega
    · refine (L.on .right _ (C.hp_right' hn hy (m.mono fun j h => by omega))).congr (e.mono fun j ⟨H, len, p, g, e, _, ⟨b1, b2, b3⟩, k, e', d⟩ => ?_)
      rw [e, sp H d]; omega

theorem Pair.rim (C : Ctx W) (hn : W.Rd n) (L : Loc W n (fun _ => 0) v) (L' : Loc W n (fun _ => 0) v')
    (p1 : Pair W n (fun _ => 0) v v') (p2 : Pair W n (fun _ => 0) v' v) : RimPair W n v v' := by
  have F := C.first hn
  rcases cl_cases C hn L with q | ⟨k, q⟩
  · exact .inr (q.mono fun j q ⟨p, _, _, h, _⟩ => q p h)
  rcases cl_cases C hn L' with q' | ⟨k', q'⟩
  · exact .inr (q'.mono fun j q ⟨_, p, _, _, h⟩ => q p h)
  have key : ∀ (o : W.ι → Prop), Settles W.F o → (∀ᶠ j in W.F, Alive (W.x j) (n j) → ∀ (p : ℕ) g (p' : ℕ) g', Rim (W.x j) (n j) p (v j) → Rim (W.x j) (n j) p' (v' j) →
      P1649.Num k (rimLen (W.x j) (n j)) (targetAt (W.x j) (n j)) (sourceAt (W.x j) (n j)) (sideLen (W.x j) (n j) 0 .left) (sideLen (W.x j) (n j) 0 .right) g p → Lab6 k (W.x j) (n j) (v j) g →
      P1649.Num k' (rimLen (W.x j) (n j)) (targetAt (W.x j) (n j)) (sourceAt (W.x j) (n j)) (sideLen (W.x j) (n j) 0 .left) (sideLen (W.x j) (n j) 0 .right) g' p' → Lab6 k' (W.x j) (n j) (v' j) g' →
      (p < p' ↔ o j)) → RimPair W n v v' := by
    intro o ho hk
    refine ho.congr ((hk.and (q.and (q'.and F))).mono fun j ⟨e, ⟨p, g, a, b, d⟩, ⟨p', g', a', b', d'⟩, H, _⟩ => ?_)
    rw [← e H p g p' g' a a' b d b' d']
    exact ⟨fun ⟨r, r', h1, h2, h3⟩ => rim_inj h2 a ▸ rim_inj h3 a' ▸ h1, fun h => ⟨p, p', h, a, a'⟩⟩
  by_cases hc : k = k'
  swap
  · have ho := C.rp_lt (C.caller n hn) (C.rp_src hn) (C.rp_tgt hn)
    have : ∀ o : Prop, (∀ᶠ j in W.F, (sourceAt (W.x j) (n j) < targetAt (W.x j) (n j) ↔ o)) → RimPair W n v v' := by
      intro o ho
      obtain ⟨e, he⟩ := P1989.num_order k k' hc o (em o)
      refine key (fun _ => e = true) (.const _) ((ho.and F).mono fun j ⟨ho, _, R, T, S, F⟩ H p g p' g' r r' a _ a' _ => ?_)
      rw [F.rim_eq, F.tgt_eq, F.src_eq] at a a'
      rw [F.tgt_eq, F.src_eq] at ho
      have := F.hT; have := F.hS; have := F.len; have := F.cyc; have := F.lt r; have := F.lt r'
      have := he _ _ _ _ _ g p g' p' ho (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a a'
      rw [← this]; exact_mod_cast Iff.rfl
    rcases ho with ho | ho
    · exact this True (ho.mono fun _ h => iff_true_intro h)
    · exact this False (ho.mono fun _ h => iff_false_intro h)
  subst hc
  have sp : ∀ {j : W.ι} {s : F14.Side} {k k' : ℕ} {w w' : ℕ}, Alive (W.x j) (n j) → On (W.x j) (n j) 0 s k w → On (W.x j) (n j) 0 s k' w' →
      ((∃ g g', g < g' ∧ On (W.x j) (n j) 0 s g w ∧ On (W.x j) (n j) 0 s g' w') ↔ k < k') :=
    fun H d d' => ⟨fun ⟨g, g', h1, h2, h3⟩ => (d.uniq H h2).2 ▸ (d'.uniq H h3).2 ▸ h1, fun h => ⟨_, _, h, d, d'⟩⟩
  fin_cases k
  · refine key (fun _ => False) (.const _) (.of_forall fun j H p g p' g' _ _ a _ b _ => ?_)
    change (p : ℤ) = _ at a; change (p' : ℤ) = _ at b; exact iff_false_intro (by omega)
  · refine key (fun _ => False) (.const _) (.of_forall fun j H p g p' g' _ _ a _ b _ => ?_)
    change (p : ℤ) = _ at a; change (p' : ℤ) = _ at b; exact iff_false_intro (by omega)
  · refine key _ (p2 .left) (.of_forall fun j H p g p' g' _ _ ⟨a1, a2, a3⟩ ⟨k, e, d⟩ ⟨b1, b2, b3⟩ ⟨k', e', d'⟩ => ?_)
    exact Iff.trans (by omega) (sp H d' d).symm
  · refine key _ (p2 .left) (.of_forall fun j H p g p' g' _ _ ⟨a1, a2, a3⟩ ⟨k, e, d⟩ ⟨b1, b2, b3⟩ ⟨k', e', d'⟩ => ?_)
    exact Iff.trans (by omega) (sp H d' d).symm
  · refine key _ (p1 .right) (.of_forall fun j H p g p' g' _ _ ⟨a1, a2, a3⟩ ⟨k, e, d⟩ ⟨b1, b2, b3⟩ ⟨k', e', d'⟩ => ?_)
    exact Iff.trans (by omega) (sp H d d').symm
  · refine key _ (p1 .right) (.of_forall fun j H p g p' g' _ _ ⟨a1, a2, a3⟩ ⟨k, e, d⟩ ⟨b1, b2, b3⟩ ⟨k', e', d'⟩ => ?_)
    exact Iff.trans (by omega) (sp H d d').symm

end CriticalFK.P2115
