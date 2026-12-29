import CriticalFK.P1989Ctx
import CriticalFK.P1649Arc

/-! P1989: a label on the rim of a caller. `RP`: marked places of a rim, for readers and for callers which are kept whole. `RimLoc`, `RimPair`: which
marked places a label is in front of, and the order of two labels, settle. For a reader both follow from the first frame (`Loc`, `Pair`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1989
open I01 S08 P965 P873 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)

section one
variable {x : PalmSample} {n : S12.Address} {p p' v v' : ℕ}

theorem rim_inj (h : Rim x n p v) (h' : Rim x n p' v) : p = p' := by
  obtain ⟨c, hc, h⟩ := h; obtain ⟨c', hc', h'⟩ := h'
  cases hc.symm.trans hc'
  have hn := P656.boundary_nodup _ (caller_valid c hc).1
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h'
  exact (hn.getElem_inj_iff).1 (h2.trans h4.symm)

theorem rim_val (h : Rim x n p v) (h' : Rim x n p v') : v = v' := by
  obtain ⟨c, hc, h⟩ := h; obtain ⟨c', hc', h'⟩ := h'
  cases hc.symm.trans hc'
  exact Option.some.inj (h.symm.trans h')

theorem rim_len (h : Rim x n p v) : (p : ℤ) < rimLen x n := by
  obtain ⟨c, hc, h⟩ := h
  have := (List.getElem?_eq_some_iff.1 h).1
  simp only [rimLen, hc, Option.map_some, Option.getD_some]; exact_mod_cast this

theorem rim_nonneg (x : PalmSample) (n : S12.Address) : 0 ≤ rimLen x n := by unfold rimLen; cases mosaicCaller x n <;> simp

theorem rim_ex (h : (p : ℤ) < rimLen x n) : ∃ v, Rim x n p v := by
  unfold rimLen at h
  cases hc : mosaicCaller x n with
  | none => rw [hc] at h; simp at h; omega
  | some c =>
    rw [hc] at h
    simp only [Option.map_some, Option.getD_some] at h
    exact ⟨_, c, hc, List.getElem?_eq_getElem (by exact_mod_cast h)⟩

variable {R T S : ℕ} (F : Start x n R T S) (H : Alive x n)
include F H

omit H in
/-- The class of a place of the rim. -/
theorem place_cls (h : Rim x n p v) : ∃ k g, P1649.Num k R T S (sideLen x n 0 .left) (sideLen x n 0 .right) g p ∧ Lab6 k x n v g := by
  rcases F.place h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨g, a, b, c | c⟩ | ⟨g, a, b, c | c⟩
  · exact ⟨0, 0, by simp only [P1649.Num]; omega, b⟩
  · exact ⟨1, 0, by simp only [P1649.Num]; omega, b⟩
  · exact ⟨2, g, by simp only [P1649.Num]; omega, g, rfl, a⟩
  · exact ⟨3, g, by simp only [P1649.Num]; omega, g, rfl, a⟩
  · exact ⟨4, g, by simp only [P1649.Num]; omega, g, rfl, a⟩
  · exact ⟨5, g, by simp only [P1649.Num]; omega, g, rfl, a⟩

theorem on_left {g : ℕ} (h : On x n 0 .left g v) : ∃ p : ℕ, Rim x n p v ∧ (g < T ∧ g + p + 1 = T ∨ T ≤ g ∧ g + p + 1 = R + T) := by
  have hp := ((F.left _ _).1 h).2
  refine ⟨_, hp, ?_⟩
  rcases F.place hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨g', a, b, c⟩ | ⟨g', a, b, c⟩
  · exact (h.not_t H b).elim
  · exact (h.not_a H b).elim
  · have := (h.uniq H a).2; have := F.lt hp; omega
  · cases (h.uniq H a).1

theorem on_right {g : ℕ} (h : On x n 0 .right g v) : ∃ p : ℕ, Rim x n p v ∧ (T + 1 + g < R ∧ p = T + 1 + g ∨ R ≤ T + 1 + g ∧ p + R = T + 1 + g) := by
  have hp := ((F.right _ _).1 h).2
  refine ⟨_, hp, ?_⟩
  rcases F.place hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨g', a, b, c⟩ | ⟨g', a, b, c⟩
  · exact (h.not_t H b).elim
  · exact (h.not_a H b).elim
  · cases (h.uniq H a).1
  · have := (h.uniq H a).2; have := F.lt hp; omega
end one

/-- `P1649.num_order` for places below the length, with any target. -/
theorem num_order (k k' : Fin 6) (hk : k ≠ k') (o : Prop) (ho : o ∨ ¬ o) : ∃ e : Bool, ∀ R T S a b g y g' y' : ℤ, (S < T ↔ o) → 0 ≤ S → S < R → 0 ≤ T → T < R → R = a + b + 2 →
    (S + a + 1 = T ∨ S + a + 1 = T + R) → 0 ≤ a → 0 ≤ b → 0 ≤ y → y < R → 0 ≤ y' → y' < R → P1649.Num k R T S a b g y → P1649.Num k' R T S a b g' y' →
    (y < y' ↔ e = true) := by
  rcases ho with ho | ho <;> fin_cases k <;> fin_cases k' <;> simp only [ne_eq, not_true_eq_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk
  all_goals
    first
      | (refine ⟨true, ?_⟩; intro R T S a b g y g' y' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
         simp only [ho, iff_true, iff_false] at h0; simp only [P1649.Num] at h13 h14; simp only [iff_true]; omega)
      | (refine ⟨false, ?_⟩; intro R T S a b g y g' y' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
         simp only [ho, iff_true, iff_false] at h0; simp only [P1649.Num] at h13 h14; simp only [Bool.false_eq_true, iff_false]; omega)

variable (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample)

/-- What settles for a label at a cut, whether its own place is marked or not. -/
structure Loc (n : S12.Address) (t : MosaicTime) (v : ℕ → ℕ) : Prop where
  act : Settles fun j => IsA (X j) n (stp c Q M X n t j) (v j)
  tgt : Settles fun j => IsT (X j) n (stp c Q M X n t j) (v j)
  on : ∀ s y, Seen c Q M X n y → Settles fun j => ∃ g : ℕ, (g : ℤ) < y j ∧ On (X j) n (stp c Q M X n t j) s g (v j)

/-- The order of two labels on each side settles. -/
def Pair (n : S12.Address) (t : MosaicTime) (v v' : ℕ → ℕ) : Prop := ∀ s, Settles fun j =>
  ∃ g g', g < g' ∧ On (X j) n (stp c Q M X n t j) s g (v j) ∧ On (X j) n (stp c Q M X n t j) s g' (v' j)

/-- A marked place of a rim: a reading, or a place at a constant distance from the target of a loose caller. -/
def RP (n : S12.Address) (y : ℕ → ℤ) : Prop := Seen c Q M X n y ∨ (Loose c (X 0) n ∧ ∃ d : ℤ, ∀ᶠ j in atTop, y j = targetAt (X j) n + d)

/-- Which marked places a label stands in front of settles. -/
def RimLoc (n : S12.Address) (v : ℕ → ℕ) : Prop := ∀ y, RP c Q M X n y → Settles fun j => ∃ p : ℕ, (p : ℤ) < y j ∧ Rim (X j) n p (v j)

/-- The order of two labels on the rim settles. -/
def RimPair (X : ℕ → PalmSample) (n : S12.Address) (v v' : ℕ → ℕ) : Prop := Settles fun j => ∃ p p', p < p' ∧ Rim (X j) n p (v j) ∧ Rim (X j) n p' (v' j)

variable {c Q M X} {n : S12.Address} {s : F14.Side} {y y' : ℕ → ℤ} {t u : MosaicTime} {v v' : ℕ → ℕ}

theorem RP.add (H : RP c Q M X n y) (d : ℤ) : RP c Q M X n fun j => y j + d := by
  rcases H with H | ⟨h, d', H⟩
  · exact .inl (seen_add H d)
  · exact .inr ⟨h, d' + d, H.mono fun j h => by dsimp only; rw [h, add_assoc]⟩

theorem RP.congr (H : RP c Q M X n y) (e : ∀ᶠ j in atTop, y' j = y j) : RP c Q M X n y' := by
  rcases H with H | ⟨h, d', H⟩
  · exact .inl (seen_of H e)
  · exact .inr ⟨h, d', (H.and e).mono fun j h => h.2.trans h.1⟩

theorem RP.lt (C : Ctx c Q M X) (hn : n ∈ callers c) (H : RP c Q M X n y) (H' : RP c Q M X n y') : Settles fun j => y j < y' j := by
  rcases H with H | ⟨h, d, H⟩ <;> rcases H' with H' | ⟨h', d', H'⟩
  · exact C.lt hn H H'
  · refine (sharp_settles (C.loose n h' y H) (1 - d')).not.congr (H'.mono fun j e => ?_)
    rw [e]; omega
  · refine (sharp_settles (C.loose n h y' H') (-d)).congr (H.mono fun j e => ?_)
    rw [e]; constructor <;> intro <;> omega
  · exact (Settles.const (d < d')).congr ((H.and H').mono fun j ⟨e, e'⟩ => by rw [e, e']; constructor <;> intro <;> omega)

theorem RP.eq (C : Ctx c Q M X) (hn : n ∈ callers c) (H : RP c Q M X n y) (H' : RP c Q M X n y') : Settles fun j => y j = y' j :=
  ((H.lt C hn H').not.and (H'.lt C hn H).not).congr (.of_forall fun _ => by constructor <;> intro <;> omega)

theorem RP.seen (hn : readsTarget c n) (H : RP c Q M X n y) : Seen c Q M X n y := H.resolve_right fun h => h.1.2.2 hn

/-- `v` is in the class `k` on the rim of the reader `n`. -/
def Cl (X : ℕ → PalmSample) (n : S12.Address) (k : Fin 6) (v : ℕ → ℕ) (j : ℕ) : Prop := ∃ (p : ℕ) (g : ℤ), Rim (X j) n p (v j) ∧
  P1649.Num k (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g p ∧ Lab6 k (X j) n (v j) g

theorem Loc.sideS (_ : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (L : Loc c Q M X n t v) (s : F14.Side) :
    Settles fun j => ∃ g, On (X j) n (stp c Q M X n t j) s g (v j) :=
  (L.on s _ (seen_side hn ht s)).congr (.of_forall fun j => ⟨fun ⟨g, h⟩ => ⟨g, by exact_mod_cast h.len, h⟩, fun ⟨g, _, h⟩ => ⟨g, h⟩⟩)

theorem cl_settles (C : Ctx c Q M X) (hn : readsTarget c n) (L : Loc c Q M X n .start v) (k : Fin 6) : Settles (Cl X n k v) := by
  have F := C.start hn
  have hT := C.target hn
  have hR : Seen c Q M X n fun j => rimLen (X j) n := .rim n
  have l0 := L.on .left _ hT
  have r0 := L.on .right _ (seen_add (hR.sub hT) (-1))
  have l1 := L.sideS C hn isCut_start .left
  have r1 := L.sideS C hn isCut_start .right
  fin_cases k
  · refine L.tgt.congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, b, d⟩ => d, fun d => ⟨T, 0, (F.tgt _).1 d, ?_, d⟩⟩)
    simp only [P1649.Num, F.tgt_eq]
  · refine L.act.congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, b, d⟩ => d, fun d => ⟨S, 0, (F.act _).1 d, ?_, d⟩⟩)
    simp only [P1649.Num, F.src_eq]
  · refine l0.congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, ⟨b1, b2, b3⟩, k, e, d⟩ => ⟨k, by omega, d⟩, fun ⟨g, e, d⟩ => ?_⟩)
    obtain ⟨p, q1, q2⟩ := on_left F H d
    have : g < sideLen (X j) n 0 .left := d.len
    rw [F.tgt_eq] at e
    refine ⟨p, g, q1, ?_, g, rfl, d⟩
    simp only [P1649.Num, F.tgt_eq]; omega
  · refine (l1.and l0.not).congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, ⟨b1, b2, b3⟩, k, e, d⟩ => ⟨⟨k, d⟩, fun ⟨k', e', d'⟩ => ?_⟩, fun ⟨⟨g, d⟩, e⟩ => ?_⟩)
    · have := (d.uniq H d').2; have := F.lt a; have := F.rim_eq; omega
    · obtain ⟨p, q1, q2⟩ := on_left F H d
      have : g < sideLen (X j) n 0 .left := d.len
      refine ⟨p, g, q1, ?_, g, rfl, d⟩
      have : ¬ g < T := fun h => e ⟨g, by rw [F.tgt_eq]; exact_mod_cast h, d⟩
      simp only [P1649.Num, F.tgt_eq, F.rim_eq]; omega
  · refine r0.congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, ⟨b1, b2, b3⟩, k, e, d⟩ => ⟨k, ?_, d⟩, fun ⟨g, e, d⟩ => ?_⟩)
    · have := F.lt a; have := F.rim_eq; omega
    · obtain ⟨p, q1, q2⟩ := on_right F H d
      have : g < sideLen (X j) n 0 .right := d.len
      rw [F.tgt_eq, F.rim_eq] at e
      refine ⟨p, g, q1, ?_, g, rfl, d⟩
      simp only [P1649.Num, F.tgt_eq]; omega
  · refine (r1.and r0.not).congr (F.mono fun j ⟨H, R, T, S, F⟩ => ⟨fun ⟨p, g, a, ⟨b1, b2, b3⟩, k, e, d⟩ => ⟨⟨k, d⟩, fun ⟨k', e', d'⟩ => ?_⟩, fun ⟨⟨g, d⟩, e⟩ => ?_⟩)
    · have := (d.uniq H d').2; omega
    · obtain ⟨p, q1, q2⟩ := on_right F H d
      have : g < sideLen (X j) n 0 .right := d.len
      refine ⟨p, g, q1, ?_, g, rfl, d⟩
      have : ¬ T + 1 + g < R := fun h => e ⟨g, by rw [F.tgt_eq, F.rim_eq]; omega, d⟩
      simp only [P1649.Num, F.tgt_eq, F.rim_eq]; omega

/-- The class of a label settles, if it is on the rim. -/
theorem cl_cases (C : Ctx c Q M X) (hn : readsTarget c n) (L : Loc c Q M X n .start v) :
    (∀ᶠ j in atTop, ∀ p, ¬ Rim (X j) n p (v j)) ∨ ∃ k, ∀ᶠ j in atTop, Cl X n k v j := by
  by_cases hc : ∃ k, ∀ᶠ j in atTop, Cl X n k v j
  · exact .inr hc
  · refine .inl ?_
    have : ∀ᶠ j in atTop, ∀ k, ¬ Cl X n k v j := eventually_all.2 fun k => (cl_settles C hn L k).resolve_left fun h => hc ⟨k, h⟩
    filter_upwards [this, C.start hn] with j a ⟨H, R, T, S, F⟩ p hp
    obtain ⟨k, g, d1, d2⟩ := place_cls F hp
    exact a k ⟨p, g, hp, by rw [F.rim_eq, F.tgt_eq, F.src_eq]; exact d1, d2⟩

/-- **From the first frame to the rim.** -/
theorem Loc.rim (C : Ctx c Q M X) (hn : readsTarget c n) (L : Loc c Q M X n .start v) : RimLoc c Q M X n v := by
  intro y hy
  have hy := hy.seen hn
  have hk := C.caller n hn
  have F := C.start hn
  have hT := C.target hn
  have hR : Seen c Q M X n fun j => rimLen (X j) n := .rim n
  rcases cl_cases C hn L with q | ⟨k, q⟩
  · exact .inr (q.mono fun j q ⟨p, _, h⟩ => q p h)
  have fin : ∀ {q' : ℕ → Prop}, Settles q' → (∀ᶠ j in atTop, Alive (X j) n → ∀ (p : ℕ) g, Rim (X j) n p (v j) → P1649.Num k (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g p →
      Lab6 k (X j) n (v j) g → ((p : ℤ) < y j ↔ q' j)) → Settles fun j => ∃ p : ℕ, (p : ℤ) < y j ∧ Rim (X j) n p (v j) := fun hq e => by
    refine hq.congr ((e.and (q.and F)).mono fun j ⟨e, ⟨p, g, a, b, d⟩, H, _⟩ => ?_)
    rw [← e H p g a b d]
    exact ⟨fun ⟨p', h1, h2⟩ => rim_inj h2 a ▸ h1, fun h => ⟨p, h, a⟩⟩
  have onl : ∀ {z}, Seen c Q M X n z → Settles fun j => ∃ g : ℕ, (g : ℤ) < z j ∧ On (X j) n 0 .left g (v j) := fun hz => L.on .left _ hz
  have onr : ∀ {z}, Seen c Q M X n z → Settles fun j => ∃ g : ℕ, (g : ℤ) < z j ∧ On (X j) n 0 .right g (v j) := fun hz => L.on .right _ hz
  have sp : ∀ {j : ℕ} {s : F14.Side} {k : ℕ} {z : ℤ}, Alive (X j) n → On (X j) n 0 s k (v j) → ((∃ g : ℕ, (g : ℤ) < z ∧ On (X j) n 0 s g (v j)) ↔ (k : ℤ) < z) :=
    fun H d => ⟨fun ⟨g, h1, h2⟩ => (d.uniq H h2).2 ▸ h1, fun h => ⟨_, h, d⟩⟩
  fin_cases k
  · exact fin (C.lt hk hT hy) (.of_forall fun j H p g _ b _ => by change (p : ℤ) = _ at b; rw [b])
  · exact fin (C.lt hk (.source hn) hy) (.of_forall fun j H p g _ b _ => by change (p : ℤ) = _ at b; rw [b])
  · refine fin (onl (hT.sub hy)).not (.of_forall fun j H p g _ ⟨b1, b2, b3⟩ ⟨k, e, d⟩ => ?_)
    rw [sp H d]; omega
  · refine fin (onl ((seen_plus hR hT).sub hy)).not (.of_forall fun j H p g _ ⟨b1, b2, b3⟩ ⟨k, e, d⟩ => ?_)
    rw [sp H d]; omega
  · refine fin (onr (seen_add (hy.sub hT) (-1))) (.of_forall fun j H p g _ ⟨b1, b2, b3⟩ ⟨k, e, d⟩ => ?_)
    rw [sp H d]; omega
  · refine fin (onr (seen_add ((seen_plus hR hy).sub hT) (-1))) (.of_forall fun j H p g _ ⟨b1, b2, b3⟩ ⟨k, e, d⟩ => ?_)
    rw [sp H d]; omega

theorem Pair.rim (C : Ctx c Q M X) (hn : readsTarget c n) (L : Loc c Q M X n .start v) (L' : Loc c Q M X n .start v')
    (p1 : Pair c Q M X n .start v v') (p2 : Pair c Q M X n .start v' v) : RimPair X n v v' := by
  have F := C.start hn
  rcases cl_cases C hn L with q | ⟨k, q⟩
  · exact .inr (q.mono fun j q ⟨p, _, _, h, _⟩ => q p h)
  rcases cl_cases C hn L' with q' | ⟨k', q'⟩
  · exact .inr (q'.mono fun j q ⟨_, p, _, _, h⟩ => q p h)
  have key : ∀ (o : ℕ → Prop), Settles o → (∀ᶠ j in atTop, Alive (X j) n → ∀ (p : ℕ) g (p' : ℕ) g', Rim (X j) n p (v j) → Rim (X j) n p' (v' j) →
      P1649.Num k (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g p → Lab6 k (X j) n (v j) g →
      P1649.Num k' (rimLen (X j) n) (targetAt (X j) n) (sourceAt (X j) n) (sideLen (X j) n 0 .left) (sideLen (X j) n 0 .right) g' p' → Lab6 k' (X j) n (v' j) g' →
      (p < p' ↔ o j)) → RimPair X n v v' := by
    intro o ho hk
    refine ho.congr ((hk.and (q.and (q'.and F))).mono fun j ⟨e, ⟨p, g, a, b, d⟩, ⟨p', g', a', b', d'⟩, H, _⟩ => ?_)
    rw [← e H p g p' g' a a' b d b' d']
    exact ⟨fun ⟨r, r', h1, h2, h3⟩ => rim_inj h2 a ▸ rim_inj h3 a' ▸ h1, fun h => ⟨p, p', h, a, a'⟩⟩
  by_cases hc : k = k'
  swap
  · have ho := C.lt (C.caller n hn) (.source hn) (C.target hn)
    have : ∀ o : Prop, (∀ᶠ j in atTop, (sourceAt (X j) n < targetAt (X j) n ↔ o)) → RimPair X n v v' := by
      intro o ho
      obtain ⟨e, he⟩ := num_order k k' hc o (em o)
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
  have sp : ∀ {j : ℕ} {s : F14.Side} {k k' : ℕ} {w w' : ℕ}, Alive (X j) n → On (X j) n 0 s k w → On (X j) n 0 s k' w' →
      ((∃ g g', g < g' ∧ On (X j) n 0 s g w ∧ On (X j) n 0 s g' w') ↔ k < k') :=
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

end CriticalFK.P1989
