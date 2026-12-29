import CriticalFK.P1492Piece

/-! P1492: the sides of a polygon which one step uses, for bridges and rings: slots, links, bases. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n : ℕ+} {M : ST1.Decorated n}

theorem sd_some {T : EmbeddedDisk M} {i : ℕ} {a} (h : boundaryDart T.filling.2 i = some a) : sd T i = some (T.dart a) := by
  simp only [sd, h, Option.map_some]

theorem sd_exists (T : EmbeddedDisk M) {i : ℕ} (h : i < T.filling.1) : ∃ s, sd T i = some s :=
  let ⟨a, ha⟩ := bd_exists T.filling.2 (by omega) i; ⟨_, sd_some ha⟩

theorem sd_mem {T : EmbeddedDisk M} {i : ℕ} {s} (h : sd T i = some s) : s ∈ range T.dart := by
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨a, rfl⟩

theorem sd_inr {T : EmbeddedDisk M} (hT : DiskGeometry T) {i : ℕ} {s} (h : sd T i = some s) : ∃ q, s = .inr q := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨q, hq, -⟩ := hT.colour i a ha
  exact ⟨q, hq⟩

theorem sd_color {T : EmbeddedDisk M} (hT : DiskGeometry T) {i : ℕ} {s} (h : sd T i = some s) : P70.sideColor M s = T.blue := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  exact color_slot hT ⟨i, ha⟩

theorem sd_trace {T : EmbeddedDisk M} {i : ℕ} {s} (h : sd T i = some s) : T.slotTrace i = tutteSideTrace M s := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  exact slotTrace_some ha

/-- The active edge with its two darts. -/
structure Rt (T : EmbeddedDisk M) (rt : Bool → TutteSide M) : Prop where
  zero : sd T 0 = some (rt false)
  flip : ∀ b, tutteFlip M (rt b) = rt (!b)
  inr : ∀ b, ∃ q, rt b = .inr q
  mem : ∀ b, rt b ∈ range T.dart
  ne : rt false ≠ rt true
  trace : ∀ b, tutteSideTrace M (rt b) = T.slotTrace 0
  color : ∀ b, P70.sideColor M (rt b) = T.blue

theorem rt_of {T : EmbeddedDisk M} (hT : DiskGeometry T) {a b : DiskDart T.filling.2} (h0 : boundaryDart T.filling.2 0 = some a)
    (hf : diskFlip T.filling.2 a = b) (hne : a ≠ b) : Rt T fun c => T.dart (bif c then b else a) := by
  have h1 : tutteFlip M (T.dart a) = T.dart b := by rw [← hf]; exact (hT.flip a).symm
  have h2 : tutteFlip M (T.dart b) = T.dart a := by rw [← h1]; exact P70.tutteFlip_involutive M _
  obtain ⟨q, hq, -⟩ := hT.colour 0 a h0
  have hq' : ∃ q, T.dart b = .inr q := by rw [← h1, hq]; exact ⟨_, rfl⟩
  have hc := color_slot hT ⟨0, h0⟩
  refine ⟨sd_some h0, fun c => ?_, fun c => ?_, fun c => ⟨_, rfl⟩, fun h => hne (hT.injective h), fun c => ?_, fun c => ?_⟩
  · cases c <;> assumption
  · cases c; exacts [⟨q, hq⟩, hq']
  · cases c
    · exact (slotTrace_some h0).symm
    · change tutteSideTrace M (T.dart b) = _
      rw [← h1, trace_flip]; exact (slotTrace_some h0).symm
  · cases c
    · exact hc
    · change P70.sideColor M (T.dart b) = _
      rw [← hc, ← h1]
      by_contra h
      have := (P70.sideColor_flip M (T.dart a)).1 (Ne.symm h)
      rw [hq] at this; obtain ⟨_, h⟩ := this; cases h

/-- A bridge: `D` on slots `1, ..., d`, then the other side of the active edge, then `E`. -/
structure BridgeAt (T D E : EmbeddedDisk M) (rt : Bool → TutteSide M) : Prop where
  root : Rt T rt
  per : D.filling.1 + E.filling.1 + 2 = T.filling.1
  left : ∀ m < D.filling.1, sd T (m + 1) = sd D m
  mid : sd T (D.filling.1 + 1) = some (rt true)
  right : ∀ m < E.filling.1, sd T (D.filling.1 + 2 + m) = sd E m
  cover : ∀ a, T.dart a ∈ range D.dart ∨ T.dart a ∈ range E.dart ∨ ∃ b, T.dart a = rt b
  subD : range D.dart ⊆ range T.dart
  subE : range E.dart ⊆ range T.dart
  disj : Disjoint (range D.dart) (range E.dart)
  rtD : ∀ b, rt b ∉ range D.dart
  rtE : ∀ b, rt b ∉ range E.dart

theorem bridge_at {T D E : EmbeddedDisk M} (hT : DiskGeometry T) (h : EmbeddedBridge T.rootState D E) :
    ∃ rt, BridgeAt T D E rt := by
  have hper := (bridge_cut hT h).1
  obtain ⟨(e : BridgeDart D.filling.2 E.filling.2 ≃ DiskDart T.filling.2), hj,
    (hd : ∀ a, D.dart a = T.dart (e (.inl (.inl a)))), (he : ∀ a, E.dart a = T.dart (e (.inl (.inr a)))), -⟩ := h
  have hj' := P1284.active_join hT.injective hj
  have hne : ∀ {x y}, T.dart (e x) = T.dart (e y) → x = y := fun h => e.injective (hT.injective h)
  have h0 : boundaryDart T.filling.2 0 = some (e (.inr false)) := hj'.2.2.2 0 (by omega)
  have hr := rt_of hT h0 (b := e (.inr true)) (hj'.1 (.inr false)).symm (fun h => nomatch e.injective h)
  have hb : ∀ b : Bool, (bif b then e (.inr true) else e (.inr false)) = e (.inr b) := by rintro (_ | _) <;> rfl
  refine ⟨_, hr, hper, fun m hm => ?_, ?_, fun m hm => ?_, fun a => ?_, ?_, ?_, ?_, fun b => ?_, fun b => ?_⟩
  · obtain ⟨a, ha⟩ := bd_exists D.filling.2 (by omega) m
    have h1 := hj'.2.2.2 (m + 1) (by omega)
    rw [iter_left hm ha] at h1
    rw [sd_some ha, sd_some h1, hd]
  · have h1 := hj'.2.2.2 (D.filling.1 + 1) (by omega)
    rw [iter_mid] at h1
    exact sd_some h1
  · obtain ⟨a, ha⟩ := bd_exists E.filling.2 (by omega) m
    have h1 := hj'.2.2.2 (D.filling.1 + 2 + m) (by omega)
    rw [iter_right hm ha] at h1
    rw [sd_some ha, sd_some h1, he]
  · obtain ⟨x, rfl⟩ := e.surjective a
    rcases x with (c | c) | b
    · exact .inl ⟨c, hd c⟩
    · exact .inr (.inl ⟨c, he c⟩)
    · exact .inr (.inr ⟨b, by rw [hb]⟩)
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (hd a).symm⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (he a).symm⟩
  · rw [disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; rw [hd, he] at hb; cases hne hb
  · rintro ⟨a, ha⟩; rw [hd, hb] at ha; cases hne ha
  · rintro ⟨a, ha⟩; rw [he, hb] at ha; cases hne ha

/-- A ring with `C` inside and `E` as next polygon, read from its first slot. `lk (i, _)` are the two links of
triangle `i`, whose base is of the colour `w[i]`. -/
structure FaceAt (T C E : EmbeddedDisk M) (k : ℕ) (w : List Bool) (rt : Bool → TutteSide M)
    (lk : Fin w.length × Bool → TutteSide M) : Prop where
  root : Rt T rt
  one : 0 < k
  per : E.filling.1 + 2 = T.filling.1 + k
  countT : ct w true w.length = k
  countF : ct w false w.length = C.filling.1
  outer : ∀ m, m + 1 < T.filling.1 → sd T (m + 1) = sd E (k - 1 + m)
  inl : ∀ y, ∃ t, lk y = .inl t
  flip0 : ∀ i, tutteFlip M (lk (i, false)) = lk (cyclicPrev i, true)
  flip1 : ∀ i, tutteFlip M (lk (i, true)) = lk (cyclicNext i, false)
  next : ∀ i, tutteNext M (lk (i, w[i])) = lk (i, !w[i])
  base0 : ∀ i, w[i] = true → ct w true i.val = 0 → tutteNext M (lk (i, !w[i])) = rt true
  baseE : ∀ i, w[i] = true → ct w true i.val ≠ 0 → sd E (ct w true i.val - 1) = some (tutteNext M (lk (i, !w[i])))
  baseC : ∀ i, w[i] = false → sd C ((C.filling.1 - ct w false i.val) % C.filling.1) = some (tutteNext M (lk (i, !w[i])))
  cover : ∀ a, T.dart a ∈ range C.dart ∨ T.dart a ∈ range E.dart ∨ (∃ b, T.dart a = rt b) ∨ ∃ y, T.dart a = lk y
  subC : range C.dart ⊆ range T.dart
  subE : range E.dart ⊆ range T.dart
  lkT : ∀ y, lk y ∈ range T.dart
  disj : Disjoint (range C.dart) (range E.dart)
  rtC : ∀ b, rt b ∉ range C.dart
  rtE : ∀ b, rt b ∉ range E.dart
  lkC : ∀ y, lk y ∉ range C.dart
  lkE : ∀ y, lk y ∉ range E.dart
  lkInj : Function.Injective lk

theorem face_at {T D E : EmbeddedDisk M} {s : F14.Side} {runs : List ℕ} (hT : DiskGeometry T)
    (h : EmbeddedFaceModel T D E s runs) : ∃ rt lk, FaceAt T D E runs.length (runWord s runs) rt lk := by
  obtain ⟨hk, hsum, hper, e, hj, hd, he, -⟩ := h
  have hj' := P1284.active_join hT.injective hj
  have hp : 0 < T.filling.1 := pos_of_dart (e (.inl (.inr false)))
  have hne : ∀ {x y}, T.dart (e x) = T.dart (e y) → x = y := fun h => e.injective (hT.injective h)
  have h0 : boundaryDart T.filling.2 0 = some (e (.inl (.inr false))) := hj'.2.2.2 0 hp
  have hr := rt_of hT h0 (b := e (.inl (.inr true))) (hj'.1 (.inl (.inr false))).symm (fun h => nomatch e.injective h)
  have hb : ∀ b : Bool, (bif b then e (.inl (.inr true)) else e (.inl (.inr false))) = e (.inl (.inr b)) := by
    rintro (_ | _) <;> rfl
  have hlk : ∀ y, ∃ t, T.dart (e (.inr y)) = .inl t := fun y => (hT.crossed _).1 ((hj'.2.2.1 (.inr y)).1 trivial)
  have hnx : ∀ y, tutteNext M (T.dart (e (.inr y))) = T.dart (e (faceNext D.filling.2 E.filling.2 (runWord s runs) (.inr y))) := by
    intro y
    have h1 : e (faceNext D.filling.2 E.filling.2 (runWord s runs) (.inr y)) = diskNext T.filling.2 (e (.inr y)) := hj'.2.1 (.inr y)
    rw [h1]
    refine (hT.next _ ((P1284.not_slot_iff _).1 fun hs => ?_)).symm
    exact hs.uncrossed ((hT.crossed _).2 (hlk y))
  have hfl : ∀ y, tutteFlip M (T.dart (e (.inr y))) = T.dart (e (faceFlip D.filling.2 E.filling.2 (.inr y))) := by
    intro y
    have h1 : e (faceFlip D.filling.2 E.filling.2 (.inr y)) = diskFlip T.filling.2 (e (.inr y)) := hj'.1 (.inr y)
    rw [h1, hT.flip]
  have hbase : ∀ i x, faceBase D.filling.2 E.filling.2 (runWord s runs) i = some x →
      tutteNext M (T.dart (e (.inr (i, !(runWord s runs)[i])))) = T.dart (e x) := by
    intro i x hx
    rw [hnx, next_ring, ite_eq_right (by simp), hx]; rfl
  refine ⟨_, fun y => T.dart (e (.inr y)), hr, hk, hper, run_true s runs, (run_false s runs).trans hsum, fun m hm => ?_, hlk,
    fun i => hfl _, fun i => hfl _, fun i => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 => ?_, fun a => ?_, ?_, ?_,
    fun y => ⟨_, rfl⟩, ?_, fun b => ?_, fun b => ?_, fun y => ?_, fun y => ?_, fun x y h => Sum.inr.inj (hne h)⟩
  · have H := run_RW D.filling.2 E.filling.2 s hk hsum.symm (by omega)
    obtain ⟨a, ha⟩ := bd_exists E.filling.2 (by omega) (runs.length - 1 + m)
    have h1 := hj'.2.2.2 (m + 1) hm
    rw [H.iter (by rw [run_true]; omega) (by rw [run_true]; exact ha)] at h1
    rw [sd_some ha, sd_some h1, he]
  · rw [hnx, next_ring, ite_eq_left rfl]
  · exact hbase i _ (by rw [ring_base_true h1, ite_eq_left h2])
  · have h3 := ct_lt h1
    rw [run_true] at h3
    obtain ⟨a, ha⟩ := bd_exists E.filling.2 (by omega) (ct (runWord s runs) true i.val - 1)
    rw [sd_some ha, he, hbase i _ (by rw [ring_base_true h1, ite_eq_right h2, ha]; rfl)]; rfl
  · have h3 := ct_lt h1
    rw [run_false, hsum] at h3
    obtain ⟨a, ha⟩ := bd_exists D.filling.2 (by omega) ((D.filling.1 - ct (runWord s runs) false i.val) % D.filling.1)
    rw [sd_some ha, hd, hbase i _ (by rw [ring_base_false h1, ha]; rfl)]; rfl
  · obtain ⟨x, rfl⟩ := e.surjective a
    rcases x with ((c | c) | b) | y
    · exact .inl ⟨c, hd c⟩
    · exact .inr (.inl ⟨c, he c⟩)
    · exact .inr (.inr (.inl ⟨b, by rw [hb]⟩))
    · exact .inr (.inr (.inr ⟨y, rfl⟩))
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (hd a).symm⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (he a).symm⟩
  · rw [disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; rw [hd, he] at hb; cases hne hb
  · rintro ⟨a, ha⟩; rw [hd, hb] at ha; cases hne ha
  · rintro ⟨a, ha⟩; rw [he, hb] at ha; cases hne ha
  · rintro ⟨a, ha⟩; rw [hd] at ha; cases hne ha
  · rintro ⟨a, ha⟩; rw [he] at ha; cases hne ha

theorem reroot_sd {E₀ E : EmbeddedDisk M} {i : ℕ} (h : EmbeddedReroot E₀ E i) :
    range E.dart = range E₀.dart ∧ E.filling.1 = E₀.filling.1 ∧ E.blue = E₀.blue ∧
      ∀ m < E.filling.1, sd E m = sd E₀ ((m + i) % E₀.filling.1) := by
  refine ⟨?_, h.1, h.2.2.1, fun m hm => ?_⟩
  · by_cases h0 : E₀.filling.1 = 0
    · have he := h.2.2.2
      rw [ite_eq_left h0] at he; rw [he]
    · obtain ⟨e, -, hd⟩ := P1284.embedded_reroot_isReroot h h0
      ext x; constructor
      · rintro ⟨a, rfl⟩; exact ⟨_, (hd a).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨e.symm a, by rw [hd, e.apply_symm_apply]⟩
  · obtain ⟨e, he, hd⟩ := P1284.embedded_reroot_isReroot h (by have := h.1; omega)
    obtain ⟨a, ha⟩ := bd_exists E.filling.2 (by omega) m
    have h1 := he.2.2.2.2 m hm
    rw [ha] at h1
    rw [sd_some ha, sd_some h1.symm, hd]

end CriticalFK.P1492
