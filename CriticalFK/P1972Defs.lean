import CriticalFK.P1920Plan

/-! P1972: two maps with one correspondence of darts, names and callers (`Twin`). Everything which a chart reads is
compared through it. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659

abbrev Mp (x : PalmSample) := ST1.representative x.2.1.1.1
abbrev Dk (x : PalmSample) := EmbeddedDisk (Mp x)
abbrev Cl (x : PalmSample) := FanCaller (Mp x)

variable {x y : PalmSample}

/-- Both pool keys are keys of corresponding disks with a boundary. -/
def Keyed (W : Across x.2.1 y.2.1) (k k' : List ℕ) : Prop :=
  ∃ (D : Dk x) (E : Dk y), 0 < D.filling.1 ∧ DiskRel W.rel D E ∧ E.blue = D.blue ∧ k = D.key ∧ k' = E.key

/-- Corresponding callers. -/
structure Pal (W : Across x.2.1 y.2.1) (d : Cl x) (e : Cl y) : Prop where
  rel : CallerRel W false d e
  valid : CallerValid d
  valid' : CallerValid e
  loc : Located d.disk
  loc' : Located e.disk
  pool : 0 < d.disk.filling.1 → Keyed W d.poolKey e.poolKey
  seed : 0 < d.disk.filling.1 → sourceSeed x.2.1.2 d.disk.key = sourceSeed y.2.1.2 e.disk.key

/-- Labels go over by the names, places stay. -/
def rename (φ : ℕ → ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.map fun a => (φ a.1, a.2)

structure Twin (x y : PalmSample) where
  W : Across x.2.1 y.2.1
  right : ∀ {a b b'}, W.rel a b → W.rel a b' → b = b'
  left : ∀ {a a' b}, W.rel a b → W.rel a' b → a = a'
  cross : ∀ {a b}, W.rel a b → ((∃ t, a = .inl t) ↔ ∃ t, b = .inl t)
  seam : ∀ {t t'}, W.rel (.inl t) (.inl t') → W.rel (.inl (seam (Mp x) t)) (.inl (seam (Mp y) t'))
  blue : palmBlue y = palmBlue x
  code : ∀ a, Option.Rel (Pal W) (mosaicCaller x a) (mosaicCaller y a)
  len : (centralPanel y).length = (centralPanel x).length
  base : ∀ i i', i'.val = i.val → (centralPanel y).baseIndex i' = (centralPanel x).baseIndex i
  inter : ∀ lo hi b, lo ≤ hi → hi ≤ palmBlue x →
    (centralPanel y).interface lo hi b = rename W.names ((centralPanel x).interface lo hi b)
  flag : ∀ i, ∃ u, (centralPanel x).flag i = some u ∧ ∀ b, ¬ W.rel (.inl u) b
  flag' : ∀ i, ∃ u, (centralPanel y).flag i = some u ∧ ∀ a, ¬ W.rel a (.inl u)
  all : ∀ t, (∃ a, W.rel a (.inl t)) ∨ ∃ i u, (centralPanel y).flag i = some u ∧ triangleOf (Mp y) t = triangleOf (Mp y) u

end CriticalFK.P1972
