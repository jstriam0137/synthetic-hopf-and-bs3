{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset; none; omit; use)
open import HopfInvariantOne.Geometry.ColoredJoinParameterCells using (Label; old; vertex; extend; Deletion; keep; base; apex; side)

-- The geometric recursion appends new vertices at the right. The
-- marked-gap block complex scans the ordered colors from the left.
skip-last : ∀ {m v} → Subset m v → Subset (suc m) v
skip-last none = omit none
skip-last (omit s) = omit (skip-last s)
skip-last (use s) = use (skip-last s)
use-last : ∀ {m v} → Subset m v → Subset (suc m) (suc v)
use-last none = use none
use-last (omit s) = omit (use-last s)
use-last (use s) = use (use-last s)
void : (m : ℕ) → Subset m zero
void zero = none
void (suc m) = omit (void m)
unique-void : ∀ {m} (s : Subset m zero) → void m ≡ s
unique-void none = refl
unique-void (omit s) = cong omit (unique-void s)

reverse-colors : ∀ {m v} → Subset m v → Subset m v
reverse-colors none = none
reverse-colors (omit s) = skip-last (reverse-colors s)
reverse-colors (use s) = use-last (reverse-colors s)

private
  rev-skip : ∀ {m v} (s : Subset m v) → reverse-colors (skip-last s) ≡ omit (reverse-colors s)
  rev-skip none = refl
  rev-skip (omit s) = cong skip-last (rev-skip s)
  rev-skip (use s) = cong use-last (rev-skip s)
  rev-use : ∀ {m v} (s : Subset m v) → reverse-colors (use-last s) ≡ use (reverse-colors s)
  rev-use none = refl
  rev-use (omit s) = cong skip-last (rev-use s)
  rev-use (use s) = cong use-last (rev-use s)

reverse-twice : ∀ {m v} (s : Subset m v) → reverse-colors (reverse-colors s) ≡ s
reverse-twice none = refl
reverse-twice (omit s) = rev-skip (reverse-colors s) ∙ cong omit (reverse-twice s)
reverse-twice (use s) = rev-use (reverse-colors s) ∙ cong use (reverse-twice s)

private
  recent : ∀ {m s} → Label m s → Subset m (suc s)
  recent (old l) = omit (recent l)
  recent (vertex {m}) = use (void m)
  recent (extend l) = use (recent l)
  label : ∀ {m s} → Subset m (suc s) → Label m s
  label (omit p) = old (label p)
  label {s = zero} (use p) = vertex
  label {s = suc s} (use p) = extend (label p)
  recent-label : ∀ {m s} (p : Subset m (suc s)) → recent (label p) ≡ p
  recent-label (omit p) = cong omit (recent-label p)
  recent-label {s = zero} (use p) = cong use (unique-void p)
  recent-label {s = suc s} (use p) = cong use (recent-label p)
  label-recent : ∀ {m s} (p : Label m s) → label (recent p) ≡ p
  label-recent (old p) = cong old (label-recent p)
  label-recent vertex = refl
  label-recent (extend p) = cong extend (label-recent p)

ordered-subset : ∀ {m s} → Label m s → Subset m (suc s)
ordered-subset p = reverse-colors (recent p)
labels-subsets : ∀ m s → Iso (Label m s) (Subset m (suc s))
labels-subsets m s = iso ordered-subset (λ p → label (reverse-colors p))
  (λ p → cong reverse-colors (recent-label (reverse-colors p)) ∙ reverse-twice p)
  (λ p → cong label (reverse-twice (recent p)) ∙ label-recent p)

drop-vertex : ∀ {m v} → Subset m (suc v) → F.Fin (suc v) → Subset m v
drop-vertex (omit s) i = omit (drop-vertex s i)
drop-vertex (use s) F.zero = omit s
drop-vertex {v = suc v} (use s) (F.suc i) = use (drop-vertex s i)

private
  drop-skip : ∀ {m v} (s : Subset m (suc v)) i → drop-vertex (skip-last s) i ≡ skip-last (drop-vertex s i)
  drop-skip (omit s) i = cong omit (drop-skip s i)
  drop-skip (use s) F.zero = refl
  drop-skip {v = suc v} (use s) (F.suc i) = cong use (drop-skip s i)
  drop-last : ∀ {m v} (s : Subset m v) → drop-vertex (use-last s) (F.fromℕ v) ≡ skip-last s
  drop-last none = refl
  drop-last (omit s) = cong omit (drop-last s)
  drop-last (use s) = cong use (drop-last s)
  drop-earlier : ∀ {m v} (s : Subset m (suc v)) i
    → drop-vertex (use-last s) (F.weakenFin i) ≡ use-last (drop-vertex s i)
  drop-earlier (omit s) i = cong omit (drop-earlier s i)
  drop-earlier (use s) F.zero = refl
  drop-earlier {v = suc v} (use s) (F.suc i) = cong use (drop-earlier s i)

-- Every actual geometric deletion removes exactly the indexed
-- selected vertex, from the oldest color to the newest.
deletion-subset : ∀ {m s} {l : Label m (suc s)} {u : Label m s} {i : F.Fin (suc (suc s))}
  → Deletion l u i → drop-vertex (ordered-subset l) i ≡ ordered-subset u
deletion-subset {l = .(old _)} {i = i} (keep {t = t} d) =
  drop-skip (ordered-subset t) i ∙ cong skip-last (deletion-subset d)
deletion-subset (base t) = drop-last (ordered-subset t)
deletion-subset {m = suc m} (apex t) = drop-earlier (ordered-subset t) F.zero
  ∙ cong use-last (sym (unique-void _) ∙ unique-void (reverse-colors (void m)))
deletion-subset (side {t = t} {i = i} d) = drop-earlier (ordered-subset t) i
  ∙ cong use-last (deletion-subset d)
