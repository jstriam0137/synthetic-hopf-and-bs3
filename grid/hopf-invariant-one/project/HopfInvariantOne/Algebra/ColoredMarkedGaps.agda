{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredMarkedGaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)

-- A finite subset of m ordered colors with v vertices.
data Subset : ℕ → ℕ → Type₀ where
  none : Subset zero zero
  omit : ∀ {m v} → Subset m v → Subset (suc m) v
  use : ∀ {m v} → Subset m v → Subset (suc m) (suc v)

-- k-1 marked gaps among the chosen vertices when v is positive.
-- The last vertex terminates the final block; its marker is forced.
data Gaps : ℕ → ℕ → Type₀ where
  none : Gaps zero zero
  divide : ∀ {v k} → Gaps v k → Gaps (suc v) (suc k)
  retain : ∀ {v k} → Gaps v (suc k) → Gaps (suc v) (suc k)

Marked : ℕ → ℕ → Type₀
Marked m k = Σ[ v ∈ ℕ ] Subset m v × Gaps v k

omit-color : ∀ {m k} → Marked m k → Marked (suc m) k
omit-color (v , s , g) = v , omit s , g
use-with-mark : ∀ {m k} → Marked m k → Marked (suc m) (suc k)
use-with-mark (v , s , g) = suc v , use s , divide g
use-without-mark : ∀ {m k} → Marked m (suc k) → Marked (suc m) (suc k)
use-without-mark (v , s , g) = suc v , use s , retain g

read : ∀ {m k} → Cell m k → Marked m k
read no-colors = zero , none , none
read (skip x) = omit-color (read x)
read (end x) = use-with-mark (read x)
read (more x) = use-without-mark (read x)

write-parts : ∀ {m v k} → Subset m v → Gaps v k → Cell m k
write-parts none none = no-colors
write-parts (omit s) g = skip (write-parts s g)
write-parts (use s) (divide g) = end (write-parts s g)
write-parts (use s) (retain g) = more (write-parts s g)
write : ∀ {m k} → Marked m k → Cell m k
write (v , s , g) = write-parts s g

read-write : ∀ {m k} (u : Marked m k) → read (write u) ≡ u
read-write (_ , none , none) = refl
read-write (_ , omit s , g) = cong omit-color (read-write (_ , s , g))
read-write (_ , use s , divide g) = cong use-with-mark (read-write (_ , s , g))
read-write (_ , use s , retain g) = cong use-without-mark (read-write (_ , s , g))

write-read : ∀ {m k} (x : Cell m k) → write (read x) ≡ x
write-read no-colors = refl
write-read (skip x) = cong skip (write-read x)
write-read (end x) = cong end (write-read x)
write-read (more x) = cong more (write-read x)

marked-blocks : ∀ m k → Iso (Cell m k) (Marked m k)
marked-blocks m k = iso read write read-write write-read
