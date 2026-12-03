{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarWordCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.Data.Vec.Base as V
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell)

module At (A : Type₀) where
  Categorized : ℕ → Type₀
  Categorized s = Σ[ r ∈ ℕ ] Gaps (suc s) (suc r) × V.Vec A r

  unmarked : ∀ {s} → Categorized s → Categorized (suc s)
  unmarked (r , g , as) = r , retain g , as
  marked : ∀ {s} → A → Categorized s → Categorized (suc s)
  marked a (r , g , as) = suc r , divide g , a V.∷ as

  categorize : ∀ {s} → V.Vec (Slot A) s → Categorized s
  categorize V.[] = zero , divide none , V.[]
  categorize (unit V.∷ us) = unmarked (categorize us)
  categorize (pos a V.∷ us) = marked a (categorize us)

  word : ∀ {s r} → Gaps (suc s) (suc r) → V.Vec A r → V.Vec (Slot A) s
  word (divide none) V.[] = V.[]
  word (divide (divide g)) (a V.∷ as) = pos a V.∷ word (divide g) as
  word (divide (retain g)) (a V.∷ as) = pos a V.∷ word (retain g) as
  word (retain (divide g)) as = unit V.∷ word (divide g) as
  word (retain (retain g)) as = unit V.∷ word (retain g) as

  to-word : ∀ {s} → Categorized s → V.Vec (Slot A) s
  to-word (r , g , as) = word g as
  private
    word-marked : ∀ {s} a (q : Categorized s) → to-word (marked a q) ≡ pos a V.∷ to-word q
    word-marked a (r , divide g , as) = refl
    word-marked a (r , retain g , as) = refl
    word-unmarked : ∀ {s} (q : Categorized s) → to-word (unmarked q) ≡ unit V.∷ to-word q
    word-unmarked (r , divide g , as) = refl
    word-unmarked (r , retain g , as) = refl

  restore-word : ∀ {s} (xs : V.Vec (Slot A) s) → to-word (categorize xs) ≡ xs
  restore-word V.[] = refl
  restore-word (unit V.∷ xs) = word-unmarked (categorize xs) ∙ cong (unit V.∷_) (restore-word xs)
  restore-word (pos a V.∷ xs) = word-marked a (categorize xs) ∙ cong (pos a V.∷_) (restore-word xs)
  restore-category : ∀ {s} (q : Categorized s) → categorize (to-word q) ≡ q
  restore-category (_ , divide none , V.[]) = refl
  restore-category (_ , divide (divide g) , a V.∷ as) = cong (marked a) (restore-category (_ , divide g , as))
  restore-category (_ , divide (retain g) , a V.∷ as) = cong (marked a) (restore-category (_ , retain g , as))
  restore-category (_ , retain (divide g) , as) = cong unmarked (restore-category (_ , divide g , as))
  restore-category (_ , retain (retain g) , as) = cong unmarked (restore-category (_ , retain g , as))

  slot-coordinates : ∀ s → Iso (V.Vec (Slot A) s) (Categorized s)
  slot-coordinates s = iso categorize to-word restore-category restore-word

  -- Finite coloring and all slot assignments. A row has at least
  -- one selected vertex, so the number of slots is one less than
  -- the number of vertices.
  ColoredWord BlockWord : ℕ → Type₀
  ColoredWord m = Σ[ s ∈ ℕ ] Subset m (suc s) × V.Vec (Slot A) s
  BlockWord m = Σ[ r ∈ ℕ ] Cell m (suc r) × V.Vec A r

  pack : ∀ {m s} → Subset m (suc s) → Categorized s → BlockWord m
  pack p (r , g , as) = r , write-parts p g , as
  from-word : ∀ {m} → ColoredWord m → BlockWord m
  from-word (s , p , us) = pack p (categorize us)

  unpack : ∀ {m r} → Marked m (suc r) → V.Vec A r → ColoredWord m
  unpack (_ , p , divide g) as = _ , p , word (divide g) as
  unpack (_ , p , retain g) as = _ , p , word (retain g) as
  to-colored : ∀ {m} → BlockWord m → ColoredWord m
  to-colored (r , x , as) = unpack (read x) as

  private
    unpack-one : ∀ {m s r} (p : Subset m (suc s)) (g : Gaps (suc s) (suc r)) (as : V.Vec A r)
      → unpack (_ , p , g) as ≡ (s , p , word g as)
    unpack-one p (divide g) as = refl
    unpack-one p (retain g) as = refl
    after-pack : ∀ {m s} (p : Subset m (suc s)) (q : Categorized s)
      → to-colored (pack p q) ≡ (s , p , to-word q)
    after-pack p (r , g , as) = cong (λ u → unpack u as) (read-write (_ , p , g)) ∙ unpack-one p g as
    before-unpack : ∀ {m r} (z : Marked m (suc r)) (as : V.Vec A r)
      → from-word (unpack z as) ≡ (r , write z , as)
    before-unpack (_ , p , divide g) as = cong (pack p) (restore-category (_ , divide g , as))
    before-unpack (_ , p , retain g) as = cong (pack p) (restore-category (_ , retain g , as))

  colored-block-words : ∀ m → Iso (ColoredWord m) (BlockWord m)
  Iso.fun (colored-block-words m) = from-word
  Iso.inv (colored-block-words m) = to-colored
  Iso.sec (colored-block-words m) (r , x , as) = before-unpack (read x) as
    ∙ cong (λ t → r , t , as) (write-read x)
  Iso.ret (colored-block-words m) (s , p , us) = after-pack p (categorize us)
    ∙ cong (λ v → s , p , v) (restore-word us)
