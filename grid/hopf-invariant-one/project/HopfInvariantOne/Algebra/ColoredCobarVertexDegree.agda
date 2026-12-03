{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarVertexDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-suc)
open import Cubical.Data.List.Base using (List)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology using (degree)
import HopfInvariantOne.Algebra.ColoredCobarReducedCoupling as Cp
import HopfInvariantOne.Algebra.ColoredBlockDegree as Local

-- The usual bar cochain degree is this count minus one.
vertices : ∀ {m k} → Cell m k → ℕ
vertices no-colors = zero
vertices (skip x) = vertices x
vertices (end x) = suc (vertices x)
vertices (more x) = suc (vertices x)
size : ∀ {m k} (x : Cell m k) → vertices x ≡ k + degree x
size no-colors = refl
size (skip x) = size x
size (end x) = cong suc (size x)
size {k = k} (more x) = cong suc (size x) ∙ sym (+-suc k (degree x))

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  module Q = Cp.At A combine V twice
  module B = Q.B
  module L = Local.At V twice
  open AbGroupStr (V .snd) renaming (_+_ to _⊕_)

  block-degree : ∀ {m k} (f g : B.C m k) (x : Cell m k)
    → (∀ t → suc (vertices t) ≡ vertices x → f t ≡ g t) → B.δ f x ≡ B.δ g x
  block-degree {k = k} f g x h = L.δ-degree f g x (λ t p → h t
    (cong suc (size t) ∙ sym (+-suc k (degree t)) ∙ cong (k +_) p ∙ sym (size x)))

  private
    erase-degree : ∀ {m k} (f g : B.C m k) (x : Cell m (suc k))
      → (∀ t → suc (vertices t) ≡ vertices x → f t ≡ g t) → B.erase f x ≡ B.erase g x
    erase-degree f g (skip x) h = erase-degree (λ t → f (skip t)) (λ t → g (skip t)) x (λ t → h (skip t))
    erase-degree f g (end x) h = h (skip x) refl
    erase-degree f g (more x) h = refl

  coupling-degree : ∀ {m r} (f g : Q.W m r) (as : Vec.Vec A (suc r)) (x : Cell m (suc (suc r)))
    → (∀ ts t → suc (vertices t) ≡ vertices x → f ts t ≡ g ts t)
    → Q.c-step f as x ≡ Q.c-step g as x
  coupling-degree f g as (skip x) h = coupling-degree (λ ts t → f ts (skip t)) (λ ts t → g ts (skip t))
    as x (λ ts t → h ts (skip t))
  coupling-degree f g as (more x) h = coupling-degree (λ ts t → f ts (more t)) (λ ts t → g ts (more t))
    as x (λ ts t p → h ts (more t) (cong suc p))
  coupling-degree f g (a Vec.∷ Vec.[]) (end x) h = refl
  coupling-degree f g (a Vec.∷ b Vec.∷ as) (end x) h = cong₂ _⊕_
    (cong (λ v → Q.sum v (combine a b)) (funExt (λ z → erase-degree
      (λ t → f (z Vec.∷ as) (end t)) (λ t → g (z Vec.∷ as) (end t)) x
      (λ t p → h (z Vec.∷ as) (end t) (cong suc p)))))
    (coupling-degree (λ ts t → f (a Vec.∷ ts) (end t)) (λ ts t → g (a Vec.∷ ts) (end t))
      (b Vec.∷ as) x (λ ts t p → h (a Vec.∷ ts) (end t) (cong suc p)))
