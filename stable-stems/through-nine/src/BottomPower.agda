{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BottomPower where

-- A first doubling kills the restriction to S³, so the resulting
-- map on the two-cell complex factors through S⁴. A second doubling
-- kills this quotient map. No choice of nullhomotopies is retained.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.PairCollapse using (inc; module Under)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.SphereAction as Action
import StemSeven.CircleExponents as E

private
  twice : (v : L) → power 4 v ≡ power 2 (power 2 v)
  twice v = assoc v v (power 2 v)
    ∙ cong₂ _∙_ (cong (v ∙_) (rUnit v)) (rUnit (power 2 v))

  module Pair (a : S₊ 3 → S₊ 3) (f : P.cofib a → L) where
    module Quotient (p : (x : S₊ 3) → power 2 (f (inc a x)) ≡ refl) where
      descend : P.cofib (inc a) → L
      descend (P.inl tt) = refl
      descend (P.inr x) = power 2 (f x)
      descend (P.push x i) = p x (~ i)

      q : S₊ 4 → L
      q = descend ∘ invEq (Under.sphere a)

      kill : T.∥ ((x : P.cofib a) → power 4 (f x) ≡ refl) ∥₁
      kill = T.map (λ h x → twice (f x)
        ∙ cong (power 2 ∘ descend) (sym (retEq (Under.sphere a) (P.inr x)))
        ∙ h (fst (Under.sphere a) (P.inr x)))
        (Sphere.to-null 3 q 2 (E.five (Sphere.value 3 q)))

    abstract
      null : T.∥ ((x : P.cofib a) → power 4 (f x) ≡ refl) ∥₁
      null = T.rec T.squash₁ Quotient.kill
        (Sphere.to-null 2 (f ∘ inc a) 2 (E.four (Sphere.value 2 (f ∘ inc a))))

module On (e : Enhanced) where
  open Enhanced e
  X₄ = P.cofib a₃
  X₈ = P.cofib a₇

  bottom : X₄ → X₈
  bottom = inc a₇ ∘ inc a₆ ∘ inc a₅ ∘ inc a₄

  raise : (X₈ → L) → X₈ → L
  raise f = power 4 ∘ f

  abstract
    null : (f : X₈ → L) → T.∥ ((x : X₄) → raise f (bottom x) ≡ refl) ∥₁
    null f = Pair.null a₃ (f ∘ bottom)

    scale : (f : X₈ → L) (y : S₊ 10 → X₈) →
      Sphere.value 9 (raise f ∘ y) ≡ pos 4 ℤ[ π'Gr 10 (S₊∙ 3) ]· Sphere.value 9 (f ∘ y)
    scale f y = Action.scale 9 4 (f ∘ y)
