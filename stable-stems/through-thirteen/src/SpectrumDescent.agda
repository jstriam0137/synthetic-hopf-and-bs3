{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SpectrumDescent where

-- A product of two classes which desuspend k times itself desuspends
-- k times.  We only ask for membership in the images of the iterated
-- suspensions.  No choice of lifts or of representatives is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-assoc)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; idGroupHom; GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
open import SphereSections using (πˢ; sphere≤)
open import SpectrumPairings using (module Pair; read)
open import SuspensionComposition using (S; iterate; raise)
open import HopfLiftDesuspension using (suspend-composite-at)

-- Read both inputs in a single section even with variable excess k.
read-at : (s t u k d : ℕ) → t + s ≡ u →
  GroupEquiv (πˢ s (sphere≤ (k + u))) (Stem.G s d)
read-at s t u k d p = subst (λ i → GroupEquiv (πˢ s (sphere≤ i)) (Stem.G s d))
  (sym (+-assoc k t s) ∙ cong (k +_) p) (read s (k + t) d)

-- The index of the outer map includes the suspension of the inner
-- map. Keep that successor visible even for a variable number of steps.
outer : (m d k : ℕ) → GroupHom (π'Gr (suc m) (S d)) (π'Gr (suc (k + m)) (S (k + d)))
outer m d zero = idGroupHom
outer m d (suc k) = compGroupHom (outer m d k) (suspMapπ'Hom (suc (k + m)))

private
  lift-map : (m d k : ℕ) → S (suc m) →∙ S d → S (suc (k + m)) →∙ S (k + d)
  lift-map m d zero f = f
  lift-map m d (suc k) f = suspMap (suc (k + m)) (lift-map m d k f)

  abstract
    left-map : (m d k : ℕ) (f : S (suc m) →∙ S d) →
      fst (outer m d k) ∣ f ∣₂ ≡ ∣ lift-map m d k f ∣₂
    left-map m d zero f = refl
    left-map m d (suc k) f = cong (fst (suspMapπ'Hom {A = S (k + d)} (suc (k + m))))
      (left-map m d k f)

    right-map : (n m k : ℕ) (g : S n →∙ S m) →
      fst (iterate n m k) ∣ g ∣₂ ≡ ∣ raise n m k g ∣₂
    right-map n m zero g = refl
    right-map n m (suc k) g = cong (fst (suspMapπ'Hom {A = S (k + m)} (k + n)))
      (right-map n m k g)

    composite : (m n d k : ℕ) (f : S (suc m) →∙ S d) (g : S n →∙ S m) →
      fst (outer n d k) ∣ f ∘∙ suspMap n g ∣₂ ≡
      ∣ lift-map m d k f ∘∙ suspMap (k + n) (raise n m k g) ∣₂
    composite m n d zero f g = refl
    composite m n d (suc k) f g = cong (fst (suspMapπ'Hom {A = S (k + d)} (suc (k + n))))
      (composite m n d k f g)
      ∙ cong ∣_∣₂ (suspend-composite-at (suc (k + m)) (suc (k + n))
        (lift-map m d k f) (suspMap (k + n) (raise n m k g)))

module From (m n d k : ℕ) {F G H : Group₀}
  (left : GroupEquiv F (π'Gr (suc (k + m)) (S (k + d))))
  (right : GroupEquiv G (π'Gr (k + n) (S (k + m))))
  (out : GroupEquiv (π'Gr (suc (k + n)) (S (k + d))) H) where
  open Pair (k + m) (k + n) (S (k + d)) left right out public
  suspension = compGroupHom (outer n d k) (GroupEquiv→GroupHom out)

  abstract
    factors : (x : fst F) (y : fst G) →
      isInIm (outer m d k) (fst (fst left) x) →
      isInIm (iterate n m k) (fst (fst right) y) →
      isInIm suspension (product x y)
    factors x y = T.rec2 T.squash₁ (λ { (a , p) (b , q) → lifts a b p q })
      where
      lifts : (a : fst (π'Gr (suc m) (S d))) (b : fst (π'Gr n (S m))) →
        fst (outer m d k) a ≡ fst (fst left) x →
        fst (iterate n m k) b ≡ fst (fst right) y →
        isInIm suspension (product x y)
      lifts = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁))
        λ f g p q → T.∣ ∣ f ∘∙ suspMap n g ∣₂ ,
          cong (fst (fst out)) (composite m n d k f g)
          ∙ sym (evaluate x y (lift-map m d k f) (raise n m k g)
            (sym p ∙ left-map m d k f) (sym q ∙ right-map n m k g)) ∣₁
