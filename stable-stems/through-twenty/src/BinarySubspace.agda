{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinarySubspace where

-- Subspaces of an abelian group of exponent two. Membership is a proposition,
-- so a merely given representative suffices for the image and kernel tests.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import BinaryFrames using (Two)
open IsGroupHom

record Subspace (V : AbGroup ℓ-zero) : Type₁ where
  private module A = AbGroupStr (snd V)
  field
    has : fst V → Type
    prop : (x : fst V) → isProp (has x)
    base : has A.0g
    add : (x y : fst V) → has x → has y → has (x A.+ y)

  image : {X : AbGroup ℓ-zero} (f : AbGroupHom V X) → Two V →
    ((x : fst V) → isInKer f x → has x) →
    (x y : fst V) → fst f x ≡ fst f y → has x → has y
  image {X} f two ker x y same known =
    subst has (A.+Assoc x x y ∙ cong (A._+ y) (two x) ∙ A.+IdL y)
      (add x (x A.+ y) known (ker _ kill))
    where
    kill : isInKer f (x A.+ y)
    kill = pres· (snd f) x y ∙ cong (AbGroupStr._+_ (snd X) (fst f x)) (sym same)
      ∙ sym (pres· (snd f) x x) ∙ cong (fst f) (two x) ∙ pres1 (snd f)

  module Via {X Y : AbGroup ℓ-zero} (f : AbGroupHom V X) (g : AbGroupHom Y V)
    (two : Two V) (ker : (x : fst V) → isInKer f x → has x)
    (im : (y : fst Y) → has (fst g y)) where
    abstract
      all : ((x : fst V) → isInIm (compGroupHom g f) (fst f x)) → (x : fst V) → has x
      all cover x = T.rec (prop x)
        (λ { (v , e) → image f two ker (fst g v) x e (im v) }) (cover x)

open Subspace public

pull : {V X : AbGroup ℓ-zero} → Subspace V → AbGroupHom X V → Subspace X
has (pull P f) x = has P (fst f x)
prop (pull P f) x = prop P (fst f x)
base (pull P f) = subst (has P) (sym (pres1 (snd f))) (base P)
add (pull P f) x y a b = subst (has P) (sym (pres· (snd f) x y)) (add P _ _ a b)

-- The equality and kernel tests appear both in cohomology and in
-- the construction of sections. Keep their membership predicates
-- judgmentally equal to the equations used by those proofs.
equalizer : {X V : AbGroup ℓ-zero} → AbGroupHom X V → AbGroupHom X V → Subspace X
has (equalizer f g) x = fst f x ≡ fst g x
prop (equalizer {V = V} f g) x = AbGroupStr.is-set (snd V) _ _
base (equalizer f g) = pres1 (snd f) ∙ sym (pres1 (snd g))
add (equalizer {V = V} f g) x y a b = pres· (snd f) x y
  ∙ cong₂ (AbGroupStr._+_ (snd V)) a b ∙ sym (pres· (snd g) x y)

fixedBy : {V : AbGroup ℓ-zero} → AbGroupHom V V → Subspace V
fixedBy {V} f = equalizer {V = V} f idGroupHom

kernelOf : {X V : AbGroup ℓ-zero} → AbGroupHom X V → Subspace X
has (kernelOf f) x = isInKer f x
prop (kernelOf {V = V} f) x = AbGroupStr.is-set (snd V) _ _
base (kernelOf f) = pres1 (snd f)
add (kernelOf {V = V} f) x y a b =
  pres· (snd f) x y ∙ cong₂ B._+_ a b ∙ B.+IdL _
  where module B = AbGroupStr (snd V)

-- If two tests agree on the image of i, exactness makes agreement
-- constant on each fibre of δ.
abstract
  agreeOnFiber : {X Y Z V : AbGroup ℓ-zero}
    (i : AbGroupHom X Y) (δ : AbGroupHom Y Z)
    (exact : (x : fst Y) → isInKer δ x → isInIm i x)
    (two : Two Y) (f g : AbGroupHom Y V)
    (agree : (u : fst X) → fst f (fst i u) ≡ fst g (fst i u)) →
    (x y : fst Y) → fst δ x ≡ fst δ y →
    fst f x ≡ fst g x → fst f y ≡ fst g y
  agreeOnFiber {Y = Y} {V = V} i δ exact two f g agree =
    image E δ two kernel
    where
    E : Subspace Y
    E = equalizer {Y} {V} f g
    kernel : (x : fst Y) → isInKer δ x → has E x
    kernel x t = T.rec (prop E x) (λ { (v , e) → subst (has E) e (agree v) }) (exact x t)
