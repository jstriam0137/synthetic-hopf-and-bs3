{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenOctonionStep where

-- The extra factor in the octonionic product is the stable
-- twelfth stem. Its vanishing leaves suspension alone.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import BS3OctonionicProjection using (projection)
import OctonionicSplitting as Oct
import TwelfthStable
open IsGroupHom

A₇ = π'Gr 25 (S₊∙ 7)
A₈ = π'Gr 26 (S₊∙ 8)
E₇ = suspMapπ'Hom {A = S₊∙ 7} 25
private
  e = fst (Oct.splitting 25)
  module B = GroupStr (snd A₈)
  post = π'∘∙Hom 26 projection

  abstract
    value : (x : π' 27 (S₊∙ 15)) (y : fst A₇) → fst e (x , y) ≡ fst E₇ y
    value x y = Oct.formula 25 x y ∙ cong (B._· fst E₇ y)
      (cong (fst post) (isContr→isProp (TwelfthStable.stable 1) x (1π' 27)) ∙ pres1 (snd post))
      ∙ B.·IdL _

abstract
  onto : isSurjective E₇
  onto y = let x , z = invEq e y in T.∣ z , sym (value x z) ∙ secEq e y ∣₁

  mono : isInjective E₇
  mono y t = let x = 1π' 27 {A = S₊∙ 15} in
    cong snd (sym (retEq e (x , y)) ∙ cong (invEq e)
      (value x y ∙ t ∙ sym (pres1 (snd (Oct.splitting 25)))) ∙ retEq e (x , 1π' 26 {A = S₊∙ 7}))

step : GroupEquiv A₇ A₈
step = BijectionIsoToGroupEquiv (bijIso E₇ mono onto)
