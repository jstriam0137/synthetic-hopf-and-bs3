{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenToNine where

-- Precompose by η₁₆ and invert the Hopf-axis isomorphism in stem twelve.
-- Stabilization lands back in stem nine. The product with η² detects
-- whether the recovered bottom element complements the marked line.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupHom; invGroupEquiv)
open import MuClassification using (C₂; Candidate; exists; with-representative; module Charts)
open import NineGeometricKernel using (b)
open import NineDetector using (Choice)
open import NineClassification using (module Shear)
open import MuProduct using (Nine; Eleven; by-η²; module Right; module EtaSquaredPlane)
open import EleventhDescent using (A)
import NineGeometric
import NineSplitting as N
import NineQuotient as L
import NineKernel as K
import HopfCoordinates as H
import SixClassification as S
import FiveClassification as F
import SevenFibre
import SevenLiftDeath
import TwelfthFifthImage as W
open IsGroupHom

read = compGroupHom (Right.by-η (S₊∙ 5) 13)
  (GroupEquiv→GroupHom (invGroupEquiv W.split))

up = compGroupHom (GroupEquiv→GroupHom N.stable) by-η²
test : GroupHom A Eleven
test = compGroupHom read up

private
  module X = GroupStr (snd Eleven)
  o i : fst C₂
  o = 0 , tt
  i = 1 , tt

  module At (c : Candidate) where
    low = fst (with-representative c)
    e = Charts.twelve-three low
    abstract
      compare : (v : fst S.P) →
        fst (fst (L.at-eleven c)) v ≡ fst (fst N.stable) (fst v , fst (fst e) (snd v))
      compare (x , y) = L.survived c (x , y)
        ∙ cong (fst K.stable) (H.from-six c (x , y) ∙
          cong (λ z → fst SevenLiftDeath.upper (fst SevenFibre.E₆ z))
            (cong (fst (fst S.suspension)) (cong (fst (fst F.suspension))
              (Charts.quaternionic low x y))))

      plane : (x y : fst C₂) → isInKer up (x , fst (fst e) (y , o))
      plane x y = cong (fst by-η²) (sym (compare v)
        ∙ cong (fst (fst (L.at-eleven c))) (sym (Shear.back v)))
        ∙ EtaSquaredPlane.on-plane c (fst (Shear.shear v)) y
        where
        v : fst S.P
        v = x , y , o

  abstract
    zero : (x : fst C₂) → isInKer up (x , GroupStr.1g (snd NineGeometric.A))
    zero x = T.rec (X.is-set _ _) (λ c → cong (λ y → fst up (x , y))
      (sym (pres1 (snd (At.e c)))) ∙ At.plane c x o) exists

    line : (x : fst C₂) → isInKer up (x , b)
    line x = T.rec (X.is-set _ _) (λ c → cong (λ y → fst up (x , y))
      (sym (Charts.mark (At.low c))) ∙ At.plane c x i) exists

select : (v : fst N.D) → ¬ isInKer up v → Choice
select (x , y) nz = y ,
  (λ p → nz (cong (λ t → fst up (x , t)) p ∙ zero x)) ,
  (λ p → nz (cong (λ t → fst up (x , t)) p ∙ line x))

choice : (z : fst A) → ¬ isInKer test z → Choice
choice z = select (fst read z)
