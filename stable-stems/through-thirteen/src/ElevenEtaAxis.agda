{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaAxis where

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


open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
import Cubical.HITs.SetTruncation as ST
open import ElevenToNine using (read; test)
open import ElevenIntegral using (H)
open import BinaryJamesFour using (E)
open import UnstableClient using (quaternionic)
open import LowProducts using (η)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.FourthStem using (q)
open import StableStems.Range using (module Stem)
open import NineWhitehead using () renaming (module W to Square)
open import NineProducts using (by-η; compatible)
open import NineClassification using (first; second)
import TwelfthLower
import TwelfthFourthTest as U
import TwelfthQuaternionicTest as Q
import StemSeven.EtaPre as P
import SevenLiftDeath as D
import EighthClassification as Eight
import EtaTop

private
  module X = GroupStr (snd Eleven)
  module B = GroupStr (snd U.A)
  module Y = GroupStr (snd TwelfthLower.AtSix.A)
  module C = GroupStr (snd Q.C)
  v = U.η₁₄
  pre = P.With.At.by v (S₊∙ 4)
  d = compGroupHom pre Q.read

  abstract
    depends : (x y : fst U.A) → fst U.E x ≡ fst U.E y → fst Q.read x ≡ fst Q.read y
    depends x y t = GroupTheory.·CancelR Q.C (C.inv (fst Q.read y))
      (cong (fst Q.read x C.·_) (sym (presinv (snd Q.read) y))
        ∙ sym (pres· (snd Q.read) x (B.inv y))
        ∙ Q.kills (x B.· B.inv y) (pres· (snd U.E) x (B.inv y)
          ∙ cong₂ Y._·_ t (presinv (snd U.E) y) ∙ Y.·InvR _)
        ∙ sym (C.·InvR (fst Q.read y)))

    suspend : (x : fst H) → fst (Right.by-η (S₊∙ 5) 13) (fst E x) ≡ fst U.E (fst pre x)
    suspend = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (sym (suspend-composite-at 14 15 f (η 12)))

    natural : (y : π' 14 (S₊∙ 3)) → isInKer d (fst EtaTop.E₃ y)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong (fst Q.read) (cong ST.∣_∣₂ (sym (suspend-composite-at 13 14 f v)))
      ∙ Q.on-susp ST.∣ f ∘∙ v ∣₂

    compare : (x : fst H) → fst d x ≡ fst D.right (fst EtaTop.read x)
    compare x = let
      e = fst (quaternionic 13)
      a = fst (invEq e x)
      b = snd (invEq e x)
      in cong (fst d) (sym (secEq e x)) ∙ pres· (snd d) (fst EtaTop.post a) (fst EtaTop.E₃ b)
      ∙ cong₂ C._·_ (cong (fst Q.read) (sym (P.With.commute v q a)) ∙ Q.first _
        ∙ D.natural a) (natural b) ∙ C.·IdR _

-- The value before multiplication by η² is determined on every
-- suspension. It is the stabilized quaternionic projection times η.
abstract
  on-susp : (x : fst H) →
    fst (fst N.stable) (fst read (fst E x)) ≡ fst by-η (fst Square.E (fst EtaTop.read x))
  on-susp x = cong (fst K.stable)
    (sym (Q.first _) ∙ depends (fst Q.axis _) (fst pre x)
      (secEq (fst W.split) _ ∙ suspend x) ∙ compare x)
    ∙ compatible (fst EtaTop.read x)

private
  f = compGroupHom by-η by-η²
  g = compGroupHom (GroupEquiv→GroupHom Eight.stable) f

  abstract
    axis₁ : isInKer g Eight.e₁
    axis₁ = T.rec (X.is-set _ _) (λ c → cong (fst f) Eight.first
      ∙ cong (fst by-η²) (sym (first c)) ∙ EtaSquaredPlane.on-plane c (1 , tt) (0 , tt)) exists

    axis₂ : isInKer g Eight.e₂
    axis₂ = T.rec (X.is-set _ _) (λ c → cong (fst f) Eight.second
      ∙ cong (fst by-η²) (sym (second c)) ∙ EtaSquaredPlane.on-plane c (0 , tt) (1 , tt)) exists

    plane : (v : fst Eight.Klein) → isInKer g v
    plane (i , j) = ℤ/2-elim {A = λ a → (b : fst C₂) → isInKer g (a , b)}
      (ℤ/2-elim {A = λ b → isInKer g ((0 , tt) , b)} (pres1 (snd g)) axis₂)
      (ℤ/2-elim {A = λ b → isInKer g ((1 , tt) , b)} axis₁
        (pres· (snd g) Eight.e₁ Eight.e₂ ∙ cong₂ X._·_ axis₁ axis₂ ∙ X.·IdL _)) i j

abstract
  eta-cube : (x : fst (Stem.G 8 0)) → isInKer f x
  eta-cube x = cong (fst f) (sym (secEq (fst Eight.stable) x))
    ∙ plane (invEq (fst Eight.stable) x)

  zero : (x : fst H) → isInKer test (fst E x)
  zero x = cong (fst by-η²) (on-susp x) ∙ eta-cube _
