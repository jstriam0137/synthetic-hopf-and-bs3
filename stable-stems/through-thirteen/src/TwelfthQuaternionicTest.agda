{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthQuaternionicTest where

-- E² of the top quaternionic coordinate detects all eight
-- suspensions of the ninth stem on the six-sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.FourthStem using (q; chart)
open import StableStems.ClassicalLow using ()
open import StableStems.SeventhRange using (seventh-stem)
open import HopfLiftDesuspension using (suspend-composite-at)
open import UnstableClient using (quaternionic; fourteen-seven)
open import LowProducts using (η)
open import TwelfthFourthTest using (A; E; module W; η₁₄)
import StemSeven.EtaPre as P
import SevenAlgebra
import SevenLiftDeath as D
import EtaTop
import NineKernel
import HopfCoordinates as Charts
import MuClassification as M
import SixClassification as Six
import SevenFibre
open import Cubical.Data.Unit using (tt)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective; isMono→isInjective)
import NineWhitehead as N
import CriticalSuspension as Critical
import MarkedProducts
import FiveCoextensionSquare
import FiveJames
open IsGroupHom

B = π'Gr 15 (S₊∙ 7)
C = π'Gr 17 (S₊∙ 9)
post = π'∘∙Hom 15 q
E₃ = suspMapπ'Hom {A = S₊∙ 3} 14
top : GroupHom A B
fst top x = fst (invEq (fst (quaternionic 14)) x)
snd top = makeIsGroupHom λ x y → cong fst (pres· (snd (invGroupEquiv (quaternionic 14))) x y)
read = compGroupHom top D.upper

private
  module A = GroupStr (snd A)
  module C = GroupStr (snd C)

  abstract
    on-both : (b : fst B) (a : π' 15 (S₊∙ 3)) →
      fst top (fst post b A.· fst E₃ a) ≡ b
    on-both b a = cong fst (retEq (fst (quaternionic 14)) (b , a))

    on-first : (b : fst B) → fst read (fst post b) ≡ fst D.upper b
    on-first b = cong (fst read) (sym (cong (fst post b A.·_) (pres1 (snd E₃)) ∙ A.·IdR _))
      ∙ cong (fst D.upper) (on-both b _)

abstract
  on-susp : (x : π' 15 (S₊∙ 3)) → isInKer read (fst E₃ x)
  on-susp x = cong (fst read) (sym (cong (A._· fst E₃ x) (pres1 (snd post)) ∙ A.·IdL _))
    ∙ cong (fst D.upper) (on-both _ x) ∙ pres1 (snd D.upper)

private
  abstract
    period : (x : fst A) → pos 2 ℤ[ C ]· fst read x ≡ C.1g
    period x = NineKernel.two _

    binary : (x : fst A) → isInKer read (pos 2 ℤ[ A ]· x)
    binary x = homPresℤ· read x (pos 2) ∙ period x

    natural : {n : ℕ} (v : S₊∙ 15 →∙ S₊∙ (suc n))
      (x : π' (suc n) (S₊∙ 3)) →
      isInKer read (fst (P.With.At.by v (S₊∙ 4)) (fst (suspMapπ'Hom {A = S₊∙ 3} n) x))
    natural {n} v = S.elim (λ _ → isProp→isSet (S.squash₂ _ _)) λ a →
      cong (fst read) (cong S.∣_∣₂ (sym (suspend-composite-at n 14 a v)))
      ∙ on-susp S.∣ a ∘∙ v ∣₂

    square : (v : S₊∙ 15 →∙ S₊∙ 6) → isInKer read (fst (P.With.At.by v (S₊∙ 4)) W.square)
    square v = FiveCoextensionSquare.Test.kills q chart C
      (compGroupHom (P.With.At.by v (S₊∙ 4)) read) (natural v) (period _)

    eta : (v : π' 15 (S₊∙ 4)) → isInKer (suspMapπ'Hom {A = S₊∙ 4} 14) v →
      isInKer read (fst (P.With.At.by η₁₄ (S₊∙ 4)) v)
    eta v t = let
      e = fst (quaternionic 13)
      x = fst (invEq e v)
      y = snd (invEq e v)
      p = π'∘∙Hom 14 q
      s = suspMapπ'Hom {A = S₊∙ 3} 13
      k = compGroupHom (P.With.At.by η₁₄ (S₊∙ 4)) read
      in cong (fst k) (sym (secEq e v)) ∙ pres· (snd k) (fst p x) (fst s y)
      ∙ cong₂ C._·_ (cong (fst read) (sym (P.With.commute η₁₄ q x)) ∙ on-first _
        ∙ D.natural x ∙ cong (fst D.right) (EtaTop.kills v t) ∙ pres1 (snd D.right))
        (natural η₁₄ y) ∙ C.·IdR _

module Test = TwelfthFourthTest.Test read binary square eta

abstract
  kills : (x : fst A) → isInKer E x → isInKer read x
  kills x e = T.rec (C.is-set _ _) (λ { (h , p) → Test.On.kills h p x e }) FiveJames.extension

axis = compGroupHom SevenFibre.E₆ post
include = compGroupHom axis E

module Marked where
  module With (c : M.Candidate) where
    e = fst (Six.at-six c)
    d = fst (Charts.at-nine c)
    abstract
      formula : (x : fst Six.A₆) →
        fst d ((0 , tt) , invEq e x) ≡ fst read (fst axis x)
      formula x = Charts.from-six c (invEq e x)
        ∙ cong (λ z → fst D.upper (fst SevenFibre.E₆ z)) (secEq e x)
        ∙ sym (on-first _)

      reflect : isInjective (compGroupHom axis read)
      reflect = isMono→isInjective (compGroupHom axis read) mono
        where
        mono : isMono (compGroupHom axis read)
        mono {x} {y} t = sym (secEq e x)
          ∙ cong (fst e) (cong snd (isoFunInjective (equivToIso d) ((0 , tt) , invEq e x) ((0 , tt) , invEq e y)
            (formula x ∙ t ∙ sym (formula y)))) ∙ secEq e y

abstract
  reflect : isInjective (compGroupHom axis read)
  reflect = T.rec (isPropIsInjective (compGroupHom axis read)) Marked.With.reflect M.exists

  injective : isInjective include
  injective x p = reflect x (kills _ p)

  first : (b : fst B) → fst read (fst post b) ≡ fst D.upper b
  first = on-first
