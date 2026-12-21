{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DeltaWhitehead where

open import Cubical.Foundations.Prelude hiding (lift; lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP; _×_; ≡-×)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compSurjective)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import ThirteenSeven using (A₇; E₇; module J; lower)
open import ThirteenRelation using (F; post)
open import ThirteenBinary using (δν²; module Q; bottom)
open import ThreeByThree using (send; Period)
import DeltaNuSquare
import ThirteenSeven
import OctonionicSplitting as Oct
import StemSeven.Signs as Signs
import WhiteheadReadout as W
import FourteenthDescent as D
import JamesSuspension
open IsGroupHom

-- The two sign choices in the octonionic splitting disappear on
-- ν². Its Whitehead product is the suspension of the detected class.
module Eight = JamesSuspension.Next 6 19

private
  module A = GroupStr (snd A₇)
  module B = GroupStr (snd Q.G)
  module C = Chart 1 F (sixth-stem 7)
  module R = Signs.At Q.G
  e = fst (Oct.splitting 19)

  abstract
    tail : (x : fst A₇) → fst e (1π' 21 , x) ≡ fst E₇ x
    tail x = Oct.formula 19 (1π' 21) x ∙ cong (B._· fst E₇ x) (pres1 (snd post)) ∙ B.·IdL _

    self : A.inv δν² ≡ δν²
    self = sym (GroupTheory.invUniqueL A₇ {g = δν²} {h = δν²}
      (sym (cong (δν² A.·_) (A.·IdR δν²)) ∙ ThirteenSeven.two δν² bottom))

    inverse : B.inv Q.square ≡ Q.square
    inverse = sym (GroupTheory.invUniqueL Q.G {g = Q.square} {h = Q.square}
      (sym (cong (Q.square B.·_) (B.·IdR Q.square))
        ∙ send {n = 2} J.attaching Q.top (C.period Q.top)))

abstract
  suspension : fst E₇ δν² ≡ Q.square
  suspension = sym (cong (fst e)
      (≡-× (C.period Q.top) self) ∙ tail δν²)
    ∙ Sum.rec (λ r → r) (λ r → r ∙ inverse) Q.coordinates

  nonzero : ¬ (Q.square ≡ 1π' 21)
  nonzero t = DeltaNuSquare.nonzero (sym (cong snd (retEq e (1π' 21 , δν²)))
    ∙ cong (fst lower) (tail δν² ∙ suspension ∙ t) ∙ pres1 (snd lower))

  injective : isInjective J.attaching
  injective x t = Sum.rec (λ r → r) (λ r → Empty.rec
    (nonzero (cong (fst J.attaching) (sym (sixth-stem-at-one 7) ∙ sym r) ∙ t)))
    (W.TwoCases.cases (sixth-stem 7) x)

  eight : isSurjective D.E₈
  eight = Eight.InRange.onto (1 , refl) (0 , refl) injective

  onto : isSurjective D.from-eight
  onto = compSurjective D.E₈ D.rise eight D.onto
