{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaTop where

-- The quaternionic top coordinate, suspended twice, is constant
-- on fibres of E₄. Thus E₄(q η₇ σ₈) lies outside the image of E₄ E₃.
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
open import StableStems.ClassicalLow using (first)
open import StableStems.SeventhRange using (seventh-stem)
open import HopfLiftDesuspension using (suspend-composite-at)
open import UnstableClient using (quaternionic; fourteen-seven)
open import LowProducts using (η)
open import EtaKernelTests using (A; E; module W; η₁₃)
import StemSeven.EtaPre as P
import SevenAlgebra
import SevenDescent as D
import NineWhitehead as N
import CriticalSuspension as Critical
import MarkedProducts
import FiveCoextensionSquare
import FiveJames
import EtaKernelTests
open IsGroupHom

B = π'Gr 14 (S₊∙ 7)
C = π'Gr 16 (S₊∙ 9)
post = π'∘∙Hom 14 q
E₃ = suspMapπ'Hom {A = S₊∙ 3} 13
top : GroupHom A B
fst top x = fst (invEq (fst (quaternionic 13)) x)
snd top = makeIsGroupHom λ x y → cong fst (pres· (snd (invGroupEquiv (quaternionic 13))) x y)
read = compGroupHom top D.upper
target = fst E (fst post N.bottom)

private
  module A = GroupStr (snd A)
  module B = GroupStr (snd B)
  module C = GroupStr (snd C)
  module F = GroupStr (snd (π'Gr 15 (S₊∙ 5)))
  module E₉ = Critical.Square
  right = P.With.At.by (η 12) (S₊∙ 9)
  G₇ = π'Gr 13 (S₊∙ 7)
  G₉ = π'Gr 15 (S₊∙ 9)
  EE = compGroupHom (suspMapπ'Hom {A = S₊∙ 7} 13) (suspMapπ'Hom {A = S₊∙ 8} 14)
  module Order = Chart 1 (π'Gr 16 (S₊∙ 16)) (first 13)
  module Seven = Chart 119 G₇ fourteen-seven
  module Nine = Chart 239 G₉ (seventh-stem 0)

  abstract
    on-both : (b : fst B) (a : π' 14 (S₊∙ 3)) →
      fst top (fst post b A.· fst E₃ a) ≡ b
    on-both b a = cong fst (retEq (fst (quaternionic 13)) (b , a))

    on-first : (b : fst B) → fst read (fst post b) ≡ fst D.upper b
    on-first b = cong (fst read) (sym (cong (fst post b A.·_) (pres1 (snd E₃)) ∙ A.·IdR _))
      ∙ cong (fst D.upper) (on-both b _)

    twice : (x : fst G₉) → pos 2 ℤ[ C ]· fst right x ≡ 1π' 17
    twice = S.elim (λ _ → isProp→isSet (S.squash₂ _ _)) λ f →
      sym (homPresℤ· (π'∘∙Hom 16 f) S.∣ η 13 ∣₂ (pos 2))
      ∙ cong (fst (π'∘∙Hom 16 f)) (Order.period S.∣ η 13 ∣₂)
      ∙ pres1 (snd (π'∘∙Hom 16 f))

    suspend : (x : fst G₇) → fst D.upper (S.map (_∘∙ η 11) x) ≡ fst right (fst EE x)
    suspend = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong S.∣_∣₂ (cong (suspMap 15) (suspend-composite-at 13 14 f (η 11))
        ∙ suspend-composite-at 14 15 (suspMap 13 f) (η 12))

    vanishes : (x : fst G₇) → fst D.upper (S.map (_∘∙ η 11) x) ≡ 1π' 17
    vanishes x = suspend x ∙ cong (fst right) (sym (snd even))
      ∙ homPresℤ· right (fst even) (pos 2) ∙ twice (fst even)
      where
      even : Σ[ y ∈ fst G₉ ] pos 2 ℤ[ G₉ ]· y ≡ fst EE x
      even = Nine.divide 119 2 refl (fst EE x) (sym (homPresℤ· EE x (pos 120))
        ∙ cong (fst EE) (Seven.period x) ∙ pres1 (snd EE))

abstract
  on-susp : (x : π' 14 (S₊∙ 3)) → isInKer read (fst E₃ x)
  on-susp x = cong (fst read) (sym (cong (A._· fst E₃ x) (pres1 (snd post)) ∙ A.·IdL _))
    ∙ cong (fst D.upper) (on-both _ x) ∙ pres1 (snd D.upper)

private
  abstract
    period : (x : fst A) → pos 2 ℤ[ C ]· fst read x ≡ C.1g
    period x = sym (homPresℤ· D.upper (fst top x) (pos 2))
      ∙ cong (fst D.upper) (SevenAlgebra.source _) ∙ pres1 (snd D.upper)

    binary : (x : fst A) → isInKer read (pos 2 ℤ[ A ]· x)
    binary x = homPresℤ· read x (pos 2) ∙ period x

    natural : {n : ℕ} (v : S₊∙ 14 →∙ S₊∙ (suc n))
      (x : π' (suc n) (S₊∙ 3)) →
      isInKer read (fst (P.With.At.by v (S₊∙ 4)) (fst (suspMapπ'Hom {A = S₊∙ 3} n) x))
    natural {n} v = S.elim (λ _ → isProp→isSet (S.squash₂ _ _)) λ a →
      cong (fst read) (cong S.∣_∣₂ (sym (suspend-composite-at n 13 a v)))
      ∙ on-susp S.∣ a ∘∙ v ∣₂

    square : (v : S₊∙ 14 →∙ S₊∙ 6) → isInKer read (fst (P.With.At.by v (S₊∙ 4)) W.square)
    square v = FiveCoextensionSquare.Test.kills q chart C
      (compGroupHom (P.With.At.by v (S₊∙ 4)) read) (natural v) (period _)

    eta : (v : π' 14 (S₊∙ 4)) → isInKer read (fst (P.With.At.by η₁₃ (S₊∙ 4)) v)
    eta v = let
      e = fst (quaternionic 12)
      x = fst (invEq e v)
      y = snd (invEq e v)
      p = π'∘∙Hom 13 q
      s = suspMapπ'Hom {A = S₊∙ 3} 12
      k = compGroupHom (P.With.At.by η₁₃ (S₊∙ 4)) read
      in cong (fst k) (sym (secEq e v)) ∙ pres· (snd k) (fst p x) (fst s y)
      ∙ cong₂ C._·_ (cong (fst read) (sym (P.With.commute η₁₃ q x)) ∙ on-first _ ∙ vanishes x)
        (natural η₁₃ y) ∙ C.·IdR _

  module Test = EtaKernelTests.Test read binary square eta

abstract
  kills : (x : fst A) → isInKer E x → isInKer read x
  kills x e = T.rec (C.is-set _ _) (λ { (h , p) → Test.On.kills h p x e }) FiveJames.extension

  outside : (x : π' 14 (S₊∙ 3)) → fst E (fst E₃ x) ≡ target → ⊥
  outside x p = MarkedProducts.ση-nonzero (sym Critical.Lifts.E-ση ∙ sym N.agree
    ∙ cong (fst E₉.E) (sym N.desuspend ∙ sym (on-first N.bottom) ∙ gone)
    ∙ pres1 (snd E₉.E))
    where
    a b : fst A
    a = fst post N.bottom
    b = fst E₃ x
    gone : fst read a ≡ C.1g
    gone = sym (C.·IdR _) ∙ sym (cong (fst read a C.·_)
      (presinv (snd read) b ∙ cong C.inv (on-susp x) ∙ GroupTheory.inv1g C))
      ∙ sym (pres· (snd read) a (A.inv b)) ∙ kills _
        (pres· (snd E) a (A.inv b) ∙ cong₂ F._·_ (sym p) (presinv (snd E) b) ∙ F.·InvR _)
