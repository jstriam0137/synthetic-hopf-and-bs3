{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenNineImage where

-- The suspension image has order eight. The shorter axis survives
-- stably, while the double of the longer axis vanishes stably.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (two)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import KernelLabels using (restricted; widen)
open import DyadicScale using (doubles)
open import CyclicDyadicPair using (Independent)
open import EighteenNineBound using (X; B; c; d; E₉; image; kernel)
open import EighteenNineTenOrders using (P₉; module Tenth)
open import EighteenOctonionicCharts using (z; v; fourth; module Nine)
open import EighteenSevenEta using (stable; detected)
open import EighteenNineAttachment using (twice; suspends)
open import EighteenTenBound using (upper)
import EighteenNineBound as N
import EighteenSevenEta as S
open import EighteenNineStable using (through)
import DyadicImage
open IsGroupHom

a = fst E₉ z
b = fst E₉ v
module D = DyadicImage.At d (restricted c E₉ 3)
private
  module A = GroupStr (snd X)
  module H = GroupStr (snd B)
  module Two = Chart 1 (C 2) idGroupEquiv

  abstract
    eight : Period 8 X z
    eight = subst (Period 8 X) Nine.first (snd (fst (fst Nine.chart) (fone , fzero)))

    pair : Period 2 X v
    pair = send {n = 2} S.double S.y S.two

    kernel-two : (x : fst X) → Period 4 X x → isInKer E₉ x → Period 2 X x
    kernel-two x p h = T.rec (A.is-set _ _)
      (λ { (i , t) → subst (Period 2 X) t (send {n = 2} P₉ i (Two.period i)) })
      (Tenth.At.binary (two 1) (π'-comm 25 {A = S₊∙ 17}) N.P 2 x p (kernel x h))

abstract
  order : Period 4 B a
  order = sym (homPresℤ· E₉ z (pos 4)) ∙ suspends

  large : ¬ Period 2 B a
  large h = fourth (multiply X z 2 2 ∙ kernel-two (pos 2 ℤ[ X ]· z)
    (sym (multiply X z 4 2) ∙ eight) (homPresℤ· E₉ z (pos 2) ∙ h))

  live : ¬ (b ≡ H.1g)
  live h = detected (through v A.1g (h ∙ sym (pres1 (snd E₉))) ∙ pres1 (snd stable))

  separate : ¬ (pos 2 ℤ[ B ]· a ≡ b)
  separate h = detected (through v _ (sym (homPresℤ· E₉ z (pos 2) ∙ h)) ∙ twice)

private
  u t : fst D.image
  u = a , T.∣ (z , eight) , refl ∣₁
  t = b , T.∣ (v , widen X 1 3 (2 , refl) v pair) , refl ∣₁

  independent : Independent B 1 0 a b
  independent = doubles B 2 a ∙ order , doubles B 1 b ∙ send {n = 2} E₉ v pair ,
    (λ h → large (sym (doubles B 1 a) ∙ h)) , live ,
    (λ h → separate (sym (doubles B 1 a) ∙ h))

  module Axes = D.Axes 1 0 2 0 refl refl u t independent (image upper 3)

chart : GroupEquiv (C 4 ⊕ C 2) D.image
chart = Axes.chart

abstract
  first : fst (fst (fst chart) (fone , fzero)) ≡ a
  first = cong fst Axes.first

  second : fst (fst (fst chart) (fzero , fone)) ≡ b
  second = cong fst Axes.second
