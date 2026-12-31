{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenThirdChart where

-- The two James axes in the preceding plane admit Moore halves.
-- The old μ̄ axis lifts to order four, and the other to an involution.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SplitKernel using (Klein; e₁; e₂)
open import KleinByKlein using (two)
open import PlaneExtension using (Line)
open import CyclicPlaneKernel using () renaming (plane to include)
open import ReflectingJamesReadout using (james; comparison)
open import SeventeenLowMarked using (twenty-three)
open import SeventeenFifthMarked using (twenty-two-five; plane)
open import EighteenThirdInput using (module At)
open import NineteenThirdTransition using (G; p; q; z)
open import NineteenThirdUpper using (c; module Bit)
open import NineteenThirdJames using (read)
open import MooreHalfComposition using () renaming (module At to Moore)
open import PlaneExchange using () renaming (c to last; b to middle)
import PlaneExtension
import MooreJamesThird
import ThirdEtaAction as Eta
open IsGroupHom

module M = Moore james 19
private module A = At twenty-three
source = compGroupHom include A.lower
Half = λ (i : fst Klein) → M.Half (fst source i)
Short = Half e₂
Long = Half e₁
X = Bit.group
Chart = GroupEquiv Line X

private
  comm : Comm X
  comm u v = kerGroup≡ Bit.scale (c (fst u) (fst v))
  swap : GroupHom Klein Klein
  swap = (λ v → snd v , fst v) , makeIsGroupHom (λ _ _ → refl)
  project : GroupHom X G
  project = fst , makeIsGroupHom (λ _ _ → refl)
  h = compGroupHom project (compGroupHom read swap)

  abstract
    obtain : (i : fst Klein) → T.∥ Half i ∥₁
    obtain i = T.rec T.squash₁ (λ r → MooreJamesThird.On.Degree.exists james r 19
      (fst source i) (send {n = 2} source i (two i))) comparison

    identifies : (i : fst Klein) (x : Half i) → fst read (fst x) ≡ i
    identifies i (x , t , d) = cong (λ v → snd (Cubical.Foundations.Equiv.invEq (fst twenty-two-five) v))
      (t ∙ sym (plane i)) ∙ cong snd (retEq (fst twenty-two-five) (fst include i))

    doubles : (i : fst Klein) (x : Half i) → pos 2 ℤ[ G ]· fst x ≡ fst q (fst p (fst include i))
    doubles i x = snd (snd x) ∙ sym (Eta.At.square 19 (fst source i))

module Given (bound : Bound 8 (fst X)) (vanish : isInKer q (fst p last)) (live : ¬ (z ≡ 1π' 22)) where
  module With (s : Short) (l : Long) where
    x = fst s
    y = fst l
    abstract
      order : Period 2 G x
      order = doubles e₂ s ∙ vanish
      double : pos 2 ℤ[ G ]· y ≡ z
      double = doubles e₁ l
      four : Period 4 G y
      four = multiply G y 2 2 ∙ cong (pos 2 ℤ[ G ]·_) double ∙ Eta.At.two 20 (fst p middle)
    short : fst X
    short = x , multiply G x 2 2 ∙ cong (pos 2 ℤ[ G ]·_) order ∙ rUnitℤ· G (pos 2)
    long : fst X
    long = y , four
    module L = PlaneExtension.At.Cyclic comm bound h short long
      (kerGroup≡ Bit.scale order) (kerGroup≡ Bit.scale four)
      (cong (fst swap) (identifies e₂ s)) (cong (fst swap) (identifies e₁ l))
      (λ t → live (sym double ∙ cong fst t)) using (chart; first-axis; second-axis)
    chart : Chart
    chart = L.chart
    abstract
      first : fst (fst (fst chart) (fone , fzero)) ≡ x
      first = cong fst L.first-axis
      second : fst (fst (fst chart) (fzero , fone)) ≡ y
      second = cong fst L.second-axis

  abstract
    exists : T.∥ Chart ∥₁
    exists = T.map2 With.chart (obtain e₂) (obtain e₁)
