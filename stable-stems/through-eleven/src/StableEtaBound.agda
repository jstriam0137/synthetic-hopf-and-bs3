{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableEtaBound where

-- Remove the odd part of the integral exponent of π₁₄(S³).
-- On the stable image of the complex Hopf operation only the
-- μ coordinate survives, so this part has at most two values.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post)
open import LowProducts using (η)
open import ThreeByThree using (send; Period)
open import ThreeImage using (bottom; module JamesLift)
open import EtaTwoFibre using (next)
open import TenthSuspensions using (A; E₉)
open import LowerPeriod using (Epsilon)
import EtaTwoBottom
import NineGeometricKernel as N
import FiveLow
import ThirdExponent
import ThreeImage
import TenthBounds
import ConeNuBar
open IsGroupHom

module Strip (G : Group₀) (c : Comm G) where
  scale = Torsion.scale G c
  clean = compGroupHom (scale 9) (scale 21)

  abstract
    strip : (x : fst G) → Period 672 G (fst (scale 576) x) → Period 2048 G (fst clean x)
    strip x q = multiply G (fst clean x) 32 64
      ∙ cong (pos 32 ℤ[ G ]·_) (sym (homPresℤ· (scale 21) (fst (scale 9) x) (pos 64))
        ∙ cong (fst (scale 21)) (sym (multiply G x 64 9)))
      ∙ sym (multiply G (fst (scale 576) x) 32 21) ∙ q

    commute : {B : Group₀} (f : GroupHom B G) (x : fst B) →
      fst f (pos 21 ℤ[ B ]· (pos 9 ℤ[ B ]· x)) ≡ fst clean (fst f x)
    commute {B} f x = homPresℤ· f _ (pos 21) ∙ cong (pos 21 ℤ[ G ]·_) (homPresℤ· f x (pos 9))

Source = π'Gr 13 (S₊∙ 3)
Stable = Stem.G 11 0
E = iterate 13 2 10
module Low = Strip Source (π'-comm 12 {A = S₊∙ 3})
module High = Strip Stable (π'-comm 22 {A = S₊∙ 13})
read = compGroupHom E High.clean
D = compGroupHom next read

abstract
  eight : (x : fst Source) → Period 8 Stable (fst read x)
  eight x = cong (pos 8 ℤ[ Stable ]·_) (sym (High.commute E x))
    ∙ send {n = 8} E (fst Low.clean x) (ThirdExponent.eight 11 _ (Low.strip x (FiveLow.bound x)))

private
  module Test = ThreeImage.Test D 3 (λ x → eight (fst next x))
  h = compGroupHom (iterate 19 9 4) (π'∘∙Hom 23 (η 10))
  module L = TenthBounds.Through ConeNuBar.finish

  abstract
    zero : isInKer D (fst bottom N.b)
    zero = cong (fst read) EtaTwoBottom.first ∙ pres1 (snd read)

    erase : (c : JamesLift.Choice) → Epsilon c → isInKer D (JamesLift.ε′ c)
    erase c q = let a = JamesLift.ε′ c
                    x = fst (iterate 12 2 7) a
                in cong (fst High.clean) (Post.natural 12 2 1 HopfMap 11 a)
                  ∙ cong (fst (High.scale 21)) (sym (homPresℤ· h x (pos 9))
                    ∙ cong (fst h) (sym (homPresℤ· E₉ (fst (iterate 12 2 6) a) (pos 9)) ∙ q)
                    ∙ pres1 (snd h)) ∙ pres1 (snd (High.scale 21))

abstract
  two : ImageBound 2 (fst D)
  two = T.rec (isPropImageBound 2 (fst D))
    (λ { (c , q) → Test.two zero c (erase c q) }) L.solved
