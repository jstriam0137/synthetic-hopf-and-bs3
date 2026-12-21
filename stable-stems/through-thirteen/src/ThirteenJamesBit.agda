{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenJamesBit where

-- The first James invariant, after multiplication by 63, takes
-- precisely the two values 0 and E²z. This detects a direct factor
-- of π₁₆(S³) without choosing a witness to the James comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PointedJamesReadout using (james; comparison)
open import ThirdJamesMark using (module L)
open import JamesMuAxis using (G) renaming (H to A)
open import JamesMuPoint using (x; q; nonzero; twice) renaming (james to reads)
import ElevenLowExponent
import ThirteenJamesKernel
import TwoValueRetraction
import JamesTest
open IsGroupHom

H = L.H james 14
test = compGroupHom (Torsion.scale G (π'-comm 14 {A = S₊∙ 3}) 63) H

abstract
  value : fst H x ≡ q
  value = T.rec (S.squash₂ _ _) (reads james) comparison

  marked : fst test x ≡ q
  marked = cong (fst H) (sym (GroupStr.·IdR (snd G) _)
    ∙ snd (inverse 2 63 1 31 refl) G x twice) ∙ value

private
  module At (p : JamesTest.Agreement james) where
    module J = ThirteenJamesKernel.At james p
    abstract
      cases : (y : fst G) → T.∥ (fst test y ≡ 1π' 16) ⊎ (fst test y ≡ fst test x) ∥₁
      cases y = J.cover (fst test x) (J.exact (pos 63 ℤ[ G ]· x)) (send {n = 2} test x twice)
        (λ z → nonzero (sym marked ∙ z)) _ (cong (pos 8 ℤ[ A ]·_) (homPresℤ· H y (pos 63))
          ∙ sym (multiply A (fst H y) 8 63) ∙ ElevenLowExponent.five _) (J.exact (pos 63 ℤ[ G ]· y))

  abstract
    cases : (y : fst G) → T.∥ (fst test y ≡ 1π' 16) ⊎ (fst test y ≡ fst test x) ∥₁
    cases y = T.rec T.squash₁ (λ p → At.cases p y) comparison

module Bit = TwoValueRetraction.At test x twice (λ z → nonzero (sym marked ∙ z)) cases
open Bit public using (read; section; evaluation; module Axis)

abstract
  reads-one : fst read x ≡ (1 , tt)
  reads-one = Bit.marked
