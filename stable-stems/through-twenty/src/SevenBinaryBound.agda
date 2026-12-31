{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenBinaryBound where

-- The two James kernels bound the 2-primary part by 32, and its
-- fourth multiples by 2. Transfer through 3 is explicit throughout.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; inverse)
open import StemThree.FiniteFamilyBound
open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)
open import StemThree.GroupImageBound using (extension; kernel-read)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import EighthClassification using (eighth-stem)
open import FourteenthSixDescent using (A₆; A₇; E₆)
open import FourteenFifthKernelMark using (up)
open import SevenRestriction using (encode; u; one)
import FourteenthSixDescent as J
import FourteenthFiveDescent as K
import FourteenthJamesImage as I
import FourteenSixBinaryBound as B
import FourteenFifthBounds as F
import SevenThirdChart
import JamesCupLift
open IsGroupHom

module Eight = Torsion A₇ (π'-comm 19 {A = S₊∙ 7}) 8
Binary = Eight.group
include : GroupHom Binary A₇
include = fst , makeIsGroupHom (λ _ _ → refl)
comm : Comm Binary
comm x y = kerGroup≡ Eight.scale (π'-comm 19 {A = S₊∙ 7} (fst x) (fst y))

private
  module A = GroupStr (snd A₇)
  module Cup = JamesCupLift.At 4 using (Agreement; James)
  module Top = SevenThirdChart.At F.nine using (exponent)
  e = eighth-stem 3

abstract
  exponent : (x : fst A₇) → Period 24 A₇ x
  exponent x = sym (A.·IdR _) ∙ cong ((pos 24 ℤ[ A₇ ]· x) A.·_) (sym (Top.exponent x))
    ∙ sym (distrℤ· A₇ x (pos 24) (pos 192))
    ∙ multiply A₇ x 3 72 ∙ cong (pos 3 ℤ[ A₇ ]·_) (F.seven x) ∙ rUnitℤ· A₇ (pos 3)

  restrict : (z : fst Binary) → isInIm E₆ (pos 3 ℤ[ A₇ ]· fst z) → isInIm B.next (fst z)
  restrict (z , p) = T.map (λ { (v , t) → (pos 3 ℤ[ A₆ ]· v , sym (multiply A₆ v 4 3) ∙ F.six v) ,
    homPresℤ· E₆ v (pos 3) ∙ cong (pos 3 ℤ[ A₇ ]·_) t ∙ snd (inverse 8 3 3 1 refl) A₇ z p })

  twice : (x : fst Binary) → isInIm B.next (pos 2 ℤ[ A₇ ]· fst x)
  twice x = restrict (pos 2 ℤ[ A₇ ]· fst x ,
    send {n = 8} (Torsion.scale A₇ (π'-comm 19 {A = S₊∙ 7}) 2) (fst x) (snd x))
    (subst (isInIm E₆) (multiply A₇ (fst x) 3 2) (J.six (fst x)))

  fourth : (x : fst Binary) → isInIm (compGroupHom up E₆) (pos 4 ℤ[ A₇ ]· fst x)
  fourth x = T.rec T.squash₁ (λ { ((z , p) , t) → T.map (λ { (v , q) → v ,
    cong (fst E₆) q ∙ homPresℤ· E₆ z (pos 2) ∙ cong (pos 2 ℤ[ A₇ ]·_) t
    ∙ sym (multiply A₇ (fst x) 2 2) }) (B.restrict (pos 2 ℤ[ A₆ ]· z ,
      send {n = 4} (Torsion.scale A₆ (π'-comm 18 {A = S₊∙ 6}) 2) z p) (K.doubled z)) }) (twice x)

  small : ImageBound 2 (pos 4 ℤ[ Binary ]·_)
  small l f = T.map (λ { (v , t) → v , λ i j p → kerGroup≡ Eight.scale
    (homPresℤ· include (f i) (pos 4) ∙ t i j p ∙ sym (homPresℤ· include (f j) (pos 4))) })
    (image-via (λ z → pos 4 ℤ[ A₇ ]· fst z) (fst (compGroupHom up E₆)) fourth
      (image-postcompose (fst up) (fst E₆) B.image) l f)

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  module R = I.At h p
  read = compGroupHom include R.coords
  abstract
    lift : (x : fst Binary) → isInKer read x → isInIm B.next (fst x)
    lift x r = restrict x (J.At.triple h p (fst x)
      (sym (secEq (fst e) (fst R.james (fst x))) ∙ cong (fst (fst e)) r ∙ pres1 (snd e)))

    bound : Bound 32 (fst Binary)
    bound = extension idGroupHom read {m = 4} {n = 8} plane kernel
      where
      plane : ImageBound 4 (fst read)
      plane l f = isomorphism-bound (invIso (Iso-Fin×Fin-Fin· {2} {2})) (fin-bound 4)
        l (λ i → fst read (f i))
      kernel : ImageBound 8 (kernel-read idGroupHom read)
      kernel l f = T.map (λ { (t , q) → t , λ i j r → kerGroup≡ Eight.scale (q i j r) })
        (image-via (kernel-read include read) (fst B.next) (λ { (x , e) → lift x e })
          (source-bound (fst B.next) B.bound) l f)
