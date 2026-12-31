{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwelveNuSquare where

-- ν₁₂ annihilates W₁₅, because a half of W₁₅ factors through a
-- seventh-stem map. Naturality transfers this to W₁₂ν₂₃² = 0.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import WhiteheadHalfFifteen using (outer; inner; half; twice; factors)
open import JoinInterchange using (normalize-many)
import TwelveSquareTransfer
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import LowProducts using (module StableRight; ν; ν·ν; module νν)
open import SuspensionComposition using (raise)
import CyclicComposition
import JamesGap
import NullHopf
import MarkedNullHopf
open ST using (∣_∣₂)
open IsGroupHom

module J = JamesGap.At 10 26
private module D = TwelveSquareTransfer.For (ν 6)
private
  module P = CyclicComposition.At 7 6 (S₊∙ 12) 22 238
    (third-stem 7) (seventh-stem 6) (ν 7) (σ 6)
    (third-stem-at-one 7) (seventh-stem-at-one 6)
  post = π'∘∙Hom 28 (ν 7)
  pre = StableRight.precompose 7 13 inner (S₊∙ 12)
  e = sixth-stem 15
  d = J.Current.attaching

  abstract
    killed : isInKer post half
    killed = cong (fst post) (sym factors) ∙ cong ∣_∣₂ (sym (∘∙-assoc (ν 7) outer inner))
      ∙ cong (fst pre) (P.vanishes (NullHopf.other-order MarkedNullHopf.full) (ν 7) outer)
      ∙ pres1 (snd pre)

    source : T.∥ D.Null ∥₁
    source = Iso.fun ST.PathIdTrunc₀Iso
      (cong ∣_∣₂ (cong (_∘∙ D.A.W) (normalize-many 13 10 1 (ν 6)))
        ∙ cong (fst post) (sym twice) ∙ homPresℤ· post half (pos 2)
        ∙ cong (pos 2 ℤ[ π'Gr 28 (S₊∙ 12) ]·_) killed ∙ rUnitℤ· _ (pos 2))

    left : νν.left 15 ≡ D.left
    left = cong (raise 13 10 12) (refl {x = ν 6}) ∙ sym (normalize-many 13 10 12 (ν 6))

    right : νν.right 15 ≡ D.right
    right = sym (normalize-many 13 10 15 (ν 6))

abstract
  product : ∣ D.B.W ∘∙ (νν.left 15 ∘∙ νν.right 15) ∣₂ ≡ 1π' 29
  product = cong (fst d) (cong ∣_∣₂ (cong₂ _∘∙_ left right))
    ∙ T.rec (ST.squash₂ _ _) (λ z → cong ∣_∣₂ (D.square z)) source

  zero : (x : π' 29 (S₊∙ 23)) → isInKer d x
  zero x = ℤ/2-elim {A = λ j → fst (fst e) j ≡ x → isInKer d x}
    (λ t → cong (fst d) (sym t ∙ pres1 (snd e)) ∙ pres1 (snd d))
    (λ t → cong (fst d) (sym t ∙ sixth-stem-at-one 15 ∙ sym (ν·ν 15)) ∙ product)
    (invEq (fst e) x) (secEq (fst e) x)

  injective : isInjective J.E
  injective = J.mono (5 , refl) (4 , refl) zero
