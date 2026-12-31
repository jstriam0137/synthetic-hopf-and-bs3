{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthPrimaryBound where

-- Pass from a finite-stage estimate to a bound on the entire
-- binary subgroup. Only the odd factor is retained.
open import Cubical.Foundations.Prelude
import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesResidual using (module Cokernel)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via)
open import FourteenthUpper using (from-five; module Along; reduce; six-from-five)
open import FourteenthDescent using (Stable)
open import FifthImageCancellation using (from-four; module Cancel)
open import FifthJamesDescent using (C; E)
open import FifthJamesSurjection using (onto)
open import FourteenthFiniteJames using (module V)
open import StemSeven.JamesReading using (module M)
open import FourteenQuaternionicAxis using (νd; module Binary) renaming (scale to times45)
open import FourteenthBottom using (twice)
import BinaryDetection
open IsGroupHom

module Primary = BinaryDetection.At Stable (π'-comm 28 {A = S₊∙ 16})
open Primary using (Part; scale)
private
  module A = GroupStr (snd Stable)
  module B = Cokernel E (π'-comm 17 {A = S₊∙ 5}) using (Q; kernel; kills; project)
  triple = scale 3
  low = Torsion.scale C (π'-comm 17 {A = S₊∙ 5})

module Transfer (k n : ℕ) where
  m = suc (2 · n)
  Estimate = (x : π' 18 M.stage) → isInIm E (pos (2 ^ k) ℤ[ C ]· fst (low m) (fst V.realize x))
  private
    read = compGroupHom (low m) B.project

    abstract
      bottom : (v : π' 18 (S₊∙ 4)) → isInKer read (fst E v)
      bottom v = B.kills _ T.∣ pos m ℤ[ π'Gr 17 (S₊∙ 4) ]· v , homPresℤ· E v (pos m) ∣₁

      period : Estimate → (x : fst C) → pos (2 ^ k) ℤ[ B.Q ]· fst read x ≡ GroupStr.1g (snd B.Q)
      period b x = T.rec (GroupStr.is-set (snd B.Q) _ _) (λ { (v , t) →
        cong (pos (2 ^ k) ℤ[ B.Q ]·_) (cong (fst read) (sym t))
        ∙ sym (homPresℤ· B.project (fst (low m) (fst V.realize v)) (pos (2 ^ k)))
        ∙ B.kills _ (b v) }) (onto x)

  abstract
    descend : Estimate → (x : fst C) → isInIm E (pos m ℤ[ C ]· x)
    descend b x = B.kernel _ (Cancel.cancel read bottom k (period b) x)

module Lower (n : ℕ)
  (down : (x : fst C) → isInIm E (pos (suc (2 · n)) ℤ[ C ]· x)) where
  m = suc (2 · n)
  r = compGroupHom (scale m) times45
  h = compGroupHom triple r

  abstract
    from-bottom : (x : fst C) → isInIm from-four (fst (scale m) (fst from-five x))
    from-bottom x = T.map (λ { (v , t) → v , cong (fst from-five) t ∙ homPresℤ· from-five x (pos m) }) (down x)

    small : ImageBound 2 (fst (compGroupHom from-five r))
    small = image-via (fst (compGroupHom from-five r)) (fst (compGroupHom from-four times45))
      (λ x → T.map (λ { (v , t) → v , cong (fst times45) t }) (from-bottom x)) Binary.bound

    eight : ImageBound 8 (fst h)
    eight = Along.Via.bound h r (λ _ → refl) 2 (reduce r 2 small)

    two : (x : fst C) → pos 2 ℤ[ Stable ]· fst r (fst from-five x) ≡ A.1g
    two x = T.rec (A.is-set _ _) (λ { (v , t) →
      cong (pos 2 ℤ[ Stable ]·_) (cong (fst times45) (sym t)) ∙ Sum.rec
        (λ q → cong (pos 2 ℤ[ Stable ]·_) q ∙ rUnitℤ· Stable (pos 2))
        (λ q → cong (pos 2 ℤ[ Stable ]·_) q ∙ sym (homPresℤ· times45 νd (pos 2))
          ∙ cong (fst times45) twice ∙ pres1 (snd times45)) (Binary.cases v) }) (from-bottom x)

    four : (x : fst Stable) → pos 4 ℤ[ Stable ]· fst h x ≡ A.1g
    four x = T.rec (A.is-set _ _) (λ { (v , t) →
      multiply Stable (fst h x) 2 2 ∙ cong (pos 2 ℤ[ Stable ]·_)
        (sym (homPresℤ· r (fst triple x) (pos 2)) ∙ cong (fst r)
          (sym (multiply Stable x 2 3) ∙ sym t)) ∙ two v }) (six-from-five x)

  private
    detect : Primary.Detects h
    detect = Primary.compose triple r (Primary.odd 1)
      (Primary.compose (scale m) times45 (Primary.odd n) (Primary.odd 22))
    module By = Primary.Via h detect four using (bound; fourth)
  abstract
    exponent : (x : fst Stable) → Primary.Binary x → pos 4 ℤ[ Stable ]· x ≡ A.1g
    exponent = By.fourth

    upper : Bound 8 Part
    upper = By.bound eight
