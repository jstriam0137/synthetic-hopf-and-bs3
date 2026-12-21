{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenOdd where

-- All odd-order torsion subgroups are controlled simultaneously.
-- The cyclic residual direction can enlarge either bound by three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import ThreeByThree using (send; Period)
open import NuConeExact using (Cν; Nine; Cone; top; bottom; kernel)
open import ThirteenJames using (Stable)
open import ThirteenFive using (stabilize; surjective)
open import AlphaBetaDescent using (double)
open import ThirteenJamesTorsion using (double-cyclic; double-bound)
open import AlphaBetaRise using (module Four)
import OddAnnihilator
import NineClassification as N
import OddBounds
import ConePeriod
import CircleOddImage

sc = π'-comm 26 {A = S₊∙ 15}
cc = π'-comm 26 {A = Cν}
module S (n : ℕ) = Torsion Stable sc (suc (2 · n))
module C (n : ℕ) = Torsion Cone cc (suc (2 · n))

private
  module V = GroupStr (snd Nine)

  F = ℤGroup/ 2
  bit : (x : fst F) → Period 2 F x
  bit = ℤ/2-elim {A = Period 2 F} refl refl

  abstract
    twice : (x : fst Nine) → Period 2 Nine x
    twice x = T.rec (V.is-set _ _) (λ e →
      let u = invEq (fst e) x in
      cong (pos 2 ℤ[ Nine ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) (N.classified 8)


  h = compGroupHom stabilize bottom
  abstract
    twice-lifts : (x : fst Cone) → isInIm h (pos 2 ℤ[ Cone ]· x)
    twice-lifts x = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (a , p) → a , cong (fst bottom) p ∙ t }) (surjective v) })
      (transport (kernel _) (homPresℤ· top x (pos 2) ∙ twice _))

  module A = OddBounds.At sc double stabilize (λ x → surjective (pos 2 ℤ[ Stable ]· x))
  module B = OddBounds.At cc double h twice-lifts
  module Upper = OddAnnihilator.At sc double stabilize (λ x → surjective (pos 2 ℤ[ Stable ]· x))
    double-bound 9 CircleOddImage.exponent
  module Lower = OddAnnihilator.At cc double h twice-lifts double-bound 3
    (λ x → ConePeriod.exponent (fst Four.E x))

abstract
  stable : (n : ℕ) → Bound 27 (fst (S.group n))
  stable = A.bound {l = 9} double-cyclic CircleOddImage.image

  cone : (n : ℕ) → Bound 9 (fst (C.group n))
  cone = B.bound {l = 3} double-cyclic ConePeriod.low

  stable-period : (n : ℕ) (x : fst Stable) → Period (suc (2 · n)) Stable x → Period 27 Stable x
  stable-period = Upper.result

  cone-period : (n : ℕ) (x : fst Cone) → Period (suc (2 · n)) Cone x → Period 9 Cone x
  cone-period = Lower.result
