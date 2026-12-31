{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdSeventeenProduct where

-- The stable ν-action on π₂₀(S³) can be tested at S²². The
-- suspension through S⁹ ensures that no odd torsion remains.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import LowProducts using (ν; η)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; idGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import StableStems.Vanishing using (fourth-stem)
open import BinaryFlagChart using (Bit; Four)
open import ThreeByThree using (send; Period)
open import StemSeven.Cyclic120 using (module Chart)
open import SeventeenNine using (twenty-six-nine)
import SeventeenJamesKernel as J
open ST using (∣_∣₂)
open IsGroupHom

import ThirdSeventeenAction as Base
open Base public using (X; G; up; Y)
module At = Base.At (ν 17)
open At public using (product; post)
private
  e = twenty-six-nine
  abstract
    two : (x : fst Y) → Period 2 Y x
    two x = let i = invEq (fst e) x in cong (pos 2 ℤ[ Y ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) i (even i)
      where
      b : (j : fst Bit) → Period 2 Bit j
      b = Chart.period 1 _ idGroupEquiv
      even : (v : fst Four) → Period 2 Four v
      even (w , x , y , z) = ≡-× (b w) (≡-× (b x) (≡-× (b y) (b z)))

twice : (x : fst Y) → Period 2 Y x
twice = two
open At.With two public using (odd; detects)

abstract
  eta : (v : π' 19 (S₊∙ 3)) → isInKer product (fst J.post v)
  eta = At.eta (fourth-stem 16)
