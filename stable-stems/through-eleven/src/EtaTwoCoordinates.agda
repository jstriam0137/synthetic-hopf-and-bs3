{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaTwoCoordinates where

-- The marked coordinates on S⁷ give the two-power part of the
-- incoming James boundary on S⁵. The μ coordinate has a chosen
-- preimage on S³, a useful stronger fact than its order alone.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm)
open import ThreeByThree using (Period; send)
open import SuspensionComposition using (iterate)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven; onto-seven)
open import JamesOddLower using (triple-kernel)
open import MuClassification using (Candidate)
open import SeventhDetection using (module On; lifted)
open import ThreeImage using (bottom)
open import CyclicBoundary using (Spans; module Along)
import TenthCharts
import OctonionicSquare as O
import NineGeometricKernel as N
import SeventhDetection as D

u = fst bottom N.b
v = pos 3 ℤ[ A 7 ]· O.Tenth.X.bottom
rise = iterate 12 2 2

module With (c : Candidate) where
  y = fst bottom (On.m c)
  x = fst rise y

  private
    e = fst (TenthCharts.With.seven c)
    abstract
      coordinates : Spans (A 7) v (fst to-seven x)
      coordinates z = let (i , j , b) = invEq e z
        in fst i , fst j , fst b , snd b , secEq e z

    module Boundary = Along (π'-comm 13 {A = S₊∙ 5}) (π'-comm 15 {A = S₊∙ 7})
      to-seven onto-seven triple-kernel x v coordinates

  abstract
    exclude : {K : Group₀} (ck : Comm K) (d : GroupHom (A 5) K) (zero : isInKer d x)
      → (l r : fst K) → Period 2 K l → Period 2 K r →
      ¬ (l ≡ GroupStr.1g (snd K)) → ¬ (r ≡ GroupStr.1g (snd K)) →
      ¬ (l ≡ r) → isInIm d l → isInIm d r → ⊥
    exclude ck d zero = Boundary.Detect.exclude ck d zero
