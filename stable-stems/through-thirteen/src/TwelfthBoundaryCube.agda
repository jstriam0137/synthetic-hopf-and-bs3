{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthBoundaryCube where

-- The quaternionic axis of the ninth stem dies under the boundary.
-- Thus the boundary image has at most three binary coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.FourthStem using (q; chart)
open import StableStems.ClassicalLow using ()
open import StableStems.SeventhRange using (seventh-stem)
open import HopfLiftDesuspension using (suspend-composite-at)
open import UnstableClient using (quaternionic; fourteen-seven)
open import LowProducts using (η)
open import TwelfthFourthTest using (A; E; module W; η₁₄)
import StemSeven.EtaPre as P
import SevenAlgebra
import SevenLiftDeath as D
import EtaTop
import NineKernel
import HopfCoordinates as Charts
import MuClassification as M
import SixClassification as Six
import SevenFibre
open import Cubical.Data.Unit using (tt)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective; isMono→isInjective)
import NineWhitehead as N
import CriticalSuspension as Critical
import MarkedProducts
import FiveCoextensionSquare
import FiveJames
open IsGroupHom

open import Cubical.Data.Sigma using (≡-×)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import MarkedSixth using (sixth-stem)
open import UnstableClient using (module Q; thirteen-seven; nine-three)
open import CayleyDicksonPointedProjection using (projection-pointed)
open import SuspensionComposition using (iterate; raise; module Post)
open import ThreeByThree using (send; Period)
open TwelfthFourthTest.Values using (up; binary)
open import FiveFibre using (James; Agreement)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import TwelfthQuaternionicTest as R
import SplitKernel
open S using (∣_∣₂)

private
  module A = GroupStr (snd A)
  Z = π'Gr 14 (S₊∙ 3)
  module Z = GroupStr (snd Z)
  u = raise 6 3 2 projection-pointed
  module OnMap (a : S₊∙ 13 →∙ S₊∙ 7) where
    v = suspMap 12 a
    β = u ∘∙ suspMap 13 v
    b = P.With.At.by β (S₊∙ 4)

    abstract
      vanishes : (z : S₊∙ 6 →∙ S₊∙ 3) → ∣ z ∘∙ β ∣₂ ≡ 1π' 15
      vanishes z = sym (Z.·IdR x) ∙ cong (x Z.·_) (sym twice) ∙ thrice
        where
        x : fst Z
        x = ∣ z ∘∙ β ∣₂
        y : π' 9 (S₊∙ 3)
        y = ∣ z ∘∙ u ∣₂
        assoc : x ≡ ∣ (z ∘∙ u) ∘∙ suspMap 13 v ∣₂
        assoc = cong ∣_∣₂ (sym (∘∙-assoc z u (suspMap 13 v)))
        twice : Period 2 Z x
        twice = cong (pos 2 ℤ[ Z ]·_) assoc ∙ send {n = 2} (π'∘∙Hom 14 (z ∘∙ u))
          ∣ suspMap 13 v ∣₂ (Chart.period 1 _ (sixth-stem 1) _)
        thrice : Period 3 Z x
        thrice = cong (pos 3 ℤ[ Z ]·_) assoc ∙ send {n = 3} (P.With.At.by v (S₊∙ 3))
          y (Chart.period 2 _ nine-three y)

      on-susp : (x : π' 6 (S₊∙ 3)) → isInKer b (fst (suspMapπ'Hom 5) x)
      on-susp = S.elim (λ _ → S.isSetPathImplicit) λ z →
        cong ∣_∣₂ (sym (suspend-composite-at 5 14 z β))
          ∙ cong (fst R.E₃) (vanishes z) ∙ pres1 (snd R.E₃)

      square : isInKer b W.square
      square = FiveCoextensionSquare.Test.kills q chart A b on-susp
        (send {n = 2} R.post ∣ suspMap 14 β ∣₂ (binary _))

module At (h : James) (p : Agreement h) where
  module Test = R.Test.On h p
  d = Test.B.δ 15
  private
    module K = GroupStr (snd (π'Gr 15 Test.V.F.fib))
    e = fst thirteen-seven
    z = GroupStr.1g (snd M.K)
    s = iterate 12 3 2
    abstract
      post : (x : π' 13 (S₊∙ 7)) → isInKer d (fst up (fst s (fst (Q.post 11) x)))
      post = S.elim (λ _ → S.isSetPathImplicit) λ a →
        cong (λ y → fst d (fst up y)) (Post.natural 12 6 3 projection-pointed 2 ∣ a ∣₂)
          ∙ Test.null (OnMap.β a) (OnMap.square a)

      axis : (c : M.Candidate) (i : fst M.C₂) →
        isInKer d (fst (fst (Charts.at-nine c)) ((0 , tt) , i , z))
      axis c i = let t = fst (M.with-representative c)
                     g = M.Charts.twelve-three t
                     E₃ = suspMapπ'Hom {A = S₊∙ 3} 11
                     module U = GroupStr (snd (π'Gr 12 (S₊∙ 4)))
        in cong (fst d) (Charts.from-six c (i , z))
          ∙ cong (λ y → fst d (fst up (fst s y)))
            (M.Charts.quaternionic t i z ∙ Q.formula 11 (fst e i) (fst (fst g) z)
             ∙ cong (fst (Q.post 11) (fst e i) U.·_)
               (cong (fst E₃) (pres1 (snd g)) ∙ pres1 (snd E₃)) ∙ U.·IdR _)
          ∙ post (fst e i)

    module With (c : M.Candidate) where
      t = Charts.at-nine c
      f = compGroupHom (GroupEquiv→GroupHom t) d
      drop : fst Charts.V → fst Six.P
      drop (x , y , w) = x , w
      put : fst Six.P → fst Charts.V
      put (x , w) = x , (0 , tt) , w

      abstract
        factor : (b : fst Charts.V) → fst f b ≡ fst f (put (drop b))
        factor b@(x , y , w) =
          let a : fst Charts.V
              a = (0 , tt) , y , z
              l = put (drop b)
              module B = GroupStr (snd M.C₂)
              module C = GroupStr (snd M.K)
              path : GroupStr._·_ (snd Charts.V) a l ≡ b
              path = ≡-× (B.·IdL x) (≡-× (B.·IdR y) (C.·IdL w))
          in cong (fst f) (sym path) ∙ pres· (snd f) a l ∙ cong (K._· fst f l) (axis c y) ∙ K.·IdL _

        bound : ImageBound 8 (fst d)
        bound n g = T.∣ (λ i → Iso.fun SplitKernel.code (drop (invEq (fst t) (g i)))) ,
          (λ i j q → sym (rel (g i)) ∙ cong (λ y → fst f (put y))
            (isoFunInjective SplitKernel.code _ _ q) ∙ rel (g j)) ∣₁
          where
          rel : (x : fst Charts.A₉) → fst f (put (drop (invEq (fst t) x))) ≡ fst d x
          rel x = sym (factor (invEq (fst t) x)) ∙ cong (fst d) (secEq (fst t) x)

  abstract
    bound : ImageBound 8 (fst d)
    bound m f = T.rec T.squash₁ (λ c → With.bound c m f) M.exists
