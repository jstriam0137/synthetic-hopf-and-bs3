{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesSixteenDescent where

-- The comparison fibre need not vanish. Its image here admits
-- halves, while stabilization into Cν is killed by 128.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open IsGroupHom
open S using (∣_∣₂)

open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Loopspace using (Ω)
open import SuspensionComposition using (iterate; raise; module Post)
open import HopfLiftDesuspension using (lift-over-sphere)
open import FibreCohomology using (down)
open import ThreeByThree using (Period)
open import ThirdJamesMark using (module L)
open import CircleStableImage using (G)
open import CircleFourth using (low)
open import NuConeExact using (bottom; Cone)
import NineJamesDetection as Detection
import JamesTest
import JamesConnectivity
import ThirteenJamesKernel
import TwelfthIntegral
import HalvingBoundary
import CircleJointPeriod

E = suspMapπ'Hom {A = S₊∙ 2} 14

abstract
  suspended : (x : π' 15 (S₊∙ 2)) → isInKer low (fst E x)
  suspended = S.elim (λ _ → S.isSetPathImplicit) λ u →
    let (a , t) = lift-over-sphere 12 u
        i = iterate 18 6 9
        r = π'∘∙Hom 27 (raise 2 1 13 HopfMap) in
    cong (fst bottom) (cong (fst (iterate 14 1 13)) (sym (cong ∣_∣₂ t))
      ∙ Post.natural 14 2 1 HopfMap 13 ∣ a ∣₂
      ∙ cong (fst r) (cong (fst i) (isContr→isProp TwelfthIntegral.seven (fst (iterate 14 2 4) ∣ a ∣₂) (1π' 19))
        ∙ pres1 (snd i)) ∙ pres1 (snd r)) ∙ pres1 (snd bottom)

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module K = ThirteenJamesKernel.At h p
  module F = K.F
  module D = K.D
  private
    module A = L.Source 14
    module B = L.Target 14
    module V = Detection.For D.fib (JamesConnectivity.On.connected-four h p)
    R = π'Gr 13 D.fib
    W = π'Gr 14 F.fib
    d = D.B→fib 13
    r = D.fib→A 13
    f = compGroupHom (F.fib→A 14) A.up
    g = compGroupHom f low

    abstract
      closed : (w : fst R) → Period 2 (π'Gr 13 (S₊∙ 2)) (fst r w) → isInKer r w
      closed w t = K.reflect-two _ t (D.Im-fib→A⊂Ker-A→B 13 _ T.∣ w , refl ∣₁)

      triangle : (a : π' 15 (S₊∙ 2)) → fst E a ≡ fst f (fst (D.A→B 14) a)
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong ∣_∣₂ (bot□ {A = S₊∙ 2} 14 u)
          ∙ cong (fst A.up) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      kills : (v : fst W) → isInKer d v → isInKer g v
      kills v t = T.rec (S.squash₂ _ _) (λ { (a , e) →
        cong (fst low) (cong (fst f) (sym e) ∙ sym (triangle a)) ∙ suspended a })
        (D.Ker-B→fib⊂Im-A→B 13 v t)

    module Halves = HalvingBoundary.Along d r (D.Ker-fib→A⊂Im-B→fib 13)
      (D.Im-B→fib⊂Ker-fib→A 13) closed
      (V.halves 11 (λ Z two → down Z 14 (K.J.acyclic Z two))) g kills

  abstract
    vanishes : (x : fst G) → isInKer K.H x → isInKer low x
    vanishes x t = T.rec (S.squash₂ _ _) (λ { (v , e) →
      cong (fst low) (sym (cong (fst A.up) e ∙ Iso.sec (fst A.adj) x))
      ∙ Halves.vanish 7 (λ z → CircleJointPeriod.low (fst f z)) v })
      (F.Ker-A→B⊂Im-fib→A 14 (fst A.down x)
        (isoFunInjective (fst B.adj) _ _ (t ∙ sym (pres1 (snd B.up)))))
