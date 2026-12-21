{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CrossBound where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open IsGroupHom
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StemSeven.FourthStem using (q)
open import UnstableClient using (quaternionic)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CrossAttachment using (W; Top; V; H; a; attach; double)
import LoopJoinFactor
import LoopSuspensionTest
import LoopComparison
import TwelfthFourthTest

-- The two axes and the cross term are all 2-primary.
-- Use a delooping of the three-sphere only to test suspended classes.
A = π'Gr 15 (S₊∙ 4)

module With {ℓ : Level} {B : Pointed ℓ} (e : S₊ 3 ≃ typ (Ω B))
    (two : (z : fst H) → pos 2 ℤ[ H ]· z ≡ 1π' 16) where
  private
    module U = LoopSuspensionTest.At {B = B} 2 e
    module D = U.Test 14
    module X = GroupStr (snd A)
    L = π'Gr 15 B
    post = π'∘∙Hom 15 q
    chart = quaternionic 14
    g = GroupEquiv→GroupHom chart

    -- The quaternionic splitting puts every double in the image
    -- of suspension. The adjoint u is injective on that image.
    abstract
      kernel : (x : fst A) → isInKer D.post x → pos 2 ℤ[ A ]· x ≡ 1π' 16
      kernel x t =
        let (b , c) = invEq (fst chart) x
            z = pos 2 ℤ[ π'Gr 14 (S₊∙ 3) ]· c
            p : pos 2 ℤ[ A ]· x ≡ fst D.E z
            p = cong (pos 2 ℤ[ A ]·_) (sym (secEq (fst chart) x))
              ∙ sym (homPresℤ· g (b , c) (pos 2))
              ∙ cong (X._· fst D.E z) (cong (fst post) (two b) ∙ pres1 (snd post))
              ∙ X.·IdL _
            r : isInKer D.post (fst D.E z)
            r = cong (fst D.post) (sym p) ∙ homPresℤ· D.post x (pos 2)
              ∙ cong (pos 2 ℤ[ L ]·_) t ∙ rUnitℤ· L (pos 2)
        in p ∙ cong (fst D.E) (D.detects z r) ∙ pres1 (snd D.E)

    module Test = LoopJoinFactor.Transfer 15 2 {U = S₊∙ 7}
      (isConnectedSubtr 2 6 (sphereConnected 7)) two
    module At (m : W →∙ S₊∙ 4) where
      module Pairs = LoopJoinFactor.Factor {B = B} e (S₊∙ 6) (S₊∙ 9) (U.u ∘∙ m)
      sphere = IsoSphereJoin 3 3
      f = π'∘∙Hom 15 m

      -- Testing the Whitehead term with u factors it through S³ ∗ S³.
      abstract
        mixed : (x : π' 16 Top) → pos 2 ℤ[ L ]· fst D.post (fst f (fst a x)) ≡ 1π' 16
        mixed = S.elim (λ _ → S.isSetPathImplicit) λ v →
          Test.through (U.u ∘∙ (m ∘∙ (attach ∘∙ v)))
            (Iso.fun sphere ∘ Pairs.toJoin ∘ fst v)
            (Pairs.fromJoin ∘ Iso.inv sphere)
            (funExt λ y → Pairs.factors (fst v y)
              ∙ cong Pairs.fromJoin (sym (Iso.ret sphere (Pairs.toJoin (fst v y)))))

        four : (x : π' 16 Top) → pos 4 ℤ[ A ]· fst f (fst a x) ≡ 1π' 16
        four x = multiply A _ 2 2 ∙ kernel _ (homPresℤ· D.post _ (pos 2) ∙ mixed x)

  -- The product projections, the join term and the kernel of u
  -- each cost one doubling.
  abstract
    eight : (m : W →∙ S₊∙ 4) (x : fst V) → pos 8 ℤ[ A ]· fst (π'∘∙Hom 15 m) x ≡ 1π' 16
    eight m x = T.rec (X.is-set _ _) (λ { (v , t) → multiply A _ 4 2
      ∙ cong (pos 4 ℤ[ A ]·_) (sym (homPresℤ· (π'∘∙Hom 15 m) x (pos 2))
        ∙ cong (fst (π'∘∙Hom 15 m)) (sym t)) ∙ At.four m v }) (double two x)

abstract
  eight : (m : W →∙ S₊∙ 4) (x : fst V) → pos 8 ℤ[ A ]· fst (π'∘∙Hom 15 m) x ≡ 1π' 16
  eight = With.eight {B = LoopComparison.D.BS3∙}
    (fst LoopComparison.D.sphere-to-loops) TwelfthFourthTest.Values.binary
