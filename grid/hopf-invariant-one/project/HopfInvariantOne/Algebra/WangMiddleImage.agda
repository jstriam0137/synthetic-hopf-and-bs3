{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMiddleImage where

-- The two explicitly computed incoming d₁ columns realize all four
-- Boolean pairs, giving all boundaries required by the kernel bound.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Bool.Base using (Bool; false; true; _⊕_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import Cubical.HITs.SetQuotients as SQ
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangFourCycles as Four
import HopfInvariantOne.Algebra.WangMiddleIncoming as Incoming
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.MayBigradedSecondPage as Page
import HopfInvariantOne.Comparison.Homology as H

module At (d r : ℕ) (degree : d ≡ Family.At.d (suc r)) where
  private
    p = 8 + (r + r)
    module B = Incoming.At d r degree
    module C = H.ShortComplex (Page.InDegree.complex d p 1)
    module Q = Page.InDegree.Page d p 1
    module S = AbGroupStr (C.Incoming .snd)
    module T = AbGroupStr (C.Middle .snd)
  source : Four.Pair → C.Incoming .fst
  source (false , false) = S.0g
  source (false , true) = B.source-right
  source (true , false) = B.source-left
  source (true , true) = B.source-left S.+ B.source-right

  boundary = λ (v : Four.Pair) → Q.boundaryHom .fst (source v)
  private
    read = λ (z : Q.Cycles .fst) → B.read-left .fst (z .fst) , B.read-right .fst (z .fst)
    values : (v : Four.Pair) → read (boundary v) ≡ v
    values (false , false) = cong read (IsGroupHom.pres1 (Q.boundaryHom .snd))
      ∙ cong₂ _,_ (IsGroupHom.pres1 (B.read-left .snd)) (IsGroupHom.pres1 (B.read-right .snd))
    values (false , true) = cong₂ _,_ B.left-right B.right-right
    values (true , false) = cong₂ _,_ B.left-left B.right-left
    values (true , true) = cong read (IsGroupHom.pres· (Q.boundaryHom .snd) B.source-left B.source-right)
      ∙ cong₂ _,_ (IsGroupHom.pres· (B.read-left .snd) (B.differential .fst B.source-left) (B.differential .fst B.source-right) ∙ cong₂ _⊕_ B.left-left B.left-right)
         (IsGroupHom.pres· (B.read-right .snd) (B.differential .fst B.source-left) (B.differential .fst B.source-right) ∙ cong₂ _⊕_ B.right-left B.right-right)
  separate : (v w : Four.Pair) → boundary v ≡ boundary w → v ≡ w
  separate v w e = sym (values v) ∙ cong read e ∙ values w
  module Detected (coords : Q.Cycles .fst → Four.Pair) (inj : (x y : Q.Cycles .fst) → coords x ≡ coords y → x ≡ y) where
    private module Cover = Four.At (Q.Cycles .fst) boundary separate coords inj
    preimage : (z : Q.Cycles .fst) → Σ[ x ∈ C.Incoming .fst ] Q.boundaryHom .fst x ≡ z
    preimage z = source (Cover.covers z .fst) , Cover.covers z .snd
    vanish : (z : Q.Homology .fst) → z ≡ Q.Hg.0g
    vanish = SQ.elimProp (λ z → Q.Hg.is-set z Q.Hg.0g) (λ x → Q.image→class-zero x PT.∣ preimage x ∣₁)
