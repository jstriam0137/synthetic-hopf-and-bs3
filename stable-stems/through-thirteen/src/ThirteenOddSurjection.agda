{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenOddSurjection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective; isMono; isSurjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (times; cancel; coprime)
open IsGroupHom

open import ThirteenJames using (Stable)
open import ThirteenImage using (ν-action; image)
open import NuConeExact using (bottom; Cone)
open import ThirteenCollapse using (module S)
open import ThirteenFive using (stabilize)
open import AlphaBetaSubgroup using (module StableAxis)
import CircleJointPeriod
import JamesBinaryDescent as D
import KappaImage
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StemSeven.JamesReading using (module M)

private
  module X = GroupStr (snd Stable)
  module Y = GroupStr (snd Cone)
  abstract
    at-four : (v : fst (π'Gr 16 (S₊∙ 4))) → Period 128 Cone (fst bottom (fst D.fourth v))
    at-four v = cong (pos 128 ℤ[ Cone ]·_) (cong (fst bottom)
      (cong (fst stabilize) (M.InDegree.realize-bottom 16 v))) ∙ CircleJointPeriod.fourth v

    join : (x : fst Stable) → Period 128 Cone (fst bottom (pos 256 ℤ[ Stable ]· x))
    join x = T.rec (Y.is-set _ _) (λ { (v , t) → cong (pos 128 ℤ[ Cone ]·_)
      (cong (fst bottom) (sym t)) ∙ at-four v }) (D.stable x)

-- The only possible cokernel of ν is 2-primary.
abstract
  bottom-period : (x : fst Stable) → Period (2 ^ 15) Cone (fst bottom x)
  bottom-period x = multiply Cone (fst bottom x) 128 256
    ∙ cong (pos 128 ℤ[ Cone ]·_) (sym (homPresℤ· bottom x (pos 256))) ∙ join x

  multiple : (x : fst Stable) → isInIm ν-action (pos (2 ^ 15) ℤ[ Stable ]· x)
  multiple x = transport (S.exact _) (homPresℤ· bottom x (pos (2 ^ 15)) ∙ bottom-period x)

  odd : (n : ℕ) (x : fst Stable) → Period (suc (2 · n)) Stable x → isInIm ν-action x
  odd n x p = transport (S.exact x)
    (coprime Cone n 15 (fst bottom x) (send {n = suc (2 · n)} bottom x p) (bottom-period x))

  coordinate : (x : fst Stable) → isInIm ν-action x → isInIm StableAxis.hom x
  coordinate x = T.rec T.squash₁ λ { (v , t) → subst (isInIm StableAxis.hom) t (image v) }

  period : (x : fst Stable) → isInIm ν-action x → Period 3 Stable x
  period x = T.rec (X.is-set _ _) λ { (v , t) → cong (pos 3 ℤ[ Stable ]·_) (sym t)
    ∙ KappaImage.exponent v }

  integral : (x : fst Stable) → Period (3 · (2 ^ 15)) Stable x
  integral x = multiply Stable x 3 (2 ^ 15) ∙ period _ (multiple x)

  binary : (n : ℕ) (x : fst Stable) → Period (2 ^ n) Stable x → Period (2 ^ 15) Stable x
  binary n x p = coprime Stable 1 n _ (period _ (multiple x))
    (times Stable (2 ^ 15) (2 ^ n) x p)
