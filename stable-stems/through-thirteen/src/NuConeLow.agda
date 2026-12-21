{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeLow where

-- The two groups controlling the possible choices of a Moore lift.
-- Projection is injective in degree twenty, and in degree twenty-one
-- the two binary ends of the cofiber sequence imply exponent four.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isMono; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StableSecond using (second-stem)
open import MarkedSixth using (sixth-stem)
open import StableStems.Vanishing using (fifth-stem)
open import ThreeByThree using (send; Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SuspendedClasses using (pointed)
open import LowProducts using (ν)
import ThirteenCells as Cells
import FibreConeExcision as Ex
open IsGroupHom

module At (f : S₊∙ 18 →∙ S₊∙ 15) where
  open Cells.At f using (Cν; inc; q)
  private
    c : isConnectedFun 15 (fst inc)
    c = inrConnected 15 (λ _ → tt) (fst f)
      (isConnected→isConnectedFun 15 (isConnectedSubtr 15 4 (sphereConnected 18)))

    module Degree (n b : ℕ) (p : 15 + b ≡ suc n + 1) (r : isConnectedFun (suc b) (fst inc)) where
      module F = Ex.Attachment n 15 b p (sphereConnected 15) inc r
      k : S₊∙ 19 →∙ F.Y
      fst k north = P.inr (P.inl tt)
      fst k south = P.inl tt
      fst k (merid a i) = (cong (fst F.j) (P.push a) ∙ sym (P.push (fst f a))) i
      snd k = snd F.j

      move : (x : typ Cν) → fst F.j x ≡ fst k (fst q x)
      move (P.inl _) = refl
      move (P.inr x) = sym (P.push x)
      move (P.push a i) j = compPath-filler (cong (fst F.j) (P.push a)) (sym (P.push (fst f a))) j i

      opaque
        compare : (x : fst (π'Gr n Cν)) → fst (π'∘∙Hom n F.j) x ≡
          fst (π'∘∙Hom n k) (fst (π'∘∙Hom n q) x)
        compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u → pointed
          (isConnectedSubtr 3 13 (isConnectedCofib 14 {f = fst inc} c))
          _ _ (funExt (move ∘ fst u))

        exact : (x : fst (π'Gr n Cν)) → isInKer (π'∘∙Hom n q) x → isInIm (π'∘∙Hom n inc) x
        exact x t = F.kernel x (compare x ∙ cong (fst (π'∘∙Hom n k)) t ∙ pres1 (snd (π'∘∙Hom n k)))

    module One = Degree 19 6 refl (isConnectedFunSubtr 7 8 _ c)
    module Two = Degree 20 7 refl (isConnectedFunSubtr 8 7 _ c)
    U = π'Gr 20 Cν
    module A = Chart 1 (π'Gr 20 (S₊∙ 19)) (second-stem 15)
    module B = Chart 1 (π'Gr 20 (S₊∙ 15)) (sixth-stem 7)

    opaque
      inject : isInjective (π'∘∙Hom 19 q)
      inject x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (fst (π'∘∙Hom 19 inc)) (isContr→isProp (fifth-stem 8) v (1π' 20))
        ∙ pres1 (snd (π'∘∙Hom 19 inc)) }) (One.exact x p)

  opaque
    mono : isMono (π'∘∙Hom 19 q)
    mono = isInjective→isMono (π'∘∙Hom 19 q) inject

    four : (x : fst U) → Period 4 U x
    four x = multiply U x 2 2 ∙ T.rec (ST.squash₂ _ _)
      (λ { (v , t) → cong (pos 2 ℤ[ U ]·_) (sym t)
        ∙ send {n = 2} (π'∘∙Hom 20 inc) v (B.period v) })
      (Two.exact (pos 2 ℤ[ U ]· x) (homPresℤ· (π'∘∙Hom 20 q) x (pos 2)
        ∙ A.period (fst (π'∘∙Hom 20 q) x)))

open At (ν 10) public
