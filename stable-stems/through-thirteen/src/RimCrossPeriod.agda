{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCrossPeriod where

-- The fibre action extends the mixed product after precomposition
-- on the second axis by degree 24, the exponent of π₁₀(S⁴).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.JamesReading using (module M)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (quaternionic; third-stem; nine-three)
open import RimDirection using (F; module Relative)
open Relative using (sphere; z)
import CrossAttachment as C
import FibreCrossExponent
open IsGroupHom

private
  G₄ = π'Gr 9 (S₊∙ 4)
  H = π'Gr 9 (S₊∙ 7)
  K = π'Gr 8 (S₊∙ 3)
  s = quaternionic 8
  g = GroupEquiv→GroupHom s

  abstract
    twenty-four : (x : fst G₄) → pos 24 ℤ[ G₄ ]· x ≡ 1π' 10
    twenty-four x = let t = invEq (fst s) x in
      cong (pos 24 ℤ[ G₄ ]·_) (sym (secEq (fst s) x))
      ∙ sym (homPresℤ· g t (pos 24))
      ∙ cong (fst g) (≡-× (Chart.period 23 H (third-stem 2) (fst t))
          (multiply K (snd t) 8 3 ∙ cong (pos 8 ℤ[ K ]·_) (Chart.period 2 K nine-three (snd t))
            ∙ rUnitℤ· K (pos 8))) ∙ pres1 (snd g)

    conn : isConnected 3 (typ M.Q.fib)
    conn = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst M.rim) (λ _ → tt) 2
      (isConnectedFunSubtr 2 8 _ M.rim-connected) (isConnected→isConnectedFun 3 (isConnectedSubtr 3 5 (sphereConnected 7))))

  module Period = FibreCrossExponent.At M.bottom conn 24 twenty-four

abstract
  killed : (h : C.W →∙ M.Q.fib) → pos 24 ℤ[ F ]· fst (π'∘∙Hom 15 h) z ≡ 1π' 16
  killed h = Period.Map.kills h
    (h ∘∙ (C.attach ∘∙ Iso.fun (pre∘∙equiv sphere) (idfun∙ (S₊∙ 16)))) refl

  kernel : (h : C.W →∙ M.Q.fib) → isInKer (π'∘∙Hom 15 h) (pos 24 ℤ[ C.V ]· z)
  kernel h = homPresℤ· (π'∘∙Hom 15 h) z (pos 24) ∙ killed h
