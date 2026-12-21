{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthIntegralLift where

-- The two successive obstructions to desuspension in π₁₇(S⁵)
-- are killed by 2 and 8. This statement is integral.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.CircleExponents using (Exponent)
open import RimSphere using (module M)
open import SevenFibreHopf using (module Adj)
import StemSeven.JamesReading as J
import FibreConeExcision as Excision
import RimAxisNext
import SevenAlgebra
import TwelfthFiniteJames as Finite

A = π'Gr 16 (S₊∙ 5)
E = suspMapπ'Hom {A = S₊∙ 4} 15

private
  open IsGroupHom
  module U = Adj (S₊∙ 4) 15
  module Ex = Excision.Attachment 14 7 9 refl (sphereConnected 7) M.rim M.rim-connected
  F = π'Gr 14 M.Q.fib
  B = π'Gr 15 M.stage
  δ = M.Q.B→fib 14
  bottom = M.Q.A→B 15
  change = π'∘∙Hom 15 J.identity
  evaluate = M.InDegree.realize 15

  abstract
    fibre : Exponent 8 F
    fibre x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      multiply F x 2 4 ∙ cong (pos 2 ℤ[ F ]·_) (sym t)
      ∙ sym (homPresℤ· r v (pos 2)) ∙ cong (fst r) (SevenAlgebra.source v) ∙ pres1 (snd r) })
      (Ex.kernel _ (homPresℤ· (π'∘∙Hom 14 Ex.j) x (pos 4) ∙ RimAxisNext.exponent _))
      where
      r : GroupHom (π'Gr 14 (S₊∙ 7)) F
      r = π'∘∙Hom 14 M.rim

    bottom-lift : (x : fst B) → isInIm bottom (pos 8 ℤ[ B ]· x)
    bottom-lift x = M.Q.Ker-B→fib⊂Im-A→B 14 _ (homPresℤ· δ x (pos 8) ∙ fibre _)

    agrees : (x : π' 16 J.stage) → fst evaluate (fst change x) ≡ fst U.up (fst Finite.read x)
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (fst U.up) (cong ST.∣_∣₂ (sym (∘∙-assoc M.read J.identity u)))

    twice : (x : fst A) → isInIm evaluate (pos 2 ℤ[ A ]· x)
    twice x = T.map (λ { (y , p) → fst change y , agrees y ∙ cong (fst U.up) p
      ∙ homPresℤ· U.up (fst U.down x) (pos 2)
      ∙ cong (pos 2 ℤ[ A ]·_) (Iso.sec (fst U.adj) x) })
      (Finite.doubled (fst U.down x))

abstract
  desuspend : (x : fst A) → isInIm E (pos 16 ℤ[ A ]· x)
  desuspend x = T.rec T.squash₁ (λ { (y , p) → T.map
    (λ { (v , t) → v , sym (M.InDegree.realize-bottom 15 v)
      ∙ cong (fst evaluate) t ∙ homPresℤ· evaluate y (pos 8)
      ∙ cong (pos 8 ℤ[ A ]·_) p ∙ sym (multiply A x 8 2) }) (bottom-lift y) }) (twice x)
