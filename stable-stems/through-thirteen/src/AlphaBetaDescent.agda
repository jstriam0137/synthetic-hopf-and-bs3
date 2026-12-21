{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AlphaBetaDescent where

-- The quaternionic component of a class on S⁴ introduces no new
-- odd-primary image under suspension. Every eighth multiple in that
-- image actually comes by double suspension from S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TripledStem using (q; chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import AlphaBetaRise using (module Four; product; first)
open import AlphaBetaProjection using (hopf; on-hopf; post)
open import AlphaBetaFive using (second; on-first)
open import AlphaBetaPlane using (module Split)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (G; E₄; E₅)
open import TenthSplit using (Odd)
open import TenthOddCriterion using (period)
import TenthComplete as Ten
import BetaSeven as Seven
open IsGroupHom

double = compGroupHom Four.E E₄
triple = compGroupHom double E₅

private
  module A = GroupStr (snd Four.A)
  module D = GroupStr (snd Four.D₃)
  module Y = GroupStr (snd G)
  forward = compGroupHom post E₄
  forget : GroupHom Odd Split.B
  forget = fst , makeIsGroupHom (λ _ _ → refl)

  abstract
    multiple : (x : fst Split.B) → Σ[ k ∈ ℕ ]
      pos k ℤ[ Split.B ]· Seven.β₁ ≡ pos 8 ℤ[ Split.B ]· x
    multiple x = k , sym (homPresℤ· forget (Seven.β₁ , Seven.three) (pos k))
      ∙ cong fst (secEq (fst Ten.odd) m)
      where
      m : fst Odd
      m = pos 8 ℤ[ Split.B ]· x , sym (multiply Split.B x 3 8) ∙ period x
      k : ℕ
      k = fst (invEq (fst Ten.odd) m)

    from-hopf : (x : fst Split.B) → Σ[ y ∈ fst Four.D₃ ]
      fst double y ≡ pos 8 ℤ[ G ]· fst forward x
    from-hopf x = pos k ℤ[ Four.D₃ ]· product , homPresℤ· double product (pos k)
      ∙ cong (pos k ℤ[ G ]·_) (on-first ∙ sym on-hopf)
      ∙ sym (homPresℤ· forward Seven.β₁ (pos k))
      ∙ cong (fst forward) (snd (multiple x)) ∙ homPresℤ· forward x (pos 8)
      where
      k : ℕ
      k = fst (multiple x)

    combine : (x : fst Split.B) (d : fst Four.D₃) → Σ[ y ∈ fst Four.D₃ ]
      fst double y ≡ fst E₄ (fst Split.assemble (pos 8 ℤ[ Split.B ]· x , d))
    combine x d = fst (from-hopf x) D.· d , pres· (snd double) (fst (from-hopf x)) d
      ∙ cong (Y._· fst double d) (snd (from-hopf x) ∙ sym (homPresℤ· forward x (pos 8)))
      ∙ sym (pres· (snd E₄) (fst post (pos 8 ℤ[ Split.B ]· x)) (fst Four.E d))

abstract
  descends : (x : fst Four.A) → Σ[ y ∈ fst Four.D₃ ] fst double y ≡ pos 8 ℤ[ G ]· fst E₄ x
  descends x = let e = fst Split.splitting
                   z = invEq e x
                   a = combine (fst z) (pos 8 ℤ[ Four.D₃ ]· snd z)
               in fst a , snd a ∙ cong (fst E₄)
                  (homPresℤ· Split.assemble z (pos 8) ∙ cong (pos 8 ℤ[ Four.A ]·_) (secEq e x))
                  ∙ homPresℤ· E₄ x (pos 8)
