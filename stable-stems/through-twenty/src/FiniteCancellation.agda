{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteCancellation where

-- A surjective scalar on a finitely generated abelian group
-- acts injectively as well.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import RelativeMultiple using (Divisible)
open import GeneratedFrames using (Generated)
open import PrimaryVanishing using (Free)
import FiniteDivision
open IsGroupHom

module At (V : AbGroup ℓ-zero) (m : ℕ) where
  private
    G = AbGroup→Group V
    module A = AbGroupStr (snd V)
    module F = FiniteDivision.For V (pos m)

  abstract
    cancel : Generated V → Divisible m G → Free m G
    cancel gen divide x t = T.rec (A.is-set _ _) (λ { (h , e) →
      sym (e x) ∙ sym (homPresℤ· h x (pos m)) ∙ cong (fst h) t ∙ pres1 (snd h) })
      (F.finite {W = V} idGroupHom gen divide)
