{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesGap where

-- Consequences of two consecutive vanishing groups in the James
-- sequence. The two sides can also be used independently.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms
import JamesSuspension

module At (r n : ℕ) where
  open JamesSuspension.Next r n public using (E; module Current; module InRange; module M; m)
  private
    D = S₊∙ M.s
    a = Current.attaching

  abstract
    onto : m + 2 ≤ 3 · M.d → m + 1 ≤ M.t → isContr (π' m D) → isSurjective E
    onto u v p = InRange.onto u v (λ x _ → isContr→isProp p x _)

    mono : suc m + 2 ≤ 3 · M.d → suc m + 1 ≤ M.t →
      ((x : π' (suc m) D) → isInKer a x) → isInjective E
    mono u v p x t = T.rec (ST.squash₂ _ _) (λ { (w , q) → sym q ∙ p w })
      (Current.preimage u v x t)

    injective : suc m + 2 ≤ 3 · M.d → suc m + 1 ≤ M.t →
      isContr (π' (suc m) D) → isInjective E
    injective u v c = mono u v (λ x →
      cong (fst a) (isContr→isProp c x _) ∙ IsGroupHom.pres1 (snd a))
