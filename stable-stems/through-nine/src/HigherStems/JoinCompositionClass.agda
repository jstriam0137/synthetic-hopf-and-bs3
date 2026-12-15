{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.JoinCompositionClass where

-- The self-join class is self-inverse, so the orientation ambiguity
-- in the join/composition comparison disappears after set truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; -Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import JoinCompositionClass using (mark-path)
import HigherStems.JoinComposition as Compose

private
  reflects : (f : S₊∙ 33 →∙ S₊∙ 19) → fst (-Π f) ≡ fst f ∘ invSphere
  reflects f = funExt (λ { north → refl ; south → refl ; (merid a i) → refl })
    ∙ funExt (λ x → cong (fst f) (invSphere'≡ x))

module For (f : S₊ 16 → S₊ 9) where
  module C = Compose.For f
  module S = C.S
  private
    G = π'Gr 32 (S₊∙ 19)
    module G = GroupStr (snd G)
    y = ST.∣ S.pointed ∣₂
    v = ST.∣ C.composite ∣₂

    abstract
      invariant : G.inv y ≡ y
      invariant = GroupTheory.·CancelR G y (G.·InvL y ∙ sym
        (sym (cong (y G.·_) (G.·IdR y)) ∙ S.twice))

  abstract
    agrees : y ≡ v
    agrees = T.rec (G.is-set _ _) (λ
      { (false , p) → mark-path 31 16 S.pointed C.composite p
      ; (true , p) → sym invariant ∙ cong G.inv
          (mark-path 31 16 S.pointed (-Π C.composite)
            (p ∙ sym (reflects C.composite)))
          ∙ GroupTheory.invInv G v }) C.signed

    twice-composite : pos 2 ℤ[ G ]· v ≡ G.1g
    twice-composite = cong (pos 2 ℤ[ G ]·_) (sym agrees) ∙ S.twice
