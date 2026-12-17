{-# OPTIONS --safe --cubical --guardedness #-}
module PostDouble where

-- In the stable range every class desuspends. Precomposition is
-- therefore additive and the fold of two identities acts by doubling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; idfun∙)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; ∙Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import LowProducts using (module StableRight; unit-left)

module Range (s k : ℕ) where
  private
    module R = Stem s
    X = S₊∙ (R.dimension k)
    id = idfun∙ X
    B = π'Gr (1 + (k + s)) X

  fold : X →∙ X
  fold = ∙Π id id

  abstract
    degree : ∣ fold ∣₂ ≡ pos 2 ℤ[ B ]· ∣ id ∣₂
    degree = sym (cong (GroupStr._·_ (snd B) ∣ id ∣₂) (GroupStr.·IdR (snd B) ∣ id ∣₂))

    action : (x : fst (R.G k)) → fst (π'∘∙Hom (R.index k) fold) x ≡ pos 2 ℤ[ R.G k ]· x
    action = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (fst (StableRight.precompose s k u X)) degree
      ∙ homPresℤ· (StableRight.precompose s k u X) ∣ id ∣₂ (pos 2)
      ∙ cong (pos 2 ℤ[ R.G k ]·_) (unit-left u)

double : S₊∙ 12 →∙ S₊∙ 12
double = Range.fold 10 0

on₁₃ : (x : π' 13 (S₊∙ 12)) → fst (π'∘∙Hom 12 double) x ≡ pos 2 ℤ[ π'Gr 12 (S₊∙ 12) ]· x
on₁₃ = Range.action 1 9

on₁₄ : (x : π' 14 (S₊∙ 12)) → fst (π'∘∙Hom 13 double) x ≡ pos 2 ℤ[ π'Gr 13 (S₊∙ 12) ]· x
on₁₄ = Range.action 2 8

on₂₂ : (x : π' 22 (S₊∙ 12)) → fst (π'∘∙Hom 21 double) x ≡ pos 2 ℤ[ π'Gr 21 (S₊∙ 12) ]· x
on₂₂ = Range.action 10 0
