{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.ScalarComposition where

-- Degree maps on either side of a suspended spherical map.  The
-- suspension hypothesis is essential on the target-degree side.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import BoundaryLift public using (pinchMultiple; pinchMultiple-class)
import StemSeven.EtaPre as Pre

degree : (n k : ℕ) → S₊∙ (suc n) →∙ S₊∙ (suc n)
degree n k = pinchMultiple k (idfun∙ (S₊∙ (suc n)))

abstract
  source-degree : {X : Pointed₀} (n k : ℕ) (f : S₊∙ (suc n) →∙ X) →
    ST.∣ f ∘∙ degree n k ∣₂ ≡ pos k ℤ[ π'Gr n X ]· ST.∣ f ∣₂
  source-degree {X} n k f =
    cong (post .fst) (sym (pinchMultiple-class n k (idfun∙ _)))
    ∙ homPresℤ· post ST.∣ idfun∙ _ ∣₂ (pos k)
    ∙ cong (pos k ℤ[ π'Gr n X ]·_) (cong ST.∣_∣₂ (∘∙-idˡ f))
    where
    post : GroupHom (π'Gr n (S₊∙ (suc n))) (π'Gr n X)
    post = π'∘∙Hom n f

  target-degree : {m n : ℕ} (β : S₊∙ (suc m) →∙ S₊∙ (suc n)) (k : ℕ) →
    ST.∣ degree (suc n) k ∘∙ suspMap m β ∣₂ ≡
      pos k ℤ[ π'Gr (suc m) (S₊∙ (suc (suc n))) ]· ST.∣ suspMap m β ∣₂
  target-degree {m} {n} β k =
    cong (pre .fst) (sym (pinchMultiple-class (suc n) k (idfun∙ _)))
    ∙ homPresℤ· pre ST.∣ idfun∙ _ ∣₂ (pos k)
    ∙ cong (pos k ℤ[ π'Gr (suc m) (S₊∙ (suc (suc n))) ]·_)
      (cong ST.∣_∣₂ (∘∙-idʳ (suspMap m β)))
    where
    pre : GroupHom (π'Gr (suc n) (S₊∙ (suc (suc n))))
      (π'Gr (suc m) (S₊∙ (suc (suc n))))
    pre = Pre.With.At.by β (S₊∙ (suc (suc n)))
