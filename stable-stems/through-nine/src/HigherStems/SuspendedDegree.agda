{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.SuspendedDegree where

-- The ordinary suspension of a pinch degree map still acts by that
-- integer. This uses the suspension group homomorphism, and therefore
-- does not assume that arbitrary unstable precomposition is additive.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; suspFunIdFun)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
import StemSeven.EtaPre as Pre

private
  abstract
    suspension-id : (n : ℕ) →
      suspMap n (idfun∙ (S₊∙ (suc n))) ≡ idfun∙ (S₊∙ (suc (suc n)))
    suspension-id n = sym (Pre.With.to-normal (idfun∙ _))
      ∙ ΣPathP (suspFunIdFun , refl)

abstract
  -- The normalized Cubical suspension and the next pinch degree map
  -- represent the same class. No choice of a nullhomotopy is involved.
  suspended-degree-class : (n k : ℕ) →
    ST.∣ suspMap n (degree n k) ∣₂ ≡ ST.∣ degree (suc n) k ∣₂
  suspended-degree-class n k =
    cong (fst H) (sym (pinchMultiple-class n k (idfun∙ _)))
    ∙ homPresℤ· H ST.∣ idfun∙ _ ∣₂ (pos k)
    ∙ cong (pos k ℤ[ π'Gr (suc n) (S₊∙ (suc (suc n))) ]·_)
      (cong ST.∣_∣₂ (suspension-id n))
    ∙ pinchMultiple-class (suc n) k (idfun∙ _)
    where
    H : GroupHom (π'Gr n (S₊∙ (suc n)))
      (π'Gr (suc n) (S₊∙ (suc (suc n))))
    H = suspMapπ'Hom {A = S₊∙ (suc n)} n

  -- The raw suspension is the functorial suspension used in the Toda
  -- shuffle: north and south remain north and south.
  ordinary-degree-class : (n k : ℕ) →
    ST.∣ suspFun∙ (fst (degree n k)) ∣₂ ≡ ST.∣ degree (suc n) k ∣₂
  ordinary-degree-class n k = cong ST.∣_∣₂ (Pre.With.to-normal (degree n k))
    ∙ suspended-degree-class n k

  suspended-source-degree : {X : Pointed₀} (n k : ℕ)
    (t : S₊∙ (suc (suc n)) →∙ X) →
    ST.∣ t ∘∙ suspMap n (degree n k) ∣₂ ≡
      pos k ℤ[ π'Gr (suc n) X ]· ST.∣ t ∣₂
  suspended-source-degree n k t =
    cong (fst (π'∘∙Hom (suc n) t)) (suspended-degree-class n k)
    ∙ source-degree (suc n) k t

  ordinary-source-degree : {X : Pointed₀} (n k : ℕ)
    (t : S₊∙ (suc (suc n)) →∙ X) →
    ST.∣ t ∘∙ suspFun∙ (fst (degree n k)) ∣₂ ≡
      pos k ℤ[ π'Gr (suc n) X ]· ST.∣ t ∣₂
  ordinary-source-degree n k t =
    cong (fst (π'∘∙Hom (suc n) t)) (ordinary-degree-class n k)
    ∙ source-degree (suc n) k t

  -- A scalar annihilation bound on f supplies the adjacent composite
  -- null after suspension, needed to define the companion Toda bracket.
  suspended-source-zero : {X : Pointed₀} (n k : ℕ)
    (f : S₊∙ (suc n) →∙ X) →
    pos k ℤ[ π'Gr n X ]· ST.∣ f ∣₂ ≡ GroupStr.1g (snd (π'Gr n X)) →
    ST.∣ suspMap n f ∘∙ degree (suc n) k ∣₂ ≡
      ST.∣ const∙ (S₊∙ (suc (suc n))) (Susp∙ (typ X)) ∣₂
  suspended-source-zero {X} n k f zero =
    source-degree (suc n) k (suspMap n f)
    ∙ sym (homPresℤ· (suspMapπ'Hom n) ST.∣ f ∣₂ (pos k))
    ∙ cong (fst (suspMapπ'Hom n)) zero
    ∙ IsGroupHom.pres1 (snd (suspMapπ'Hom n))
