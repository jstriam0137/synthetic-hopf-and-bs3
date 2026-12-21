{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangDetection where

-- When the bottom sphere contributes nothing, the two upper-cell
-- projections jointly detect a class in the three-cell complex.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import SuspendedClasses using (pointed)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
open import MooreEta using (M; module C)
open import MooreEtaCell using (Y; i; inc)
import MooreMiddleCell as U
open import ChangPair using (module At; module Upper; module Lower)
open IsGroupHom

private
  agrees : (x : typ M) → fst C.collapse x ≡ fst Lower.project x
  agrees (P.inl tt) = refl
  agrees (P.inr x) = refl
  agrees (P.push x t) = refl

module Detect (n : ℕ) (u : suc (suc (suc n)) ≤ 25) (l : suc (suc (suc n)) ≤ 24)
  (zero : isContr (π' (suc (suc n)) (S₊∙ 12))) where
  open At n
  private
    module X = GroupStr (snd A)
    module V = GroupStr (snd B)
    module W = GroupStr (snd C)
    L = π'Gr (suc n) M
    f = π'∘∙Hom (suc n) inc
    b = π'∘∙Hom (suc n) i
    p = π'∘∙Hom (suc n) Lower.project

    abstract
      extends : (x : fst L) → fst mid (fst f x) ≡ fst p x
      extends = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        pointed (isConnectedSubtr 3 11 (sphereConnected 13))
          (U.collapse ∘∙ (inc ∘∙ g)) (Lower.project ∘∙ g) (funExt λ x → agrees (fst g x))

      base : (x : fst L) → isInKer p x → x ≡ 1π' (suc (suc n))
      base x t = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
        ∙ cong (fst b) (isContr→isProp zero v (1π' (suc (suc n)))) ∙ pres1 (snd b) })
        (Lower.At.exact (suc n) l x t)

  abstract
    kernel : (z : fst A) → isInKer mid z → isInKer top z → z ≡ X.1g
    kernel z h k = T.rec (X.is-set _ _) (λ { (x , q) → sym q ∙ cong (fst f)
      (base x (sym (extends x) ∙ cong (fst mid) q ∙ h)) ∙ pres1 (snd f) })
      (Upper.At.exact (suc n) u z k)

    joint : (z w : fst A) → fst mid z ≡ fst mid w → fst top z ≡ fst top w → z ≡ w
    joint z w h k = GroupTheory.·CancelR A (X.inv w)
      (kernel (z X.· X.inv w)
        (pres· (snd mid) z (X.inv w) ∙ cong₂ V._·_ h (presinv (snd mid) w) ∙ V.·InvR _)
        (pres· (snd top) z (X.inv w) ∙ cong₂ W._·_ k (presinv (snd top) w) ∙ W.·InvR _)
       ∙ sym (X.·InvR w))

module Four = Detect 14 (8 , refl) (7 , refl) (fourth-stem 6)
module Five = Detect 15 (7 , refl) (6 , refl) (fifth-stem 5)
