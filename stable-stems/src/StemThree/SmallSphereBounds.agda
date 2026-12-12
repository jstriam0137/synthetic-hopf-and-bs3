{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.SmallSphereBounds where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Data.Nat using (zero; suc)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import StemThree.FiniteFamilyBound
import SuspendedEtaChain as Eta
import MetastableEtaClassification as Meta
open import HopfLiftDesuspension using (lift-through-Hopf)

private
  pair-map : {X : Type₀} → X → X → Fin 2 → X
  pair-map a b (zero , p) = a
  pair-map a b (suc zero , p) = b
  pair-map a b (suc (suc k) , p) = Empty.rec p

  fin-bound : Bound 2 (Fin 2)
  fin-bound l f = PT.∣ f , (λ i j p → p) ∣₁

two-values : {X : Type₀} (a b : X) →
  ((x : X) → PT.∥ (x ≡ a) ⊎ (x ≡ b) ∥₁) → Bound 2 X
two-values a b classify = surjection-bound (pair-map a b)
  (λ x → PT.map (λ { (inl p) → fzero , sym p
                    ; (inr p) → fone , sym p }) (classify x)) fin-bound

five-three-choice : (x : π' 5 (S₊∙ 3)) →
  PT.∥ (x ≡ 1π' 5) ⊎ (x ≡ ST.∣ Meta.η₃η₄ ∣₂) ∥₁
five-three-choice = ST.elim (λ _ → isProp→isSet PT.squash₁)
  (λ f → PT.map (λ { (inl p) → inl (cong ST.∣_∣₂ p)
                    ; (inr p) → inr (cong ST.∣_∣₂ p) }) (Meta.five-three f))

five-three-bound : Bound 2 (π' 5 (S₊∙ 3))
five-three-bound = two-values _ _ five-three-choice

five-four-bound : Bound 2 (π' 5 (S₊∙ 4))
five-four-bound = two-values _ _ Eta.five-four-choice

private
  hopf-post = π'∘∙Hom 4 HopfMap
  hopf-onto : isSurjection (fst hopf-post)
  hopf-onto = ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
    PT.∣ ST.∣ fst (lift-through-Hopf f) ∣₂ ,
      cong ST.∣_∣₂ (snd (lift-through-Hopf f)) ∣₁

five-two-bound : Bound 2 (π' 5 (S₊∙ 2))
five-two-bound = surjection-bound (fst hopf-post) hopf-onto five-three-bound
