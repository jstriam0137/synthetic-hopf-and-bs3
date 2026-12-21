{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreCoextension where

-- The coextension is defined using a nullhomotopy of 8ν₅.
-- Its suspension is canonical since the variation factors through
-- π₁₀(S⁶) = 0. No choice of a particular nullhomotopy is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.Pushout as P
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import UnstableClient using (fourth-stem)
open import LowMooreSource using (K; ν₅; top; Coextension; module Eight; eight)
open import LowMooreAdjoint using (S; s; up; down; natural; lower-null; composition; cancel)
import StemSeven.ThirdMap as Degree
import CoextensionHomotopy

module Compare = CoextensionHomotopy.Compare Eight.degree ν₅
module J = Compare.J
Null = J.Right

private
  identity = idfun∙ (S K)
  unit = down identity
  module Test = Compare.At unit

  agrees : top ≡ J.projection
  agrees = ΣPathP (funExt (λ { (P.inl tt) → refl ; (P.inr x) → refl ; (P.push y i) → refl }) , refl)

coextend : Null → Coextension
Coextension.v (coextend q) = J.coextension q
Coextension.lift-v (coextend q) = cong (_∘∙ J.coextension q) agrees ∙ J.lift q

private
  opaque
    forget : (v : S₊∙ 9 →∙ S₊∙ 5) → ∣ Test.bottom ∘∙ v ∣₂ ≡ ∣ const∙ _ _ ∣₂
    forget v = cong ∣_∣₂ (∘∙-assoc unit Eight.bottom v)
      ∙ lower-null identity (Eight.bottom ∘∙ v)
        (cong ∣_∣₂ (∘∙-idʳ _ ∙ composition Eight.bottom v)
          ∙ cong (fst (π'∘∙Hom 9 (s Eight.bottom))) (isContr→isProp (fourth-stem 0) ∣ s v ∣₂ (1π' 10))
          ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 9 (s Eight.bottom))))

    adjunct : (v : S₊∙ 9 →∙ K) → up (unit ∘∙ v) ≡ s v
    adjunct v = natural unit v ∙ cong (_∘∙ s v) (cancel identity) ∙ ∘∙-idʳ _

    independent : (p q : Null) → ∣ s (J.coextension p) ∣₂ ≡ ∣ s (J.coextension q) ∣₂
    independent p q = sym (cong ∣_∣₂ (adjunct (J.coextension p))) ∙
      cong (ST.map up) (Test.variation p q (forget (Compare.R.map (sym p ∙ q))))
      ∙ cong ∣_∣₂ (adjunct (J.coextension q))

  select : T.∥ Null ∥₁ → π' 10 (S K)
  select = T.rec→Set ST.squash₂ (λ q → ∣ s (J.coextension q) ∣₂) independent

  opaque
    exists : T.∥ Null ∥₁
    exists = Iso.fun ST.PathIdTrunc₀Iso (Degree.scale Eight.degree (pos 8) Eight.mark ∣ ν₅ ∣₂ ∙ eight)

suspended : π' 10 (S K)
suspended = select exists

computes : (q : Null) → suspended ≡ ∣ s (Coextension.v (coextend q)) ∣₂
computes q = cong select (T.squash₁ exists T.∣ q ∣₁)

opaque
  marked : ∣ s (suspMap 7 ν₅) ∣₂ ≡ ST.map (s top ∘∙_) suspended
  marked = T.rec (ST.squash₂ _ _) (λ q →
    let v = coextend q in
    cong ∣_∣₂ (cong s (sym (Coextension.lift-v v)) ∙ composition top (Coextension.v v))
      ∙ cong (ST.map (s top ∘∙_)) (sym (computes q))) exists

  witnessed : T.∥ Σ[ v ∈ Coextension ] ∣ s (Coextension.v v) ∣₂ ≡ suspended ∥₁
  witnessed = T.map (λ q → coextend q , sym (computes q)) exists
