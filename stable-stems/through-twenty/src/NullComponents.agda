{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NullComponents where

-- Components of nullhomotopies form a torsor for [ΣX,Y].
-- Pullback and pushforward act on differences by the ordinary
-- suspension and postcomposition, respectively.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; lUnit; lCancel; assoc; symDistr; cong-∙)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso; compIso)
open import Cubical.Foundations.HLevels using (isOfHLevel≃)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import HigherStems.TodaNullVariation using (module Adjunct; module Pre; module Post)

Null : {X Y : Pointed₀} → (X →∙ Y) → Type₀
Null f = f ≡ const∙ _ _

module At {X Y : Pointed₀} (f : X →∙ Y) where
  abstract
    chart : ∥ Null f ∥₂ → ∥ Susp∙ (typ X) →∙ Y ∥₂ ≃ ∥ Null f ∥₂
    chart = ST.rec (isOfHLevel≃ 2 ST.squash₂ ST.squash₂) λ p →
      isoToEquiv (ST.setTruncIso (compIso (invIso (Adjunct.comparison X Y))
        (equivToIso (compPathlEquiv p))))

private
  abstract
    difference : {X Y : Type₀} (F : X → Y) {x b : X} {c : Y}
      (t : F b ≡ c) (p q : x ≡ b) →
      sym (cong F p ∙ t) ∙ (cong F q ∙ t) ≡ sym t ∙ cong F (sym p ∙ q) ∙ t
    difference F t p q = cong (_∙ (cong F q ∙ t)) (symDistr (cong F p) t)
      ∙ sym (assoc _ _ _) ∙ cong (sym t ∙_) (assoc _ _ _)
      ∙ cong (λ r → sym t ∙ r ∙ t) (sym (cong-∙ F (sym p) q))

    cancel : {X : Type₀} {a b : X} (p q : a ≡ b) → sym p ∙ q ≡ refl → p ≡ q
    cancel p q h = rUnit p ∙ cong (p ∙_) (sym h)
      ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

module Pull {X B Y : Pointed₀} (g : B →∙ Y) (h : X →∙ B) where
  private
    t : const∙ B Y ∘∙ h ≡ const∙ _ _
    t = ΣPathP (refl , sym (rUnit refl))
    module A = Adjunct X Y
  pull : Null g → Null (g ∘∙ h)
  pull p = cong (_∘∙ h) p ∙ t

  module With (vanish : (u : Susp∙ (typ B) →∙ Y) →
    ∣ u ∘∙ suspFun∙ (fst h) ∣₂ ≡ ∣ const∙ _ _ ∣₂) where
    abstract
      same : (p q : Null g) → ∣ pull p ∣₂ ≡ ∣ pull q ∣₂
      same p q = T.rec (ST.squash₂ _ _) (λ e →
        cong ∣_∣₂ (cancel (pull p) (pull q) (difference (_∘∙ h) t p q ∙ e)))
        (A.null-loop (Pre.loop h (sym p ∙ q))
          (cong ∣_∣₂ (Pre.natural h (sym p ∙ q)) ∙ vanish (Adjunct.map B Y (sym p ∙ q))))

    component : T.∥ Null g ∥₁ → ∥ Null (g ∘∙ h) ∥₂
    component = T.rec→Set ST.squash₂ (λ p → ∣ pull p ∣₂) same

module Push {X Y Z : Pointed₀} (g : Y →∙ Z) (f : X →∙ Y) where
  private
    t = snd (post∘∙ X g)
  push : Null f → Null (g ∘∙ f)
  push p = cong (g ∘∙_) p ∙ t

  abstract
    kernel : (p q : Null f) → ∣ push p ∣₂ ≡ ∣ push q ∣₂ →
      ∣ g ∘∙ Adjunct.map X Y (sym p ∙ q) ∣₂ ≡ ∣ const∙ _ _ ∣₂
    kernel p q e = T.rec (ST.squash₂ _ _) (λ s → cong ∣_∣₂
      (Post.natural X g (sym p ∙ q)
        ∙ cong (Adjunct.map X Z) (sym (difference (g ∘∙_) t p q)
          ∙ cong (sym (push p) ∙_) (sym s) ∙ lCancel (push p))
        ∙ Adjunct.unit X Z)) (Iso.fun ST.PathIdTrunc₀Iso e)

open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.FinSet.Base using (isFinSet; isPropIsFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import LeastAttainedComponent as Least

-- Choose an attained component after postcomposition. The remaining
-- ambiguity in a nullhomotopy lies in the kernel of g on [ΣX,Y].
module Select {X Y Z : Pointed₀} {m : ℕ} (g : Y →∙ Z) (f : X →∙ Y)
  (finite : isFinSet ∥ Susp∙ (typ X) →∙ Y ∥₂)
  (labels : ∥ Susp∙ (typ X) →∙ Z ∥₂ ≃ Fin m)
  (exists : T.∥ Null f ∥₁) (origin : ∥ Null (g ∘∙ f) ∥₂) where
  private
    module A = Push g f
    source : isFinSet ∥ Null f ∥₂
    source = T.rec isPropIsFinSet (λ p → EquivPresIsFinSet (At.chart f ∣ p ∣₂) finite) exists
    module S = Least.At A.push source (compEquiv (invEquiv (At.chart (g ∘∙ f) origin)) labels) exists
  open S public using (Selected; attained)

  abstract
    kernel : (p q : Selected) → ∣ g ∘∙ Adjunct.map X Y (sym (fst p) ∙ fst q) ∣₂ ≡ ∣ const∙ _ _ ∣₂
    kernel p q = A.kernel (fst p) (fst q) (S.same p q)
