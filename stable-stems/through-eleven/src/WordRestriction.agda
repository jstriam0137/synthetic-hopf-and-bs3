{-# OPTIONS --safe --cubical --guardedness #-}
module WordRestriction where

-- Over the constant word the two summands of the comparison are
-- the value at the basepoint and the pointed suspension adjoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; assoc; symDistr)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathrEquiv; symIso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_; ≡-×; Σ-cong-equiv-snd; Σ-cong-equiv-fst)
open import Cubical.HITs.Susp using (toSuspPointed; ΩSuspAdjointIso; Susp∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Connected using (isConnected)
import WordSections

private
  adjust : {A : Type₀} {u v : A} (p q : u ≡ v) (s : u ≡ u) →
    sym p ∙ (sym s ∙ q) ≡ (sym p ∙ q) ∙ sym (sym q ∙∙ s ∙∙ q)
  adjust p q s = cong (sym p ∙_) (sym (compPathl-cancel q (sym s ∙ q)))
    ∙ assoc (sym p) q (sym q ∙ sym s ∙ q)
    ∙ cong ((sym p ∙ q) ∙_) (sym
      (cong sym (doubleCompPath≡compPath (sym q) s q)
       ∙ symDistr (sym q) (s ∙ q)
       ∙ cong (_∙ q) (symDistr s q) ∙ sym (assoc (sym q) (sym s) q)))

module On (X Z : Pointed₀) (c : isConnected 3 (typ (Ω (Susp∙ (typ (Susp∙ (typ X))))))) where
  S = Susp∙ (typ X)
  R = Susp∙ (typ S)
  B = Ω R
  Y = Ω Z
  L = Ω Y
  T = R →∙ Z
  j : X →∙ Ω B
  j = Ω→ (toSuspPointed S) ∘∙ toSuspPointed X
  module W = WordSections.On B Y c T Ω→

  private
    pair : (X →∙ L) × typ L → (typ X → typ L)
    pair (f , r) x = r ∙ sym (fst f x)

    split : (typ X → typ L) → (X →∙ L) × typ L
    fst (fst (split g)) x = sym (sym (g (pt X)) ∙ g x)
    snd (fst (split g)) = cong sym (lCancel _)
    snd (split g) = g (pt X)

    pairing : isEquiv pair
    pairing = isoToIsEquiv (iso pair split (λ g → funExt λ x → compPathl-cancel (g (pt X)) (g x))
      λ { (f , r) → ≡-× (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        cong sym (cong (λ z → sym (r ∙ sym z) ∙ r ∙ sym (fst f x)) (snd f)
          ∙ cong (λ z → sym z ∙ r ∙ sym (fst f x)) (sym (rUnit r))
          ∙ compPathl-cancel (sym r) _))) (cong (λ z → r ∙ sym z) (snd f) ∙ sym (rUnit r)) })

    adj : T ≃ (X →∙ L)
    adj = isoToEquiv (compIso (invIso ΩSuspAdjointIso) (invIso ΩSuspAdjointIso))

    chart : W.D refl ≃ ((X →∙ L) × typ L)
    chart = compEquiv (Σ-cong-equiv-snd (λ t → compEquiv (isoToEquiv symIso)
      (compPathrEquiv (snd (Ω→ t))))) (Σ-cong-equiv-fst adj)

    law : (a : W.D refl) → pair (fst chart a) ≡ W.read refl a ∘ fst j
    law (t , p) = funExt λ x →
      cong (λ z → (sym p ∙ snd (Ω→ t)) ∙ sym z) (Ω→∘ (Ω→ t) (toSuspPointed S)
        (fst (toSuspPointed X) x))
      ∙ sym (adjust p (snd (Ω→ t)) (cong (fst (Ω→ t)) (fst j x)))

  restrict : (typ (Ω B) → typ L) → typ X → typ L
  restrict g = g ∘ fst j

  abstract
    comparison : isEquiv (restrict ∘ W.read refl)
    comparison = subst isEquiv (funExt law) (snd (compEquiv chart (pair , pairing)))

    twice : (n : ℕ) → isOfHLevel (suc n) T → isOfHLevel (suc n) (typ Y) →
      isEquiv W.compare → (s : (x : typ B) → W.D x) →
      let f = W.read refl (s refl)
      in isEquiv (cong {x = refl} {y = refl} (cong {x = f} {y = f} restrict))
    twice n t u h s = rCancelIsEquiv _ _
      (isEquiv→isEmbedding (isEquiv→isEmbedding comparison (s refl) (s refl)) refl refl)
      (W.twice n t u h s)
