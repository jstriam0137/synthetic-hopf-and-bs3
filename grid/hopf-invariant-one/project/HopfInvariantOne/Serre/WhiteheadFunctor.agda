{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.WhiteheadFunctor where

-- Functoriality of actual connected covers follows from their proved
-- pointed universal property.  The tower maps below remain the literal
-- truncation-induced maps of WhiteheadTower; their naturality is proved
-- by uniqueness of connected lifts.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Trunc
import HopfInvariantOne.Serre.WhiteheadTower as Whitehead
import HopfInvariantOne.Serre.ConnectedLifting as Lifting

module Universal {ℓX ℓA : Level} (X : Pointed ℓX) (A : Pointed ℓA) (q : ℕ)
  (connected : isConnected (suc q) (typ X)) where

  module W = Whitehead.Construction A
  module L = Lifting.Lifts X q connected A
    (λ a → Trunc.∣_∣ₕ {n = suc q} a ≡ Trunc.∣ pt A ∣ₕ) refl
    (λ a → isOfHLevelPath' q (Trunc.isOfHLevelTrunc (suc q)) _ _)

  lift-map : (X →∙ A) → X →∙ W.Cover q
  lift-map = invEq L.projection-equivalence

  lift-projection : (f : X →∙ A) → W.projection q ∘∙ lift-map f ≡ f
  lift-projection = secEq L.projection-equivalence

  projection-detects : (f g : X →∙ W.Cover q)
    → W.projection q ∘∙ f ≡ W.projection q ∘∙ g → f ≡ g
  projection-detects = L.projection-detects

module Maps {ℓA ℓB : Level} (A : Pointed ℓA) (B : Pointed ℓB) where
  module S = Whitehead.Construction A
  module T = Whitehead.Construction B

  module U (q : ℕ) = Universal (S.Cover q) B q (S.cover-connected q)

  on-map : (q : ℕ) → A →∙ B → S.Cover q →∙ T.Cover q
  on-map q f = U.lift-map q (f ∘∙ S.projection q)

  projection-square : (q : ℕ) (f : A →∙ B)
    → T.projection q ∘∙ on-map q f ≡ f ∘∙ S.projection q
  projection-square q f = U.lift-projection q (f ∘∙ S.projection q)

  step-square : (q : ℕ) (f : A →∙ B)
    → T.step q ∘∙ on-map (suc q) f ≡ on-map q f ∘∙ S.step q
  step-square q f = Universal.projection-detects (S.Cover (suc q)) B q
    (isConnectedSubtr (suc q) 1 (S.cover-connected (suc q))) _ _
    (sym (∘∙-assoc (T.projection q) (T.step q) (on-map (suc q) f))
      ∙ cong (_∘∙ on-map (suc q) f) (T.projection-step q)
      ∙ projection-square (suc q) f
      ∙ cong (f ∘∙_) (sym (S.projection-step q))
      ∙ sym (∘∙-assoc f (S.projection q) (S.step q))
      ∙ cong (_∘∙ S.step q) (sym (projection-square q f))
      ∙ ∘∙-assoc (T.projection q) (on-map q f) (S.step q))

on-identity : {ℓ : Level} (A : Pointed ℓ) (q : ℕ)
  → Maps.on-map A A q (id∙ A) ≡ id∙ (Whitehead.Construction.Cover A q)
on-identity A q = M.U.projection-detects q _ _
  (M.projection-square q (id∙ A) ∙ ∘∙-idʳ (W.projection q)
    ∙ sym (∘∙-idˡ (W.projection q)))
  where
  module W = Whitehead.Construction A
  module M = Maps A A

on-composition : {ℓA ℓB ℓC : Level}
  {A : Pointed ℓA} {B : Pointed ℓB} {C : Pointed ℓC}
  (q : ℕ) (g : B →∙ C) (f : A →∙ B)
  → Maps.on-map A C q (g ∘∙ f)
    ≡ Maps.on-map B C q g ∘∙ Maps.on-map A B q f
on-composition {A = A} {B = B} {C = C} q g f = AC.U.projection-detects q _ _
  (AC.projection-square q (g ∘∙ f)
    ∙ ∘∙-assoc g f (WA.projection q)
    ∙ cong (g ∘∙_) (sym (AB.projection-square q f))
    ∙ sym (∘∙-assoc g (WB.projection q) (AB.on-map q f))
    ∙ cong (_∘∙ AB.on-map q f) (sym (BC.projection-square q g))
    ∙ ∘∙-assoc (WC.projection q) (BC.on-map q g) (AB.on-map q f))
  where
  module WA = Whitehead.Construction A
  module WB = Whitehead.Construction B
  module WC = Whitehead.Construction C
  module AB = Maps A B
  module BC = Maps B C
  module AC = Maps A C

module Equivalences {ℓ : Level} {A B : Pointed ℓ} (e : A ≃∙ B) where
  module S = Whitehead.Construction A
  module T = Whitehead.Construction B
  module AB = Maps A B
  module BA = Maps B A

  forward : (q : ℕ) → S.Cover q →∙ T.Cover q
  forward q = AB.on-map q (≃∙map e)

  backward : (q : ℕ) → T.Cover q →∙ S.Cover q
  backward q = BA.on-map q (≃∙map (invEquiv∙ e))

  section-law : (q : ℕ) → forward q ∘∙ backward q ≡ id∙ (T.Cover q)
  section-law q = sym (on-composition q (≃∙map e) (≃∙map (invEquiv∙ e)))
    ∙ cong (Maps.on-map B B q) (≃∙→ret/sec∙ e .snd) ∙ on-identity B q

  retraction : (q : ℕ) → backward q ∘∙ forward q ≡ id∙ (S.Cover q)
  retraction q = sym (on-composition q (≃∙map (invEquiv∙ e)) (≃∙map e))
    ∙ cong (Maps.on-map A A q) (≃∙→ret/sec∙ e .fst) ∙ on-identity A q

  cover-iso : (q : ℕ) → Iso (typ (S.Cover q)) (typ (T.Cover q))
  cover-iso q .Iso.fun = forward q .fst
  cover-iso q .Iso.inv = backward q .fst
  cover-iso q .Iso.sec x i = section-law q i .fst x
  cover-iso q .Iso.ret x i = retraction q i .fst x

  cover-equivalence : (q : ℕ) → S.Cover q ≃∙ T.Cover q
  cover-equivalence q = isoToEquiv (cover-iso q) , forward q .snd
