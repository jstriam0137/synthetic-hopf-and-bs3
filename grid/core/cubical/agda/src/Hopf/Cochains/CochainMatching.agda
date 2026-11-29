{-# OPTIONS --safe --cubical #-}

-- Contractible choices for extending a functional relation across a cell.
-- This is the ordinary Cubical PathP form of CochainMatching.v.  No
-- incidence representation or proof-irrelevant sort is used here.
module Hopf.Cochains.CochainMatching where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma

private
  variable
    ℓA ℓB ℓC ℓE ℓR ℓD ℓP ℓQ : Level

-- A functional relation includes its unique target and its witness.
Functional : {A : Type ℓA} {B : Type ℓB}
  → (A → B → Type ℓR) → Type (ℓ-max ℓA (ℓ-max ℓB ℓR))
Functional {A = A} {B = B} R = (a : A) → isContr (Σ B (R a))

exchangeFields : {T : Type ℓA}
  (P : T → Type ℓP) (Q : T → Type ℓQ)
  (D : (t : T) → P t → Q t → Type ℓD)
  → Iso
      (Σ (Σ T Q) (λ z → Σ (P (fst z)) (λ p → D (fst z) p (snd z))))
      (Σ (Σ T P) (λ z → Σ (Q (fst z)) (λ q → D (fst z) (snd z) q)))
exchangeFields P Q D .Iso.fun ((t , q) , p , w) = (t , p) , q , w
exchangeFields P Q D .Iso.inv ((t , p) , q , w) = (t , q) , p , w
exchangeFields P Q D .Iso.sec _ = refl
exchangeFields P Q D .Iso.ret _ = refl

assembleFunctional : {T : Type ℓA}
  (P : T → Type ℓP) (Q : T → Type ℓQ)
  (D : (t : T) → P t → Q t → Type ℓD)
  → isContr (Σ T Q)
  → ((t : T) (q : Q t) → isContr (Σ (P t) (λ p → D t p q)))
  → isContr
      (Σ (Σ T P) (λ z → Σ (Q (fst z)) (λ q → D (fst z) (snd z) q)))
assembleFunctional P Q D base fields =
  isOfHLevelRetractFromIso 0 (invIso (exchangeFields P Q D))
    (isContrΣ base (λ z → fields (fst z) (snd z)))

-- The boundary relation is functional at the selected source boundary.
-- Consequently the whole cell, including its matching path and relation
-- witness, is uniquely determined.  No arbitrary filler space is assumed
-- contractible.
cellFunctional : {A : Type ℓA} {B : Type ℓB}
  {C : Type ℓC} {E : Type ℓE}
  (R : A → B → Type ℓR) (d : C → E → Type ℓD)
  {a : A} {x x' : C} (p : x ≡ x') {e : E} (v : d x e)
  (c : B → E) (liftRelation : (b : B) → R a b → d x' (c b))
  → isContr (Σ B (R a))
  → isContr (Σ E (d x'))
  → isContr
      (Σ (Σ B (λ b → e ≡ c b))
        (λ f → Σ (R a (fst f))
          (λ w → PathP (λ i → d (p i) (snd f i)) v (liftRelation (fst f) w))))
cellFunctional {B = B} {E = E} R d {a = a} {x = x} p {e = e} v c
  liftRelation singleton boundary =
  J
    (λ x' p →
      (liftRelation : (b : B) → R a b → d x' (c b))
      → isContr (Σ E (d x'))
      → isContr
          (Σ (Σ B (λ b → e ≡ c b))
            (λ f → Σ (R a (fst f))
              (λ w → PathP (λ i → d (p i) (snd f i)) v (liftRelation (fst f) w)))))
    (λ liftRelation boundary →
      assembleFunctional (λ b → e ≡ c b) (R a)
        (λ b q w → PathP (λ i → d x (q i)) v (liftRelation b w))
        singleton
        (λ b w → isOfHLevelRetractFromIso 0 ΣPathIsoPathΣ
          (isContr→isContrPath boundary (e , v) (c b , liftRelation b w))))
    p liftRelation boundary
