{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.TerminalField where

-- The unique top rank is an ordinary contractible index type.  Neither
-- incidence witnesses nor natural-number rank paths are treated strictly.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open Empty using (⊥)

private
  variable
    ℓC ℓU ℓF ℓB ℓD ℓX ℓR : Level

reverseFiberContr : {X : Type ℓX} {Y : Type ℓD}
  (f : X → Y) → isEquiv f → (y : Y)
  → isContr (Σ X (λ x → y ≡ f x))
reverseFiberContr f eq y =
  isOfHLevelRetractFromIso 0 reverse (eq .equiv-proof y)
  where
  reverse : Iso (Σ _ (λ x → y ≡ f x)) (fiber f y)
  Iso.fun reverse (x , p) = x , sym p
  Iso.inv reverse (x , p) = x , sym p
  Iso.sec reverse _ = refl
  Iso.ret reverse _ = refl

vacantFields : {Cell : Type ℓC}
  (R : Cell → Type ℓR) (U : Cell → Type ℓU)
  (absent : (q : Cell) → R q → U q → ⊥)
  (F : (q : Cell) → R q → U q → Type ℓF)
  → isContr ((q : Cell) (r : R q) (u : U q) → F q r u)
vacantFields R U absent F =
  isContrΠ λ q → isContrΠ λ r → isContrΠ λ u →
    Empty.rec (absent q r u)

module UniqueTop
  (Cell : Type ℓC) (rank : Cell → ℕ)
  (U : Cell → Type ℓU) (propU : (q : Cell) → isProp (U q))
  (p : Cell) (k : ℕ) (rk : rank p ≡ k) (here : U p)
  (unique : (q : Cell) → rank q ≡ k → U q → q ≡ p)
  where

  TopIndex : Type (ℓ-max ℓC ℓU)
  TopIndex = Σ Cell (λ q → (rank q ≡ k) × U q)

  topIndexContr : isContr TopIndex
  topIndexContr = (p , rk , here) , λ { (q , r , u) →
    Σ≡Prop (λ q → isProp× (isSetℕ (rank q) k) (propU q))
      (sym (unique q r u)) }

  topEvaluationIso : (F : (q : Cell) → rank q ≡ k → U q → Type ℓF)
    → Iso ((q : Cell) (r : rank q ≡ k) (u : U q) → F q r u)
      (F p rk here)
  topEvaluationIso F = compIso collect (Π-contractDomIso topIndexContr)
    where
    D : TopIndex → Type _
    D (q , r , u) = F q r u

    collect : Iso ((q : Cell) (r : rank q ≡ k) (u : U q) → F q r u)
      ((j : TopIndex) → D j)
    Iso.fun collect f (q , r , u) = f q r u
    Iso.inv collect f q r u = f (q , r , u)
    Iso.sec collect _ = refl
    Iso.ret collect _ = refl

  topEvaluation : (F : (q : Cell) → rank q ≡ k → U q → Type ℓF)
    → ((q : Cell) (r : rank q ≡ k) (u : U q) → F q r u) ≃ F p rk here
  topEvaluation F = isoToEquiv (topEvaluationIso F)

  module Principal
    {B : Type ℓB} {D : Type ℓD} {X : Type ℓX}
    (res : B → D) (resEquiv : isEquiv res) (constant : X → D)
    (F : (s : B) (q : Cell) → rank q ≡ k → U q → Type ℓF)
    (fieldEquiv : (s : B) → F s p rk here ≃ Σ X (λ x → res s ≡ constant x))
    where

    principalTopEval :
      Σ B (λ s → (q : Cell) (r : rank q ≡ k) (u : U q) → F s q r u) ≃ X
    principalTopEval = compEquiv
      (Σ-cong-equiv-snd (λ s → compEquiv (topEvaluation (F s)) (fieldEquiv s)))
      (compEquiv (isoToEquiv reorder)
        (Σ-contractSnd (λ x → resEquiv .equiv-proof (constant x))))
      where
      reorder : Iso (Σ B (λ s → Σ X (λ x → res s ≡ constant x)))
        (Σ X (λ x → fiber res (constant x)))
      Iso.fun reorder (s , x , h) = x , s , h
      Iso.inv reorder (x , s , h) = s , x , h
      Iso.sec reorder _ = refl
      Iso.ret reorder _ = refl

    principalTopEval-β :
      (s : B) (f : (q : Cell) (r : rank q ≡ k) (u : U q) → F s q r u)
      → fst principalTopEval (s , f) ≡ fst (fst (fieldEquiv s) (f p rk here))
    principalTopEval-β s f = refl

