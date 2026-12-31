{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyUpperIntegral where

-- Both extra summands in odd sphere dimensions split canonically.
-- They are independent of any choice of stable generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq; _≃_)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Sum as Sum using ()
open import Cubical.Data.Fin.Base using (fone; fzero)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import ChosenCharts using (C; _⊕_)
open import TwentyUpperParity
open import TwentyRimLift using (g)
open IsGroupHom

Model = C 2 ⊕ C 24
axis₁₉ = invEq (fst Lower.equiv) (Low.one , 1π' 42)
axis₂₁ = invEq (fst Upper.equiv) (High.one , 1π' 42)

private
  invEq≡ : {X Y : Type₀} (e : X ≃ Y) (x : X) (y : Y) → fst e x ≡ y → invEq e y ≡ x
  invEq≡ e x y p = cong (invEq e) (sym p) ∙ retEq e x

abstract
  first-reading : fst H₁₉ axis₁₉ ≡ Low.one
  first-reading = cong fst (secEq (fst Lower.equiv) (Low.one , 1π' 42))

  middle : fst E₁₉ axis₁₉ ≡ g
  middle = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst E₁₉)
    (invEq≡ (fst Lower.equiv) v (Low.one , 1π' 42)
      (≡-× (Sum.rec (λ q → Empty.rec (bottom v t q)) (λ q → q)
        (Low.cases (fst H₁₉ v))) (cong (fst E₂₁) (cong (fst E₂₀) t ∙ killed)
          ∙ pres1 (snd E₂₁)))) ∙ t }) lift-eta

  upper : axis₂₁ ≡ w
  upper = invEq≡ (fst Upper.equiv) w (High.one , 1π' 42) (≡-×
    (T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst parity) (sym t)
      ∙ Read.Descend.triangle v ∙ Sum.rec (λ q → Empty.rec (top v t q))
        (λ q → q) (High.cases (fst H₂₀ v)) }) (onto w))
    Critical.square-suspends-to-zero)

module With (e : GroupEquiv (C 24) Stable) where
  lower-chart : GroupEquiv Model A₁₉
  lower-chart = compGroupEquiv (GroupEquivDirProd (second-stem 31) e) (invGroupEquiv Lower.equiv)

  upper-chart : GroupEquiv Model A₂₁
  upper-chart = compGroupEquiv (GroupEquivDirProd (first 34) e) (invGroupEquiv Upper.equiv)

  abstract
    lower-axis : fst (fst lower-chart) (fone , fzero) ≡ axis₁₉
    lower-axis = cong (λ z → invEq (fst Lower.equiv) (Low.one , z)) (pres1 (snd e))

    upper-axis : fst (fst upper-chart) (fone , fzero) ≡ w
    upper-axis = cong (λ z → invEq (fst Upper.equiv) (High.one , z)) (pres1 (snd e)) ∙ upper
