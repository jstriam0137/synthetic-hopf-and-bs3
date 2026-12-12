{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.InverseChartEvaluation where

-- Read an inverse chart after aligning only its function maps.  Keeping
-- this section law neutral avoids unfolding dependent cochain values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv

abstract
  readInverse : {ℓA ℓB ℓD : Level}
    (A : Type ℓA) (B : Type ℓB) (D : Type ℓD)
    (read : A → B) (model : D → A) (code : D → B)
    (e : A ≃ B)
    (reader : read ≡ equivFun e)
    (modelMap : model ≡ (invEq e ∘ code))
    (d : D) → read (model d) ≡ code d
  readInverse A B D read model code e reader modelMap d =
    cong (λ r → r (model d)) reader
      ∙ cong (equivFun e) (funExt⁻ modelMap d)
      ∙ secEq e (code d)
