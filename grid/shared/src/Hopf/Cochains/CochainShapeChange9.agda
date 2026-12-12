{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.CochainShapeChange9 where

-- Ordinary paths of proposition-valued incidence structures change the
-- whole cochain type.  Constants, restrictions and coefficient maps are
-- retained as part of the transported package.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedPost10 as Post
import Hopf.Cochains.SectionChangePackage as Packages

module Construction {ℓ : Level} (D : Type ℓ) where
  record Shape : Type (ℓ-suc ℓ) where
    field
      proper inclusive : D → D → hProp ℓ
      weaken : (p q : D) → fst (proper p q) → fst (inclusive p q)
      rank : D → ℕ
  open Shape public

  module At (shape : Shape) where
    module C = Core.Construction D
      (λ p q → fst (proper shape p q))
      (λ p q → fst (inclusive shape p q))
      (λ {p} {q} → weaken shape p q) (rank shape)
      using (Cochain9; const9; res9)
    module F = Post.Construction D
      (λ p q → fst (proper shape p q))
      (λ p q → fst (inclusive shape p q))
      (λ {p} {q} → weaken shape p q) (rank shape) using (post9)

  module Between (before after : Shape) where
    module S = At before
    module T = At after
    module Q = Packages.Construction D S.C.Cochain9 T.C.Cochain9
      S.C.const9 T.C.const9 S.C.res9 T.C.res9 S.F.post9 T.F.post9
    open Q public

  Change9 : Shape → Shape → Type (ℓ-suc ℓ)
  Change9 before after = Between.Package before after

  identity : (shape : Shape) → Change9 shape shape
  identity shape = Packages.Identity.identity D (At.C.Cochain9 shape)
    (At.C.const9 shape) (At.C.res9 shape) (At.F.post9 shape)

  abstract
    change : {before after : Shape} → before ≡ after → Change9 before after
    change {before} = J (λ after _ → Change9 before after) (identity before)

    changeRefl : (before : Shape) →
      change {before = before} refl ≡ identity before
    changeRefl before = JRefl (λ after _ → Change9 before after) (identity before)

  shapePath : (before after : Shape)
    (pr : proper before ≡ proper after)
    (inc : inclusive before ≡ inclusive after)
    (rk : rank before ≡ rank after) → before ≡ after
  proper (shapePath before after pr inc rk i) = pr i
  inclusive (shapePath before after pr inc rk i) = inc i
  rank (shapePath before after pr inc rk i) = rk i
  weaken (shapePath before after pr inc rk i) = square i
    where
    square : PathP (λ i → (p q : D) → fst (pr i p q) → fst (inc i p q))
      (weaken before) (weaken after)
    square = isProp→PathP (λ i → isPropΠ (λ p → isPropΠ (λ q →
      isPropΠ (λ _ → snd (inc i p q))))) (weaken before) (weaken after)
