{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Restriction.Raw8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Carriers.Boundary.Restriction.Cell8 as Cells
import Hopf.Carriers.Boundary.Extension.Finish8 as Complete

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ) (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module B = Cells.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (module S; module E; module P; Selection; module Solid)
  open B public using (module S; module E; module P; Selection)
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module H = B.Solid solid using (module C; module Reading; reader; restriction)
    open H public using (module C; reader; restriction)
    module F = Complete.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
      using (module At)
    abstract
      readback : (U V : S.Region) (pair : P.TotalProgram8 U V)
        (inc : (p : Cell) → U p → V p) (faces : Selection U) (propV : (p : Cell) → isProp (V p)) →
        reader U V pair faces ≡ restriction U V inc
      readback U V pair inc faces propV = F.At.finish U V pair inc faces propV
        (λ p r u → H.Reading.At.operatorComparison U V pair inc faces propV p r u)
