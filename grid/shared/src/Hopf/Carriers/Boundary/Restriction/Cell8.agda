{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Restriction.Cell8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Carriers.Boundary.Extension.Seed8 as Seed
import Hopf.Carriers.Boundary.Restriction.Local8 as Operators
import Hopf.Carriers.Boundary.Restriction.Source8 as Source
import Hopf.Carriers.Boundary.Restriction.Map8 as Map

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ) (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module B = Seed.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (module S; module E; module P; Selection; module Solid)
  open B public using (module S; module E; module P; Selection)
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module H = B.Solid solid using (module C; module Reading; native; comparison; reader; restriction)
    open H public using (module C; reader; restriction)
    module O = Operators.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
      using (module Reading)
    module Reading (U V : S.Region) (pair : P.TotalProgram8 U V)
      (inc : (p : Cell) → U p → V p) (faces : Selection U)
      (propV : (p : Cell) → isProp (V p)) where
      module R = H.Reading U V pair inc faces propV using (lower; lowPair; lowerReadback; module At)
      module Q = O.Reading U V pair inc faces R.lower using (module At)
      module At (p : Cell) (r : rank p ≡ 7) (u : S.Certificate U p) where
        module Pr = R.At p r u using (module Local; certificate; cellInput)
        module Local = Pr.Local
        module C8 = Q.At p r u Pr.certificate using (module Trace)
        module Line = C8.Trace (λ k → Pr.cellInput k) using (Source; Map; module Aligned)

        module Proof = Line.Aligned
          (Source.Construction.Solid.Reading.At.source Cell proper inclusive weaken rank ident T propT inside X
            solid U V pair inc faces propV p r u)
          (Map.Construction.Solid.Reading.At.target Cell proper inclusive weaken rank ident T propT inside X
            solid U V pair inc faces propV p r u) using (operatorComparison)
        open Proof public using (operatorComparison)
