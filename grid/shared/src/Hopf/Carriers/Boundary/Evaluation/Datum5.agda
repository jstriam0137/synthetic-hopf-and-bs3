{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Evaluation.Datum5 where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityComposition as IC
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Boundary.Evaluation.CornerData as CornerData
import Hopf.Carriers.Canonical.Boundary.CanonicalEvaluation5 as Raw

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module B = Raw.Construction Cell proper inclusive weaken rank ident T propT inside X
  open B public using (module S; module P; Selection; lowerPair)
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module Q = B.Solid solid
    module At (U V : S.Region) (d : P.TotalProgram5 U V) (inc : (q : Cell) → U q → V q)
      (fs : Selection U) (w : Q.Input U V d inc fs)
      (p : Cell) (r : rank p ≡ 4) (u : S.Certificate U p) where
      module A = Q.Reading.At U V d inc fs w p r u
      module F = CornerData.Shape (S.const4 (S.Below p) {X = X})
      module E = CornerData.Evaluation (S.const9 V {X = X}) (S.const4 (S.Below p) {X = X})
      module D = E.At A.first A.local (λ i → A.boundary i) (λ i → A.targetBoundary i)
        A.homotopy {op = A.rawOperator i0} {last = A.rawOperator i1} (λ i → A.rawOperator i)
      sample : S.Cochain9 V X → F.Datum
      sample = D.sample
      observation : (i : I) (s : S.Cochain9 V X) → Id.Identity {A = F.G.Observation}
        (fst (A.boundary i) s , fst (A.operatorComparison i) s) (F.evaluate i (sample s))
      observation i s = D.observation i s
