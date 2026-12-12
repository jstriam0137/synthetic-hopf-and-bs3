{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Evaluation.Action5 where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityComposition as IC
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Boundary.Evaluation.CornerData as CornerData
import Hopf.Carriers.Boundary.Evaluation.Datum5 as Data
import Hopf.Carriers.Canonical.Boundary.CanonicalEvaluationIdentity4 as Previous

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module D = Data.Construction Cell proper inclusive weaken rank ident T propT inside X
  open D public using (module S; module P; Selection; lowerPair)
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module Z = D.Solid solid
    module Q = Z.Q
    module N = Previous.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
    module At (U V W : S.Region) (j : (q : Cell) → V q → W q)
      (d : P.TotalProgram5 U V) (inc : (q : Cell) → U q → V q) (fs : Selection U) (w : Q.Input U V d inc fs)
      (p : Cell) (r : rank p ≡ 4) (u : S.Certificate U p) where
      mapped = P.mapTotal5 {U = U} {V = V} {W = W} j d
      witness = Q.mapInput {U = U} {V = V} {W = W} j d inc fs w
      module L = Z.At U V d inc fs w p r u
      module R = Z.At U W mapped (λ q v → j q (inc q v)) fs witness p r u
      module F = L.F
      before : S.Cochain9 W X → F.Datum
      before s = L.sample (S.res9 {U = V} {V = W} j {X = X} s)
      after : S.Cochain9 W X → F.Datum
      after = R.sample

      trace : (s : S.Cochain9 W X) (k i : I) → Id.Identity {A = S.Cochain4 (S.Below p) X}
        (F.Datum.trace (before s) k i) (F.Datum.trace (after s) k i)
      trace s k i = Id.apply (λ t → fst (t i) s)
        (Id.reverse (N.mapIdentity {U = S.Below p} {V = V} {W = W} j
          (P.cellProgram5 (snd d) p r u k) (λ q h → Q.certificate w p r u (~ k) q (weaken h))
          L.A.Local.belowFaces (Q.cellInput w p r u k)))
      datumPath : (s : S.Cochain9 W X) → before s ≡ after s
      datumPath s a = F.datum (λ k i → Right.rightPath (trace s k i) a) (F.Datum.cells (after s))
      rightDatum : (s : S.Cochain9 W X) (a : I) → Id.Identity (datumPath s a) (after s)
      rightDatum s a = Id.identity {x = after s}
      sameDatum : (s : S.Cochain9 W X) → Id.Identity (before s) (after s)
      sameDatum s = rightDatum s i0
      cell : (i : I) (s : S.Cochain9 W X) → Id.Identity {A = F.G.Observation}
        (fst (L.A.boundary i) (S.res9 j {X = X} s) , fst (L.A.operatorComparison i) (S.res9 j {X = X} s))
        (fst (R.A.boundary i) s , fst (R.A.operatorComparison i) s)
      cell i s = IC.compose (L.observation i (S.res9 j {X = X} s))
        (IC.compose (Id.apply (F.evaluate i) (sameDatum s)) (Id.reverse (R.observation i s)))
