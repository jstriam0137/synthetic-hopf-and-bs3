{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Restriction.Local8 where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Foundations.NormalizedCellOperators as Operators
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductivePathEndpointCast as Endpoint
import Hopf.Foundations.NormalizedHomotopyCorner as Corner
import Hopf.Carriers.Induction.CarrierRestrictionData8 as Programs
import Hopf.Carriers.Canonical.Tower.CanonicalExtensionData8 as Environment
import Hopf.Carriers.Boundary.Restriction.Precompose8 as Precompose

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ) (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module E = Environment.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (module S; module Solid; Selection; drop)
  module S = E.S
  module P = Programs.Construction Cell Cell proper inclusive weaken rank ident T propT inside
    using (TotalProgram8; lowerProgram8; cellProgram8)
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module F = E.Solid solid using (module C; module At; module Lower)
    module Lower = F.Lower
    module Pre = Precompose.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
      using (module At)

    module Reading (U V : S.Region) (pair : P.TotalProgram8 U V)
      (inc : (q : Cell) → U q → V q) (faces : E.Selection U)
      (lower : Lower.Input U V (fst pair , P.lowerProgram8 (snd pair)) inc faces) where
      lowerReadback = Lower.readback U V (fst pair , P.lowerProgram8 (snd pair)) inc faces lower

      module At (p : Cell) (r : rank p ≡ 7) (u : S.Certificate U p)
        (cert : Path (S.Certificate V p)
          (λ q h → fst pair p (u p (ident p)) q (faces p (u p (ident p)) q h))
          (λ q h → inc q (u q h))) where
        module Local = F.At U faces p u using (belowFaces; nativeOperator; targetOperator; nativeBoundaryComparison)
        module Paths = Pre.At U V pair faces p r u using (module Arg; module Sq; kit; projection; first; local; base)
        open Paths using (module Arg; module Sq; kit; projection; first; local; base)

        family : I → Type ℓ
        family k = Lower.Input (S.Below p) V (P.cellProgram8 (snd pair) p r u k)
          (λ q h → cert (~ k) q (weaken h)) (λ q h → faces q (u q (weaken h)))

        boundary : (i : I) → NormalizedMap (S.const9 V {X = X}) (S.const7 (S.Below p) {X = X})
        boundary i = postcomposeNormalized (S.const9 V {X = X}) (S.const7 U {X = X})
          (S.res7 {U = S.Below p} {V = U} (S.includeFaces {U = U} {p = p} u) {X = X}) (lowerReadback i)
        targetBoundary : (i : I) → NormalizedMap (S.const9 V {X = X}) (S.const7 (S.Below p) {X = X})
        targetBoundary i = Lower.restriction (S.Below p) V (λ q h → cert i q (weaken h))

        rawOperator : (i : I) → Operators.Operators (S.const9 V {X = X})
          (S.const7 (S.Below p) {X = X}) (targetBoundary i)
        rawOperator i = (λ s → S.layer8 (E.drop s) p r (cert i)) , (λ x → refl)

        module Trace (cell : (k : I) → family k) where
          run : (k : I) → first k ≡ targetBoundary (~ k)
          run k = Lower.readback (S.Below p) V (P.cellProgram8 (snd pair) p r u k)
            (λ q h → cert (~ k) q (weaken h)) (λ q h → faces q (u q (weaken h))) (cell k)

          Source = Id.Identity (run i0) (λ i → boundary i)
          Map = Id.Identity (run i1) local

          module Aligned (source : Source) (target : Map) where
            abstract
              homotopy : PathP (λ k → first k ≡ targetBoundary (~ k)) (λ i → boundary i) local
              homotopy = Endpoint.cast {A = λ k → first k ≡ targetBoundary (~ k)}
                {a = run i0} {b = λ i → boundary i} {c = run i1} {d = local} source target (λ k → run k)

              boundarySquare : PathP (λ i → boundary i ≡ targetBoundary i) base refl
              boundarySquare = Corner.Structure.corner (S.const9 V {X = X}) (S.const7 (S.Below p) {X = X})
                {a = boundary i0} {b = projection} {c = targetBoundary i0} {d = boundary i1}
                first local (λ i → boundary i) (λ i → targetBoundary i) homotopy

              operatorComparison : PathP (λ i → Operators.Operators (S.const9 V {X = X})
                  (S.const7 (S.Below p) {X = X}) (boundary i))
                ((λ s → fst (Local.nativeOperator r) (Arg.localArgument s)) , snd (Local.nativeOperator r))
                (rawOperator i1)
              operatorComparison = Sq.Interface.solve kit
                {a = Local.nativeBoundaryComparison i0} {b = Local.nativeBoundaryComparison i1} {c = boundary i1}
                Local.nativeBoundaryComparison (λ i → boundary i) (λ i → targetBoundary i) boundarySquare
                (Local.targetOperator r) {last = rawOperator i1} (λ i → rawOperator i)
