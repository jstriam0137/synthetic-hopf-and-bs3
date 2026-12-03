{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Extension.Seed8 where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.HLevels using (isProp→PathP)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Carriers.Induction.CarrierRestrictionData8 as Programs
import Hopf.Carriers.Canonical.Tower.CanonicalExtensionData8 as Environment
import Hopf.Carriers.Canonical.Tower.CanonicalEvaluation7 as Previous

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module S = Cochains.Construction Cell proper inclusive weaken rank
    using (Region; Certificate; Below; includeFaces; Cochain7; Cochain8; Cochain9; cochain8; layer8;
           const7; const8; const9; res7; res8; res9)
  module Env = Environment.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (Selection; drop; module E; module Solid)
  open Env public using (Selection; drop; module E)
  module Prior = Previous.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (module P; module Solid)
  module P = Programs.Construction Cell Cell proper inclusive weaken rank ident T propT inside
    using (TotalProgram8; canonicalTotal8; lowerProgram8; cellProgram8; cellInclusion)
  lowerPair : {U V : S.Region} → P.TotalProgram8 U V → Prior.P.TotalProgram7 U V
  lowerPair pair = fst pair , P.lowerProgram8 (snd pair)

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module ES = Env.Solid solid using (module C; module At; native; comparison)
    module C = ES.C
    open ES public using (native; comparison)
    module Lower = Prior.Solid solid using (Input; inputProp; canonical; mapInput; restrictInput; reader; restriction; readback)
    reader : (U V : S.Region) (pair : P.TotalProgram8 U V) → Selection U →
      NormalizedMap (S.const9 V {X = X}) (S.const8 U {X = X})
    reader U V pair faces = strictPrecomposeNormalized (S.const9 V {X = X})
      (E.makeEnv8 U V pair) (S.const8 U {X = X}) (native U faces)
    restriction : (U V : S.Region) → ((p : Cell) → U p → V p) →
      NormalizedMap (S.const9 V {X = X}) (S.const8 U {X = X})
    restriction U V inc = (λ s → S.res8 inc {X = X} (drop s)) , (λ x → refl)

    module Reading (U V : S.Region) (pair : P.TotalProgram8 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (propV : (q : Cell) → isProp (V q)) where
      lowPair : Prior.P.TotalProgram7 U V
      lowPair = lowerPair {U = U} {V = V} pair
      abstract
        lower : Lower.Input U V lowPair inclusion faces
        lower = Lower.canonical U V propV lowPair inclusion faces
      lowerReadback : Lower.reader U V lowPair faces ≡ Lower.restriction U V inclusion
      lowerReadback = Lower.readback U V lowPair inclusion faces lower
      module At (p : Cell) (r : rank p ≡ 7) (u : S.Certificate U p) where
        module Local = ES.At U faces p u using (belowFaces; localPair; localInclusion; localInput;
          localProjection; localCanonicalization; localTail; nativeBoundaryComparison; nativeOperator; targetOperator)
        abstract
          certificate : Path (S.Certificate V p)
            (λ q h → fst pair p (u p (ident p)) q (faces p (u p (ident p)) q h))
            (λ q h → inclusion q (u q h))
          certificate i q h = propV q
            (fst pair p (u p (ident p)) q (faces p (u p (ident p)) q h)) (inclusion q (u q h)) i
        family : I → Type ℓ
        family k = Lower.Input (S.Below p) V (P.cellProgram8 (snd pair) p r u k)
          (λ q h → certificate (~ k) q (weaken h)) Local.belowFaces
        firstInput : family i0
        firstInput = Lower.restrictInput {U = S.Below p} {V = U} {W = V}
          (S.includeFaces u) lowPair inclusion faces lower
        lastInput : family i1
        lastInput = Lower.mapInput {U = S.Below p} {V = T p} {W = V} (P.cellInclusion (fst pair) u)
          Local.localPair Local.localInclusion Local.belowFaces Local.localInput
        abstract
          cellInput : PathP family firstInput lastInput
          cellInput = isProp→PathP {B = family}
            (λ k → Lower.inputProp (S.Below p) V propV (P.cellProgram8 (snd pair) p r u k)
              (λ q h → certificate (~ k) q (weaken h)) Local.belowFaces) firstInput lastInput
