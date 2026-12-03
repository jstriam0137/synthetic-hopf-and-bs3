{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Boundary.Ambient4 where

-- Required whole-path naturalities for the stage5 retained successor.
-- Their fresh-interval Identity cache prevents repeated expansion of the
-- entire normalized path in the next homotopy endpoint conversion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Carriers.Canonical.Boundary.CanonicalEvaluation4 as Core

import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Canonical.ConeExtensions.MapValue4 as Values

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module B = Core.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (module S; module P; Selection; module Solid)
  module S = B.S
  module P = B.P
  Selection = B.Selection
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    open B.Solid solid using (Input; mapInput; restrictInput; readback)

    module R = B.Solid solid
    module M = Values.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
    module At (U V W : S.Region) (j : (q : Cell) → V q → W q)
      (pair : P.TotalProgram4 U V) (inc : (q : Cell) → U q → V q) (fs : Selection U)
      (w : Input U V pair inc fs) where
      module F = R.Fixed U
      before = readback U V pair inc fs w
      after = readback U W (P.mapTotal4 {U = U} {V = V} {W = W} j pair)
        (λ q v → j q (inc q v)) fs (mapInput {U = U} {V = V} {W = W} j pair inc fs w)
      unit : (i : I) (x : X) (h : I) →
        Id.Identity {A = S.Cochain4 U X} (snd (before i) x h) (snd (after i) x h)
      unit i x h = Id.apply (λ d → F.evaluate d i x h)
        (F.fusion {V = V} {W = W} j (pair , inc , fs , w))

    mapReadback : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (pair : P.TotalProgram4 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (witness : Input U V pair inclusion faces) →
      cong (strictPrecomposeNormalized (S.const9 W {X = X}) (S.res9 j {X = X})
        (S.const4 U {X = X})) (readback U V pair inclusion faces witness)
      ≡ readback U W (P.mapTotal4 {U = U} {V = V} {W = W} j pair) (λ p u → j p (inclusion p u)) faces
          (mapInput {U = U} {V = V} {W = W} j pair inclusion faces witness)
    mapReadback {U = U} {V = V} {W = W} j pair inclusion faces witness a i =
      (λ s → Right.rightPath (M.mapValue {U = U} {V = V} {W = W} j pair inclusion faces witness i s) a) ,
      (λ x h → Right.rightPath (At.unit U V W j pair inclusion faces witness i x h) a)


