{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Evaluation.PureUnit7 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityComposition as IC
import Hopf.Carriers.Induction.CarrierExtensionData7 as FullEnv
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation7 as Reading

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module S = Cochains.Construction Cell proper inclusive weaken rank
  module Ge = FullEnv.Construction Cell Cell proper inclusive weaken rank ident
    proper inclusive weaken rank T propT inside X
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module C = Reading.Construction.Solid Cell Cell proper inclusive weaken rank ident
      proper inclusive weaken rank T propT inside X solid
    module At (U V : S.Region) (pair : Ge.P.TotalProgram7 U V)
      (p : Cell) (r : rank p ≡ 6) (u : S.Certificate U p) where
      take : Ge.Env7 U → C.LocalDomain6.Domain p
      take e = Ge.at7 {U = U} e p (u p (ident p)) ,
        Ge.restrictEnv6 {U = S.Below p} {V = U} (S.includeFaces {U = U} {p = p} u) (Ge.lowerEnv7 {U = U} e) , Ge.pathEnv7 {U = U} e p r u

      localArgument : S.Cochain9 V X → C.LocalDomain6.Domain p
      localArgument s = take (Ge.makeEnv7 U V pair s)
      environmentLine : (i : I) → Id.Identity (Ge.constEnv7 U)
        (λ x → snd (Ge.makePair7 U V pair) x i)
      environmentLine i = Id.identity
      environmentUnit : Id.Identity (Ge.constEnv7 U)
        (λ x → Ge.makeEnv7 U V pair (S.const9 V x))
      environmentUnit = environmentLine i1
      constantLocal : Id.Identity (λ x → take (Ge.constEnv7 U x)) (C.LocalDomain6.unit p)
      constantLocal = Id.identity
      unitIdentity : Id.Identity (λ x → localArgument (S.const9 V x)) (C.LocalDomain6.unit p)
      unitIdentity = IC.compose (Id.reverse (Id.apply (λ f x → take (f x)) environmentUnit)) constantLocal
