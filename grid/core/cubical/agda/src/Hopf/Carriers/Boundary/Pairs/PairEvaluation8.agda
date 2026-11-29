{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Pairs.PairEvaluation8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Boundary.Extension.Seed8 as Seed
import Hopf.Carriers.Boundary.Restriction.Raw8 as Raw
import Hopf.Carriers.Boundary.Pairs.PairComposition as Compose

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module B = Seed.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (module S; module E; module P; Selection; module Solid)
  open B public using (module S; module E; module P; Selection)
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module H = B.Solid solid using (module C; native; comparison; reader; restriction)
    open H public using (module C; reader; restriction)
    module R = Raw.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid using (readback)
    open R public using (readback)
    module At (U V : S.Region) (p : P.TotalProgram8 U V) where
      module K = Compose.Construction (S.const9 V {X = X}) (E.makeEnv8 U V p) (S.const8 U {X = X})
      packet : K.Packet
      packet = E.constEnv8 U , E.makePair8 U V p

      slide : I → K.Packet
      slide i = (λ x → snd (E.makePair8 U V p) x i) , E.makeEnv8 U V p ,
        (λ x j → snd (E.makePair8 U V p) x (i ∨ j))
      line : (i : I) → Id.Identity packet (slide i)
      line i = Id.identity
      kit : K.Interface packet
      kit = K.named packet (Id.reverse (line i1))
      solve = K.Interface.compare kit

    abstract
      readerComparison : (m : C.Model8) (U V : S.Region) (p : P.TotalProgram8 U V)
        (inc : (z : Cell) → U z → V z) (faces : Selection U) (propV : (z : Cell) → isProp (V z)) →
        composeNormalized (S.const9 V {X = X}) (E.constEnv8 U) (S.const8 U {X = X})
          (E.makePair8 U V p) (C.readEnvPair8 m U) ≡ restriction U V inc
      readerComparison m U V p inc faces propV = At.solve U V p (C.readEnvPair8 m U) (H.native U faces)
        (restriction U V inc) (H.comparison m U faces) (readback U V p inc faces propV)
