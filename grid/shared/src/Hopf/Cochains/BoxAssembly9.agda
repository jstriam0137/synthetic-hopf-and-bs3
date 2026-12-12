{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.BoxAssembly9 where

-- A structural contraction theorem for assembled regions.  A geometric
-- application supplies a finite assembly tree.  The leaves are actual
-- principal cells and every split carries ordinary incidence maps and
-- a cover proof.  No rectangular decomposition is assumed implicitly.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec)
open import Hopf.Cochains.PullbackConstants
import Hopf.Cochains.CertificateCover as Certificates
import Hopf.Cochains.BoundedCochains as Records
import Hopf.Cochains.BoundedExcisionStages as Excision
import Hopf.Carriers.BoundedSectionPrincipal as Principal

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ)
  (properProp : (q p : Cell) → isProp (proper q p))
  (faceThenProper : {a b c : Cell} → inclusive a b → proper b c → proper a c)
  (strict : {q p : Cell} → proper q p → rank q < rank p)
  where

  module C = Records.Construction Cell proper inclusive weaken rank
    using (Region; Cochain9; const9; res9)
  open C
  module Cert = Certificates.Construction Cell inclusive reflexive using (DownwardClosed)

  record RegionData : Type (ℓ-suc ℓ) where
    constructor regionData
    field
      support : Region
      supportProp : (p : Cell) → isProp (support p)
      supportDown : Cert.DownwardClosed support
      supportDec : (p : Cell) → Dec (support p)
  open RegionData public

  record Decomposition (U L R O : RegionData) : Type ℓ where
    constructor decomposition
    field
      leftIn : (p : Cell) → support L p → support U p
      rightIn : (p : Cell) → support R p → support U p
      overlapLeft : (p : Cell) → support O p → support L p
      overlapRight : (p : Cell) → support O p → support R p
      overlapMember : (p : Cell) → support L p → support R p → support O p
      covered : (p : Cell) → support U p → support L p ⊎ support R p
  open Decomposition public

  data Assembly (k : ℕ) : RegionData → Type (ℓ-suc ℓ) where
    principal-cell : (U : RegionData) (p : Cell)
      (here : support U p)
      (classify : (q : Cell) → support U q → (q ≡ p) ⊎ proper q p)
      → rank p < k → Assembly k U
    split : {U L R O : RegionData}
      → Decomposition U L R O
      → Assembly k L → Assembly k R → Assembly k O → Assembly k U

  module Split (U L R O : RegionData) (d : Decomposition U L R O) where

    neither : (p : Cell) → (support L p → ⊥) → (support R p → ⊥)
      → support U p → ⊥
    neither p nl nr u with covered d p u
    ... | inl l = nl l
    ... | inr r = nr r

    module Target (X : Type ℓ) where

      module PB = Excision.Construction.Cover.Target
        Cell proper inclusive weaken reflexive rank
        (support U) (support L) (support R) (support O)
        (supportProp U) (supportProp L) (supportProp R) (supportProp O)
        (supportDown L) (supportDown R)
        (leftIn d) (rightIn d) (overlapLeft d) (overlapRight d)
        (overlapMember d) neither (supportDec L) (supportDec R) X
        using (cochainSquare9; cochainPullback9)

      abstract
        splitConstants9 : isEquiv (const9 (support L) {X = X})
          → isEquiv (const9 (support R) {X = X})
          → isEquiv (const9 (support O) {X = X})
          → isEquiv (const9 (support U) {X = X})
        splitConstants9 = glueConstants
          (res9 (leftIn d) {X = X}) (res9 (rightIn d) {X = X})
          (res9 (overlapLeft d) {X = X}) (res9 (overlapRight d) {X = X})
          PB.cochainSquare9 PB.cochainPullback9
          (const9 (support U)) (const9 (support L))
          (const9 (support R)) (const9 (support O))
          (λ x → refl) (λ x → refl)

  module Target (X : Type ℓ) where

    abstract
      constantEquiv9 : {U : RegionData} → Assembly 9 U
        → isEquiv (const9 (support U) {X = X})
      constantEquiv9 (principal-cell U p here classify bound) =
        Principal.Construction.Principal.Target.principal9
          Cell proper inclusive weaken reflexive rank properProp faceThenProper strict
          (support U) (supportProp U) (supportDown U) p here classify X bound
      constantEquiv9 (split {U} {L} {R} {O} d l r o) =
        Split.Target.splitConstants9 U L R O d X
          (constantEquiv9 l) (constantEquiv9 r) (constantEquiv9 o)
