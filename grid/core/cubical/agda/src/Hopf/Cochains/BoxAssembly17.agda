{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.BoxAssembly17 where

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
open import Hopf.Cochains.OpaquePullbackConstants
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
    using (Region; Cochain17; const17; res17; res-constant17)
  open C
  module Cert = Certificates.Construction Cell inclusive reflexive using (DownwardClosed)
  module Exc = Excision.Construction Cell proper inclusive weaken reflexive rank using (module Cover)
  module PrincipalCell = Principal.Construction Cell proper inclusive weaken
    reflexive rank properProp faceThenProper strict using (module Principal)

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

    module Square = Exc.Cover
      (support U) (support L) (support R) (support O)
      (supportProp U) (supportProp L) (supportProp R) (supportProp O)
      (supportDown L) (supportDown R)
      (leftIn d) (rightIn d) (overlapLeft d) (overlapRight d)
      (overlapMember d) neither (supportDec L) (supportDec R) using (module Target)

    module Target (X : Type ℓ) where

      module PB = Square.Target X using (cochainSquare17; cochainPullback17)

      abstract
        splitConstants17 : isEquiv (const17 (support L) {X = X})
          → isEquiv (const17 (support R) {X = X})
          → isEquiv (const17 (support O) {X = X})
          → isEquiv (const17 (support U) {X = X})
        splitConstants17 leftGood rightGood overlapGood = glueConstants
          {A = Cochain17 (support U) X} {L = Cochain17 (support L) X}
          {R = Cochain17 (support R) X} {B = Cochain17 (support O) X} {X = X}
          (res17 {U = support L} {V = support U} (leftIn d) {X = X}) (res17 {U = support R} {V = support U} (rightIn d) {X = X})
          (res17 {U = support O} {V = support L} (overlapLeft d) {X = X}) (res17 {U = support O} {V = support R} (overlapRight d) {X = X})
          PB.cochainSquare17 PB.cochainPullback17
          (const17 (support U)) (const17 (support L))
          (const17 (support R)) (const17 (support O))
          (res-constant17 {X = X} {U = support L} {V = support U} (leftIn d)) (res-constant17 {X = X} {U = support O} {V = support R} (overlapRight d))
          leftGood rightGood overlapGood

  module Target (X : Type ℓ) where

    abstract
      constantEquiv17 : {U : RegionData} → Assembly 17 U
        → isEquiv (const17 (support U) {X = X})
      constantEquiv17 (principal-cell U p here classify bound) =
        PrincipalCell.Principal.Target.principal17
          (support U) (supportProp U) (supportDown U) p here classify X bound
      constantEquiv17 (split {U} {L} {R} {O} d l r o) =
        Split.Target.splitConstants17 U L R O d X
          (constantEquiv17 l) (constantEquiv17 r) (constantEquiv17 o)
