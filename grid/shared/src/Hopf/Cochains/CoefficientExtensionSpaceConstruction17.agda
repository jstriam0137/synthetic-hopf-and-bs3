{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.CoefficientExtensionSpaceConstruction17 where

-- Build the dependent room/proof pair before substituting concrete
-- constant cochains for the reference map.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Geometry.GridWallRegions as Regions
import Hopf.Geometry.WallSections17 as Sections

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where
  module C = Core.Construction Cell proper inclusive weaken rank
    using (Cochain17; res17)
  module W = Regions.Construction Cell inclusive
  module S = Sections.Construction Cell proper inclusive weaken reflexive rank
    using (module Target)

  module Coefficients (X : Type ℓ) (ambient : W.Region) (P : Type ℓ)
    (rho : P → C.Cochain17 (W.holds ambient) X) where
    module T = S.Target X using (module Coefficients)
    module K = T.Coefficients ambient P rho using (CoefficientRoom)

    abstract
      make : (b : W.Region) (j : W.Inclusion b ambient) →
        isEquiv (C.res17 {U = W.holds b} {V = W.holds ambient} j {X = X} ∘ rho) →
        K.CoefficientRoom b
      make b j good = j , good
