{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.ConstantCoefficientExtensionSpaces17 where

-- Combine the complete constant comparison and dependent room
-- constructor before a concrete finite cell type is substituted.
open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Geometry.GridWallRegions as Regions
import Hopf.Geometry.WallSections17 as Sections
import Hopf.Cochains.ConstantRestrictionEquiv17 as Constants
import Hopf.Cochains.CoefficientExtensionSpaceConstruction17 as Rooms

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where
  module C = Core.Construction Cell proper inclusive weaken rank using (const17)
  module W = Regions.Construction Cell inclusive
  module S = Sections.Construction Cell proper inclusive weaken reflexive rank using (module Target)
  module K = Constants.Construction Cell proper inclusive weaken rank using (coefficient)
  module R = Rooms.Construction Cell proper inclusive weaken reflexive rank using (module Coefficients)

  module Target (X : Type ℓ) (ambient : W.Region) where
    module T = S.Target.Coefficients X ambient X (C.const17 (W.holds ambient)) using (CoefficientRoom)
    module Make = R.Coefficients X ambient X (C.const17 (W.holds ambient)) using (make)
    abstract
      fromSolid : (b : W.Region) (j : W.Inclusion b ambient) →
        isEquiv (C.const17 (W.holds b) {X = X}) → T.CoefficientRoom b
      fromSolid b j good = Make.make b j (K.coefficient X (W.holds b) (W.holds ambient) j good)
