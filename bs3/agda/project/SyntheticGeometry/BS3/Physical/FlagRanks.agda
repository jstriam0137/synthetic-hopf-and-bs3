{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.FlagRanks where
open import Cubical.Foundations.Prelude
import SyntheticGeometry.Cellular.FlagPresentation as F

data Rank : Type where
  corner middle face : Rank

rank-vertex : {ℓ : Level} (P : F.Presentation ℓ) → F.Presentation.Triangle P → Rank → F.Presentation.Vertex P
rank-vertex P t corner = F.Presentation.source P (F.Presentation.first P t)
rank-vertex P t middle = F.Presentation.target P (F.Presentation.first P t)
rank-vertex P t face = F.Presentation.target P (F.Presentation.last P t)
