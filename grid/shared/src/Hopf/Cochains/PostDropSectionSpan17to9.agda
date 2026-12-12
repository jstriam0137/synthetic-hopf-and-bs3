{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.PostDropSectionSpan17to9 where

-- Retain a stage17 section's first nine layers and apply a coefficient map.
-- These are the section types and map consumed by MixedSectionSpan17to9;
-- that module constructs the required marked span and its naturality.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Geometry.WallSections17 as Sections17
import Hopf.Geometry.WallSections9 as Sections9
import Hopf.Cochains.BoundedPost10 as Post
import Hopf.Cochains.BoundedCochains as Core

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module S17 = Sections17.Construction Cell proper inclusive weaken reflexive rank
    using (module W; module Target)
  module S9 = Sections9.Construction Cell proper inclusive weaken reflexive rank
    using (module Target)
  module C = Core.Construction Cell proper inclusive weaken rank
    using (Cochain17; Cochain9; lower10; lower11; lower12; lower13;
      lower14; lower15; lower16; lower17)
  module W = S17.W
  module F = Post.Construction Cell proper inclusive weaken rank
    using (post9)

  drop9 : {U : Cell → Type ℓ} {X : Type ℓ} → C.Cochain17 U X → C.Cochain9 U X
  drop9 s = C.lower10 (C.lower11 (C.lower12 (C.lower13
    (C.lower14 (C.lower15 (C.lower16 (C.lower17 s)))))))

  module Coefficients (X Y : Type ℓ) (h : X → Y) where
    module TX = S17.Target X using (Sec; coverSquare; coverPullback)
    module TY = S9.Target Y using (Sec; coverSquare; coverPullback)

    after : (U : Cell → Type ℓ) → C.Cochain17 U X → C.Cochain9 U Y
    after U s = F.post9 U h (drop9 s)
