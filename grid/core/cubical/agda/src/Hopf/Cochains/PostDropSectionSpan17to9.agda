{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.PostDropSectionSpan17to9 where

-- Restrict a stage17 section, retain its first nine layers, and apply
-- a coefficient map.  The complete pullback cone and its markings are
-- mapped by two generic marked-span maps, so no large path-algebra proof
-- is rechecked after cochain types have been substituted.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Susp.Base using (Susp)
open import Hopf.Cochains.SectionPullback
import Hopf.Geometry.WallSections17 as Sections17
import Hopf.Geometry.WallSections9 as Sections9
import Hopf.Cochains.BoundedPost10 as Post
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.MarkedSuspension as Marked
import Hopf.Cochains.MarkedSpanMap as Maps
import Hopf.Foundations.OpaquePathComposition as Path
open import Hopf.Cochains.MarkedPathPost using (markedPathUnit)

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
      lower14; lower15; lower16; lower17; res17; res9)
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

    module PostDrop (U L R O : W.Region) (d : W.CoverData U L R O) where
      lbX : TX.Sec L → TX.Sec O
      lbX = C.res17 (W.overlapLeft d)
      rbX : TX.Sec R → TX.Sec O
      rbX = C.res17 (W.overlapRight d)
      lbY : TY.Sec L → TY.Sec O
      lbY = C.res9 (W.overlapLeft d)
      rbY : TY.Sec R → TY.Sec O
      rbY = C.res9 (W.overlapRight d)

      postU : TX.Sec U → TY.Sec U
      postU = after (W.holds U)
      postL : TX.Sec L → TY.Sec L
      postL = after (W.holds L)
      postR : TX.Sec R → TY.Sec R
      postR = after (W.holds R)
      postO : TX.Sec O → TY.Sec O
      postO = after (W.holds O)

      module MX = Marked.Marked lbX rbX
        using (Marks; reference; equator; constant; readMarks; meridianFunction)
      module MY = Marked.Marked lbY rbY
        using (Marks; reference; equator; constant; readMarks; meridianFunction; module Comparison)

      module Map = Maps.Construction
        (TX.Sec L) (TX.Sec R) (TX.Sec O) (TY.Sec L) (TY.Sec R) (TY.Sec O)
        lbX rbX lbY rbY postL postR postO (λ _ → refl) (λ _ → refl)
        using (mapCone; imageMarks; imageReads)
      open Map public using (mapCone; imageMarks; imageReads)

      strictMapCone : Pullback lbX rbX → Pullback lbY rbY
      strictMapCone cone = postL (fst cone) , postR (fst (snd cone)) , cong postO (snd (snd cone))

      readX : TX.Sec U → Pullback lbX rbX
      readX = pullbackMap {lb = lbX} {rb = rbX}
        (C.res17 (W.leftIn d)) (C.res17 (W.rightIn d)) (TX.coverSquare d)
      readY : TY.Sec U → Pullback lbY rbY
      readY = pullbackMap {lb = lbY} {rb = rbY}
        (C.res9 (W.leftIn d)) (C.res9 (W.rightIn d)) (TY.coverSquare d)
      readYEquiv : TY.Sec U ≃ Pullback lbY rbY
      readYEquiv = readY , TY.coverPullback d

      abstract
        strictSquare : (s : TX.Sec U) → strictMapCone (readX s) ≡ readY (postU s)
        strictSquare s = refl

        correction : (cone : Pullback lbX rbX) → mapCone cone ≡ strictMapCone cone
        correction cone i = postL (fst cone) , postR (fst (snd cone)) ,
          markedPathUnit (cong postO (snd (snd cone))) i

      postSquare : (s : TX.Sec U) → mapCone (readX s) ≡ readY (postU s)
      postSquare s = Path.concatenate (Pullback lbY rbY)
        (mapCone (readX s)) (strictMapCone (readX s)) (readY (postU s))
        (correction (readX s)) (strictSquare s)

