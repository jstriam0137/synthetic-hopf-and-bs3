{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.MixedReferenceSpan17to9 where

-- The entire reference cone commutes with mixed restriction and a
-- coefficient comparison.  Ambient cochains remain neutral here.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Cochains.SectionPullback
open import Hopf.Foundations.MapSquarePasting using (pasteEndpoint)
import Hopf.Foundations.OpaquePathComposition as Path
import Hopf.Geometry.GridWallRegions as Regions
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedPost10 as Post
import Hopf.Cochains.MixedSectionSpan17to9 as Spans

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where
  module W = Regions.Construction Cell inclusive
  module C = Core.Construction Cell proper inclusive weaken rank
    using (Cochain17; Cochain9; res17; res9; res-compose17)
  module F = Post.Construction Cell proper inclusive weaken rank using (post9)
  module Base = Spans.Construction Cell proper inclusive weaken reflexive rank
    using (drop9; module Coefficients)

  module Coefficients (X Y : Type ℓ) (h : X → Y) where
    module B = Base.Coefficients X Y h using (after; module Span)

    module Span (U L R O V M N P : W.Region)
      (old : W.CoverData U L R O) (new : W.CoverData V M N P)
      (uv : W.Inclusion V U) (lm : W.Inclusion M L)
      (rn : W.Inclusion N R) (op : W.Inclusion P O) where
      module S = B.Span U L R O V M N P old new uv lm rn op
        using (restrictU; mapCone; readX; readY; restrictionSquare;
          readYEquiv; imageMarks; imageReads; module MX; module MY;
          module Restrict; module Finish)

      module References (A D : W.Region)
        (into : W.Inclusion D A) (ua : W.Inclusion U A) (vd : W.Inclusion V D) where

        source : C.Cochain17 (W.holds A) X →
          Pullback S.Restrict.lb S.Restrict.rb
        source s = S.readX
          (C.res17 {U = W.holds U} {V = W.holds A} ua {X = X} s)
        target : C.Cochain9 (W.holds D) Y →
          Pullback S.Finish.lbY S.Finish.rbY
        target s = S.readY
          (C.res9 {U = W.holds V} {V = W.holds D} vd {X = Y} s)
        observe : C.Cochain17 (W.holds A) X → C.Cochain9 (W.holds D) Y
        observe s = B.after (W.holds D)
          (C.res17 {U = W.holds D} {V = W.holds A} into {X = X} s)

        abstract
          sectionNatural : (s : C.Cochain17 (W.holds A) X) →
            S.restrictU (C.res17 {U = W.holds U} {V = W.holds A} ua {X = X} s)
            ≡ C.res9 {U = W.holds V} {V = W.holds D} vd {X = Y} (observe s)
          sectionNatural s i = F.post9 (W.holds V) h
            (C.res9 {U = W.holds V} {V = W.holds A}
              (W.inclusion-prop V A
                (λ p v → ua p (uv p v)) (λ p v → into p (vd p v)) i)
              {X = X} (Base.drop9 s))

        -- Keep the already typed paste result inferred; a redundant endpoint
        -- annotation otherwise expands the full cochain restriction packages.
        referenceNatural = λ (s : C.Cochain17 (W.holds A) X) → pasteEndpoint {ℓA = ℓ} {ℓB = ℓ} {ℓC = ℓ}
          {A = C.Cochain17 (W.holds U) X}
          {B = C.Cochain9 (W.holds V) Y}
          {C = Pullback S.Finish.lbY S.Finish.rbY}
          S.restrictU (S.mapCone ∘ S.readX) S.readY S.restrictionSquare
          (C.res17 {U = W.holds U} {V = W.holds A} ua {X = X} s)
          (C.res9 {U = W.holds V} {V = W.holds D} vd {X = Y} (observe s))
          (sectionNatural s)

        referencePath = λ (s : C.Cochain17 (W.holds A) X)
          (t : C.Cochain9 (W.holds D) Y) (p : observe s ≡ t) → pasteEndpoint {ℓA = ℓ} {ℓB = ℓ} {ℓC = ℓ}
          {A = C.Cochain17 (W.holds A) X}
          {B = C.Cochain9 (W.holds D) Y}
          {C = Pullback S.Finish.lbY S.Finish.rbY}
          observe (S.mapCone ∘ source) target referenceNatural s t p
