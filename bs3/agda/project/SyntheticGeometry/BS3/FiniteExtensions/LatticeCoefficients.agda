{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.LatticeCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; fromNatℤ; negsuc)
open import Cubical.Data.Nat.Literals
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·)
open import Cubical.Algebra.AbGroup.Base
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C

Pair Triple Four : Group₀
Pair = DirProd ℤGroup ℤGroup
Triple = DirProd ℤGroup Pair
Four = DirProd Triple ℤGroup

module Evaluate {ℓ : Level} (A : AbGroup ℓ) where
  private
    G = AbGroup→Group A
    module G = C.Operations G
    module A = AbGroupStr (A .snd)
  integer : A .fst → GroupHom ℤGroup G
  integer a = (λ z → z ℤ[ G ]· a) , makeIsGroupHom (distrℤ· G a)

  combine : {ℓV ℓW : Level} {V : Group ℓV} {W : Group ℓW}
    → GroupHom V G → GroupHom W G → GroupHom (DirProd V W) G
  combine f g .fst (v , w) = G._·_ (f .fst v) (g .fst w)
  combine f g .snd = makeIsGroupHom λ (v , w) (v' , w') →
    cong₂ G._·_ (IsGroupHom.pres· (f .snd) v v') (IsGroupHom.pres· (g .snd) w w')
    ∙ sym (G.·Assoc (f .fst v) (f .fst v') (G._·_ (g .fst w) (g .fst w')))
    ∙ cong (G._·_ (f .fst v)) (G.·Assoc (f .fst v') (g .fst w) (g .fst w'))
    ∙ cong (λ t → G._·_ (f .fst v) (G._·_ t (g .fst w'))) (A.+Comm (f .fst v') (g .fst w))
    ∙ cong (G._·_ (f .fst v)) (sym (G.·Assoc (g .fst w) (f .fst v') (g .fst w')))
    ∙ G.·Assoc (f .fst v) (g .fst w) (G._·_ (f .fst v') (g .fst w'))

  pair : A .fst → A .fst → GroupHom Pair G
  pair s t = combine (integer s) (integer t)
  triple : A .fst → A .fst → A .fst → GroupHom Triple G
  triple d e f = combine (integer d) (pair e f)
  four : A .fst → A .fst → A .fst → A .fst → GroupHom Four G
  four d e f v = combine (triple d e f) (integer v)

  twice-first : (s t : A .fst) → pair s t .fst (2 , 0) ≡ G._·_ s s
  twice-first s t = G.·IdR _ ∙ cong (G._·_ s) (G.·IdR s)
  twice-second : (s t : A .fst) → pair s t .fst (0 , 2) ≡ G._·_ t t
  twice-second s t = G.·IdL _ ∙ cong (G._·_ t) (G.·IdR t)

  first : (s t : A .fst) → pair s t .fst (1 , 0) ≡ s
  first s t = G.·IdR _ ∙ G.·IdR s
  second : (s t : A .fst) → pair s t .fst (0 , 1) ≡ t
  second s t = G.·IdL _ ∙ G.·IdR t

  triple-first : (d e f : A .fst) → triple d e f .fst (1 , 0 , 0) ≡ d
  triple-first d e f = cong₂ G._·_ (G.·IdR d) (G.·IdL G.1g) ∙ G.·IdR d
  triple-second : (d e f : A .fst) → triple d e f .fst (0 , 1 , 0) ≡ e
  triple-second d e f = G.·IdL _ ∙ first e f
  triple-third : (d e f : A .fst) → triple d e f .fst (0 , 0 , 1) ≡ f
  triple-third d e f = G.·IdL _ ∙ second e f

  four-first : (d e f v : A .fst) → four d e f v .fst ((1 , 0 , 0) , 0) ≡ d
  four-first d e f v = G.·IdR _ ∙ triple-first d e f
  four-second : (d e f v : A .fst) → four d e f v .fst ((0 , 1 , 0) , 0) ≡ e
  four-second d e f v = G.·IdR _ ∙ triple-second d e f
  four-third : (d e f v : A .fst) → four d e f v .fst ((0 , 0 , 1) , 0) ≡ f
  four-third d e f v = G.·IdR _ ∙ triple-third d e f
  four-half : (d e f v : A .fst) → G._·_ v v ≡ e
    → four d e f v .fst ((0 , 1 , 0) , negsuc 1) ≡ G.1g
  four-half d e f v half = cong₂ G._·_ (triple-second d e f ∙ sym half)
    (sym (G.invDistr v v)) ∙ G.·InvR (G._·_ v v)
