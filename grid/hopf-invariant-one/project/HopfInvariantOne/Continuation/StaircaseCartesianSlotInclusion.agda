{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-zero)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom∙)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Continuation.CartesianStaircaseCellChart as Cart
import HopfInvariantOne.Continuation.SphericalSlantHom as Slant

advance : ℕ → ℕ → ℕ
advance zero i = i
advance (suc p) i = advance p (suc i)

advance-add : (p i : ℕ) → advance p i ≡ i + p
advance-add zero i = sym (+-zero i)
advance-add (suc p) i = advance-add p (suc i) ∙ sym (+-suc i p)

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  private module L = Layers.At F G f g using (module L)
  CF CG : ℕ → Pointed₀
  CF n = cofib∙ (f n .fst)
  CG n = cofib∙ (g n .fst)
  layer : ℕ → ℕ → ℕ → Pointed₀
  layer n i j = cofib∙ (L.L.V.step n i j .fst)

  cell : (i j : ℕ) → CF i ⋀∙ CG j →∙ L.L.V.Cell i j
  cell i j = C.vertex ∘∙ ≃∙map (invEquiv∙ C.X.equivalence)
    where module C = Cart.At (f i) (g j)

  wedge : (p r i j : ℕ) → CF (advance p i) ⋀∙ CG (r + j) →∙ L.L.L.WedgeLayers (p + r) i j
  wedge zero zero i j = cell i j
  wedge zero (suc r) i j = (inl , refl) ∘∙ cell i (suc (r + j))
  wedge (suc p) r i j = (inr , sym (push tt)) ∘∙ wedge p r (suc i) j

  raw : (p r i j : ℕ) → CF (advance p i) ⋀∙ CG (r + j) →∙ layer (p + r) i j
  raw p r i j = ≃∙map (invEquiv∙ (L.L.L.equivalence (p + r) i j)) ∘∙ wedge p r i j

  include : (p r : ℕ) → CF p ⋀∙ CG r →∙ layer (p + r) 0 0
  include p r = subst2 (λ i j → CF i ⋀∙ CG j →∙ layer (p + r) 0 0)
    (advance-add p 0) (+-zero r) (raw p r 0 0)

  one : (p : ℕ) → CF p ⋀∙ CG 1 →∙ layer (suc p) 0 0
  one p = subst (λ n → CF p ⋀∙ CG 1 →∙ layer n 0 0)
    (+-suc p 0 ∙ cong suc (+-zero p)) (include p 1)

  slant : (p d q : ℕ) (v : S₊∙ q →∙ CG 1) →
    AbGroupHom (coHomRedGr (d + q) ℤ/2 (layer (suc p) 0 0)) (coHomRedGr d ℤ/2 (CF p))
  slant p d q v = compGroupHom (coHomHom∙ (d + q) (one p)) (Slant.At.along (CF p) d q v)
