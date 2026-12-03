{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.StaircaseSlantedDifferentialDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot

private
  K : Pointed₀ → ℕ → Type₀
  K X n = coHomRed n ℤ/2 X
  transport-differential : (X Y : Pointed₀) (D : (n : ℕ) → K X n → K Y (suc n))
    {i j : ℕ} (a : i ≡ j) (b : suc i ≡ suc j) (x : K X i) →
    D j (subst (K X) a x) ≡ subst (K Y) b (D i x)
  transport-differential X Y D {i} {j} a b x = sym (substCommSlice (K X) (λ n → K Y (suc n)) D a x)
    ∙ cong (λ p → subst (K Y) p (D i x)) (isSetℕ _ _ (cong suc a) b)

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (q : ℕ) where
  private module T = Layers.At F G f g using (module L)
  private module S = Slot.At F G f g using (slant; CF; CG; layer)
  private
    vstep = T.L.V.step
    module V (p n : ℕ) = Geo.Differential (vstep (suc (suc p)) 0 0) (vstep (suc p) 0 0) ℤ/2 n using (differential)
    module L (p n : ℕ) = Geo.Differential (f (suc p)) (f p) ℤ/2 n using (differential)
  module Along (y : S₊∙ q →∙ S.CG 1) where
    Commutes = (l p : ℕ) (x : K (S.layer (suc (suc p)) 0 0) (suc (l + q))) →
      S.slant p (suc (suc l)) q y .fst (V.differential p (suc (l + q)) .fst x)
        ≡ L.differential p (suc l) .fst (S.slant (suc p) (suc l) q y .fst x)
    abstract
      square : Commutes → (p k l : ℕ) (upper : k ≡ l + q) (lower : suc k ≡ suc (l + q))
        (x : K (S.layer (suc (suc p)) 0 0) (suc k)) →
        L.differential p (suc l) .fst
          (S.slant (suc p) (suc l) q y .fst (subst (K (S.layer (suc (suc p)) 0 0)) (cong suc upper) x))
          ≡ S.slant p (suc (suc l)) q y .fst
            (subst (K (S.layer (suc p) 0 0)) (cong suc lower) (V.differential p (suc k) .fst x))
      square commutes p k l upper lower x = sym (commutes l p shifted)
        ∙ cong (S.slant p (suc (suc l)) q y .fst)
          (transport-differential X Y differential (cong suc upper) (cong suc lower) x)
        where
        X Y : Pointed₀
        X = S.layer (suc (suc p)) 0 0
        Y = S.layer (suc p) 0 0
        shifted : K X (suc (l + q))
        shifted = subst (K X) (cong suc upper) x
        differential : (n : ℕ) → K X n → K Y (suc n)
        differential = λ n → V.differential p n .fst
