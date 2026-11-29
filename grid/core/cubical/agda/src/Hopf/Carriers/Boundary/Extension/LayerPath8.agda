{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Boundary.Extension.LayerPath8 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedCellOperators using (Operators)
import Hopf.Cochains.BoundedCochains as Cochains

module Construction {ℓ : Level} (Cell : Type ℓ) (pr le : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → pr p q → le p q) (rank : Cell → ℕ) where
  module S = Cochains.Construction Cell pr le weaken rank

  module At (X A : Type ℓ) (point : X → A) (U : S.Region) where
    Low = NormalizedMap point (S.const7 U {X = X})
    Full = NormalizedMap point (S.const8 U {X = X})
    trim : Full → Low
    trim (f , h) = (λ s → S.lower8 (f s)) , (λ x i → S.lower8 (h x i))
    Site : Low → (p : Cell) → S.Certificate U p → Type ℓ
    Site low p u = Operators point (S.const7 (S.Below p) {X = X})
      (postcomposeNormalized point (S.const7 U {X = X})
        (S.res7 {U = S.Below p} {V = U} (S.includeFaces u) {X = X}) low)
    site : (m : Full) (p : Cell) (r : rank p ≡ 7) (u : S.Certificate U p) → Site (trim m) p u
    site (f , h) p r u = (λ s → S.layer8 (f s) p r u) , (λ x i → S.layer8 (h x i) p r u)
    join : (low : Low) → ((p : Cell) → rank p ≡ 7 → (u : S.Certificate U p) → Site low p u) → Full
    join low cells =
      (λ s → S.cochain8 (fst low s) (λ p r u → fst (cells p r u) s)) ,
      (λ x i → S.cochain8 (snd low x i) (λ p r u → snd (cells p r u) x i))
    layerPath : (m n : Full) (low : trim m ≡ trim n)
      (cells : (p : Cell) (r : rank p ≡ 7) (u : S.Certificate U p) →
        PathP (λ i → Site (low i) p u) (site m p r u) (site n p r u)) → m ≡ n
    layerPath m n low cells i = join (low i) (λ p r u → cells p r u i)
