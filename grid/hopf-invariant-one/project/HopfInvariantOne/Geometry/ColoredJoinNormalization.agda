{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; idGroupEquiv)
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
import HopfInvariantOne.Algebra.ColoredCobarNormalMatrixModel as Normalized
import HopfInvariantOne.Algebra.ColoredCobarMatrixModel as Common
import HopfInvariantOne.Geometry.ColoredJoinGeometricMatrixModel as Geo

module At (B : Type₀) (b₀ : B) (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  module N = Normalized.At A weight combine preserves V twice using (Assoc)
  module Window (assoc : N.Assoc) (m s t : ℕ) where
    module Algebra = Normalized.At.Window A weight combine preserves V twice assoc m s t using (Normal; model)
    module Geometry = Geo.At B b₀ A weight combine V twice m s t using (Actual; module G; module Top; module Charts)
    module Top = Geometry.Top
    module G = Geometry.G
    private module M = Common.At A weight combine V twice m s t using (compare)
    module Charts (a : AbGroupEquiv Top.L.M.O.S.S.A (G.Wt.Coeff s)) (b : AbGroupEquiv Top.L.M.O.U.S.A (G.Wt.Coeff (suc s)))
      (c : AbGroupEquiv Top.R.M.O.U.S.A (G.Wt.Coeff (suc (suc s)))) where
      module Geom = Geometry.Charts a b c using (module G₀; module Faces)
      module G₀ = Geom.G₀
      module Faces (p : G₀.P.Homogeneous) (q : G₀.Q.Homogeneous) where
        equivalence : AbGroupEquiv Geometry.Actual Algebra.Normal
        equivalence = M.compare Geometry.Actual Algebra.Normal (Geom.Faces.model p q) Algebra.model
