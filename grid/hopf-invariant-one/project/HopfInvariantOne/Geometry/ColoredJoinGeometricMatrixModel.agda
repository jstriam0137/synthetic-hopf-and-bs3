{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinGeometricMatrixModel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.ColoredCobarMatrixModel as Common
import HopfInvariantOne.Geometry.ColoredJoinHomogeneousSlotHomology as Geo
import HopfInvariantOne.Comparison.Homology as H

module At (B : Type₀) (b₀ : B) (A : Type₀) (wt : A → ℕ) (table : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m s t : ℕ) where
  private module Geom = Geo.At B b₀ A wt table V twice m s t using (module G; module Top; module Charts)
  module Top = Geom.Top using (module Geo; module L; module R)
  module G = Geom.G using (module Wt)
  Actual : AbGroup ℓ-zero
  Actual = Top.Geo.Source.C.Homology
  module Charts (a : AbGroupEquiv Top.L.M.O.S.S.A (G.Wt.Coeff s)) (b : AbGroupEquiv Top.L.M.O.U.S.A (G.Wt.Coeff (suc s)))
    (c : AbGroupEquiv Top.R.M.O.U.S.A (G.Wt.Coeff (suc (suc s)))) where
    private module E = Geom.Charts a b c using (module G₀; module Faces)
    module G₀ = E.G₀ using (module P; module Q)
    module Faces (p : G₀.P.Homogeneous) (q : G₀.Q.Homogeneous) where
      private
        module S = E.Faces p q using (complex; equivalence)
        module D = H.ShortComplex S.complex
        module C = Common.At A wt table V twice m s t using (Model; pack)
      model : C.Model Actual
      model = C.pack Actual S.complex (D.incoming .snd) (D.outgoing .snd) D.square-zero refl S.equivalence
