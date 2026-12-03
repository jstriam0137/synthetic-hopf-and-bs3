{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinWeightedSlots where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.List.Base using (List)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
import HopfInvariantOne.Algebra.ColoredCobarSlotWeights as W
import HopfInvariantOne.Algebra.FiniteCochainCoordinates as Coordinates
import HopfInvariantOne.Geometry.ColoredJoinSlotDifferential as Matrix
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord
import HopfInvariantOne.Geometry.ColoredJoinFiniteFaceMatrix as Sum
import HopfInvariantOne.Geometry.ColoredJoinSubsetHomology as H

module At (B : Type₀) (b₀ : B) (m t : ℕ) (A : Type₀) (weight : A → ℕ)
  (combine : A → A → List A) (Vg : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (Vg .snd) x x ≡ AbGroupStr.0g (Vg .snd)) where
  module Wt = W.At A weight Vg t
  module Step (s : ℕ) where
    module M = Matrix.At B b₀ m s t A combine Vg twice using (module O; module I; module Coefficients)
    matrix : Wt.Rows m s .fst → Wt.Rows m (suc s) .fst
    matrix f p w = M.I.S.sumFin (suc (suc s)) (λ i → M.I.face i (Wt.extend (f (Ord.drop-vertex p i))) (w .fst))
    module With (e : AbGroupEquiv M.O.S.S.A (Wt.Coeff s)) (next : AbGroupEquiv M.O.U.S.A (Wt.Coeff (suc s))) where
      coordinates = compGroupEquiv M.O.S.coordinates (Wt.on-rows {m = m} {k = s} e)
      upper = compGroupEquiv M.O.U.coordinates (Wt.on-rows {m = m} {k = suc s} next)
      read = compGroupHom (GroupEquiv→GroupHom e) (Wt.extension s)
      high = compGroupHom (GroupEquiv→GroupHom next) (Wt.extension (suc s))
      Face = (i : F.Fin (suc (suc s))) (x : M.O.S.S.A .fst) → ∀ us
        → high .fst (coHomFun t (M.O.U.S.J.P.A.face i) x) us ≡ M.I.face i (read .fst x) us
      Homogeneous = (i : F.Fin (suc (suc s))) (x : M.O.S.S.A .fst) (w : Wt.Index (suc s))
        → next .fst .fst (coHomFun t (M.O.U.S.J.P.A.face i) x) w ≡ M.I.face i (read .fst x) (w .fst)
      module FromHomogeneous (face : Homogeneous) where
        private
          point : ∀ w → AbGroupHom M.O.U.S.A Vg
          point w .fst u = next .fst .fst u w
          point w .snd = makeIsGroupHom (λ a b → funExt⁻ (IsGroupHom.pres· (next .snd) a b) w)
          total : ∀ w n (f : F.Fin n → M.O.U.S.A .fst) → point w .fst (Sum.Sum.total M.O.U.S.A n f) ≡ M.I.S.sumFin n (λ i → point w .fst (f i))
          total w zero f = IsGroupHom.pres1 (point w .snd)
          total w (suc n) f = IsGroupHom.pres· (point w .snd) (f F.zero) (Sum.Sum.total M.O.U.S.A n (λ i → f (F.suc i)))
            ∙ cong (AbGroupStr._+_ (Vg .snd) (point w .fst (f F.zero))) (total w n (λ i → f (F.suc i)))
        reads : ∀ x → upper .fst .fst (M.O.G.differential .fst x) ≡ matrix (coordinates .fst .fst x)
        reads x = funExt (λ p → funExt (λ w → cong (point w .fst) (M.O.formula x p)
          ∙ total w (suc (suc s)) (λ i → coHomFun t (M.O.U.S.J.P.A.face i) (M.O.S.coordinates .fst .fst x (Ord.drop-vertex p i)))
          ∙ M.I.S.sum-cong (suc (suc s)) _ _ (λ i → face i (M.O.S.coordinates .fst .fst x (Ord.drop-vertex p i)) w)))
      module From (face : Face) where
        module C = M.Coefficients read high face
        reads : ∀ x → upper .fst .fst (M.O.G.differential .fst x) ≡ matrix (coordinates .fst .fst x)
        reads x = funExt (λ p → funExt (λ w → sym (Wt.extends (upper .fst .fst (M.O.G.differential .fst x) p) w)
          ∙ C.coefficient-matrix x p (w .fst)))

  module Window (s : ℕ) where
    module L = Step s
    module R = Step (suc s)
    module Geo = H.At B b₀ m s t using (module Source)
    module Charts (a : AbGroupEquiv L.M.O.S.S.A (Wt.Coeff s)) (b : AbGroupEquiv L.M.O.U.S.A (Wt.Coeff (suc s)))
      (c : AbGroupEquiv R.M.O.U.S.A (Wt.Coeff (suc (suc s)))) where
      module P = L.With a b
      module Q = R.With b c
      module Faces (p : P.Face) (q : Q.Face) where
        module Comparison = Coordinates.At Geo.Source.complex (Wt.Rows m s) (Wt.Rows m (suc s)) (Wt.Rows m (suc (suc s)))
          P.coordinates Q.coordinates Q.upper L.matrix R.matrix (P.From.reads p) (Q.From.reads q)
          using (complex; equivalence; on-class; module After)
        open Comparison public
