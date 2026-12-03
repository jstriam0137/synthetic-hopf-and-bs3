{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryWindowRow where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ColoredCobarNormalEvaluation as Eval
import HopfInvariantOne.Algebra.ColoredCobarNormalRows as Rows
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable as Table
import HopfInvariantOne.Algebra.PrimitiveBinaryWeightCut as Cut
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarBarFaces as Faces

module At (n : ℕ) (ks : Vec.Vec ℕ n) (w : ℕ → Bool) (m k : ℕ) (d : ℕ → Bool) (exact : ∀ r → d (suc r) ≡ (r ≡ᵇ k)) (e : k < m) where
  private
    module C = Cut.At n ks w using (cut)
    module F = Faces.At n using (twice)
    module T = Table.At n using (A; table; homogeneous)
    wt : T.A → ℕ
    wt a = Table.weight ks (a .fst)
  pos = Rows.present e
  module E = Eval.At T.A wt T.table (T.homogeneous ks) AC.Scalars F.twice m k d w exact pos using (module B; module F; module With)
  private
    gate : ∀ b x → E.B.K.W.W.gate b x ≡ E.F.gate b x
    gate false x = refl
    gate true x = refl
  module U = E.With (C.cut k) (λ x ts → gate (w (E.B.K.W.W.wt ts)) (x ts)) using (evaluation)
  ev = U.evaluation
