{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LayerSubstitution where

-- A polynomial change of generators on a finite free Steenrod
-- layer acts on every strand by substituting the same columns.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤SumLeft; ≤-refl; ≤-+ˡ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
open import SteenrodChains
open import SteenrodBasisCoverage
open import AdamsContraction using (module Maps)
open import AdamsTerms using (H; module At)
open import FreeSteenrodLayer using (module Layer)
open import SteenrodShift using (module On; pull)

module Along (b : ℕ) (P Q : Profile) (r : Rows)
  (q : Layer.L Q b →∙ Layer.L P b)
  (graded : (i : ℕ) → i < count P → True (all (good Q (shift P i)) (r i))) where
  private module A = Layer P b using (module C; L; fundamental; strand)
  private module B = Layer Q b using (module C; L; expression; strand)
  private module V = At B.L using (module R; project; retract)
  private base = suc b

  map : (u : ℕ) → AbGroupHom (H A.L (base + u)) (H B.L (base + u))
  map u = coHomHom∙ _ q

  module Rule (law : (i : ℕ) (a : i < count P) →
         fst (map (shift P i)) (A.fundamental i) ≡ B.expression (shift P i) (r i)) where
    abstract
      realizes : (u : ℕ) → Maps.Realizes (A.strand u) (B.strand u) r (map u)
      realizes u (i # w) (a , p) =
        sym (V.retract _ _) ∙ cong (fst (V.project (b + u)))
          (W.word m w ok (A.fundamental i) (base + u) path ≤-refl _ (A.C.actual u (i # w) p)
          ∙ cong (V.R.Words.evaluate w)
              (cong (fst (V.R.embed m)) (law i a)
                ∙ B.C.homogeneous (shift P i) (r i) (graded i a))
          ∙ sym (B.C.Full.action 16 w (r i)))
          ∙ B.C.projected u (column r (i # w))
        where
        m : ℕ
        m = base + shift P i
        ok : m ≤ base + u
        ok = ≤-+ˡ (subst (shift P i ≤_) p ≤SumLeft)
        module W = On {0} {base + u} {A.L} {B.L} (pull q (base + u))
        path : HopfInvariantOne.Geometry.ReducedSquaresIntoTotal.output m w ≡ base + u
        path = Stable.output-degree m w ∙ sym (+-assoc base (shift P i) (degree w))
             ∙ cong (base +_) p
