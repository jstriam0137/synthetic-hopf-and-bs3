{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackSquares where

-- A marking for the composite character transfers through each
-- Steenrod square. This also covers zero characters and constant maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import PointwiseAdem using (E)
open import EMTrackTest using (module At)
open import AdamsTerms using (H)
open IsGroupHom
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Data.Nat using (+-comm)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙; SqRed⁺Hom)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
open import SuspendedProjectiveClass using (K)
import EMTrackMark as Marks
import SqFreeLoops

module On (k i : ℕ) (X : Pointed₀) where
  module A = Marks.Over k X
  module B = Marks.Over (k + i) X
  n = suc k

  map : A.U → B.U
  map t x = Sq⁺ (suc n) i (t x)
  lift-track : {a b : A.U} → A.D.On.Track X a b → B.D.On.Track X (map a) (map b)
  lift-track h x = cong (Sq⁺ (suc n) i) (h x)

  abstract
    reads : (t : typ X → E n) → B.D.class X (λ x → Sq⁺ n i (t x)) ≡ SqRed⁺ n i (A.D.class X t)
    reads t = T.rec (squash₂ (B.D.class X (λ x → Sq⁺ n i (t x))) (SqRed⁺ n i (A.D.class X t))) go
      (inhabited (isConnectedPath 1 (isConnectedSubtr 2 k
        (subst (λ j → isConnected j (E n)) (+-comm 2 k) (isConnectedEM {G' = ℤ/2} n)))
        (t (pt X)) (pt (K n))))
      where
      go : (a : t (pt X) ≡ pt (K n)) → B.D.class X (λ x → Sq⁺ n i (t x)) ≡ SqRed⁺ n i (A.D.class X t)
      go a = B.D.pointed X (Sq⁺∙ n i ∘∙ (t , a)) ∙ cong (SqRed⁺ n i) (sym (A.D.pointed X (t , a)))

    measured : {a b : A.U} (p q : A.D.On.Track X a b) →
      B.D.On.difference X (lift-track p) (lift-track q) ≡ SqRed⁺ n i (A.D.On.difference X p q)
    measured p q = cong (B.D.class X) (funExt λ x → SqFreeLoops.At.tracks n i (p x) (q x))
      ∙ reads (λ x → A.D.δ (p x) (q x))

  module Along (ψ : AbGroupHom (H X (n + i)) Scalars) where
    pull = compGroupHom (SqRed⁺Hom {A = X} n i) ψ
    module L = A.AtTest pull
    module R = B.AtTest ψ
    abstract
      transfer : {a b : A.U} → L.Mark a b → R.Mark (map a) (map b)
      transfer {a} {b} m = R.Pair.project (map a) (map b) m lift-track
        (λ p q → cong (fst ψ) (measured p q))

      zero : {a : A.U} → L.Null a → R.Null (map a)
      zero m = R.connect (transfer m) (R.fixed λ _ → Sq⁺-zero (suc n) i)
