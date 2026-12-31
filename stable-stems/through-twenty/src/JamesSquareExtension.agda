{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesSquareExtension where

-- A pointed map from a sphere extends over the second James stage
-- as soon as the composite with the Whitehead square is zero. One
-- may correct the base path after extending the unpointed map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; join→Sphere)
open import Cubical.HITs.Join using (join)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import LoopCorrection using (module Point)
import StemSeven.RimRunSquare as Rim
open ST using (∣_∣₂)

module At (k : ℕ) {Y : Pointed₀} (w : S₊∙ (suc (suc k)) →∙ Y) where
  module R = Rim.At k
  module M = R.M
  private
    n = suc k
    module With (q : w ∘∙ R.W.w ≡ const∙ _ _) where
      cone : (x : join (S₊ n) (S₊ n)) → fst w (fold⋁ (M.J₂.W x)) ≡ pt Y
      cone x = cong (fst w) (R.fold-to-pre x
        ∙ cong (fst R.attaching) (sym (Iso.ret (IsoSphereJoin n n) x)))
        ∙ cong (λ z → fst z (join→Sphere n n x)) q

      out : typ M.stage → typ Y
      out (P.inl _) = pt Y
      out (P.inr x) = fst w x
      out (P.push x i) = cone x (~ i)

      module U = Point M.bottom w out refl

  abstract
    extend : ∣ w ∘∙ R.W.w ∣₂ ≡ 1π' M.s → T.∥ Σ[ t ∈ (M.stage →∙ Y) ] t ∘∙ M.bottom ≡ w ∥₁
    extend e = T.map (λ q → With.U.map q , With.U.agree q) (Iso.fun ST.PathIdTrunc₀Iso e)
