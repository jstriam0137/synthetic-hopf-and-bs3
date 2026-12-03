{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinCochainMissing where

-- A genuine nonincidence for the successive layers. The nullhomotopy is
-- defined on the whole attaching boundary of the larger cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty as E using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; delete)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
import HopfInvariantOne.Geometry.ColoredJoinBoundaryRecursion as R
import HopfInvariantOne.Geometry.ColoredJoinCochainNull as N
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as O
import HopfInvariantOne.Geometry.CofiberCounit as C

open import HopfInvariantOne.Geometry.ColoredJoinCochain
open import Cubical.Homotopy.Loopspace using (Ω)

Miss : ∀ ps s → Face ps s → Label ps (suc s) → Type₀
Miss ps s u l = (i : F.Fin (suc (suc s))) → u ≡ delete ps s i l .fst → ⊥
module Old (ps : Colors) (P : Type₀) (s : ℕ) (u v : Face ps s) (z : parameter ps s v) (p : P) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z)) where
  private
    q = coordinate ps s u Z φ
    module K = R.OldCoordinate ps P s Z q (v , z) p
    a = attachment ps s (v , z)
    f = into (pair s)
    g = step (skeleton ps) s
    e : on-layer q ≡ C.cofiber-extension∙ g (pt Z) (value q) (null q)
    e = ΣPathP (funExt (λ { (inl tt) → refl ; (inr x) → refl ; (push x j) → refl }) , refl)
  unselected : (u ≡ v → ⊥) → (b : boundary (pair (suc s))) → K.read-new b ≡ pt Z
  unselected neq b = K.collapse-last b ∙ cong (λ h → h .fst (O.One.last s .fst b))
    (cong (_∘∙ C.cofiber-map∙ f g (attach a) _ (square a)) (sym e) ∙ N.off-diagonal ps s u v z Z φ neq)

vanish : (ps : Colors) (s : ℕ) (u : Face ps s) (l : Label ps (suc s)) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z)) → Miss ps s u l →
  (b : boundary (pair (suc s))) → value (coordinate ps s u Z φ) (attach (attachment ps (suc s) l) b) ≡ pt Z
vanish (P ∷ ps) zero (S.inl u) (S.inl t , z) Z φ miss b = vanish ps zero u (t , z) Z φ (λ i e → miss i (cong S.inl e)) b
vanish (P ∷ ps) zero (S.inl u) (S.inr v , z , p) Z φ miss b = Old.unselected ps P 0 u v z p Z φ (λ e → miss F.zero (cong S.inl e)) b
vanish (P ∷ ps) zero (S.inr tt) (S.inl t , z) Z φ miss b = refl
vanish (P ∷ ps) zero (S.inr tt) (S.inr t , z , p) Z φ miss b = E.rec (miss (F.suc F.zero) refl)
vanish (P ∷ ps) (suc s) (S.inl u) (S.inl t , z) Z φ miss b = vanish ps (suc s) u (t , z) Z φ (λ i e → miss i (cong S.inl e)) b
vanish (P ∷ ps) (suc s) (S.inl u) (S.inr v , z , p) Z φ miss b =
  Old.unselected ps P (suc s) u v z p Z φ (λ e → miss F.zero (cong S.inl e)) b
vanish (P ∷ ps) (suc s) (S.inr u) (S.inl t , z) Z φ miss b = refl
vanish (P ∷ ps) (suc s) (S.inr u) (S.inr t , z , p) Z φ miss (inl d) = refl
vanish (P ∷ ps) (suc s) (S.inr u) (S.inr t , z , p) Z φ miss (inr (inl x)) = refl
vanish (P ∷ ps) (suc s) (S.inr u) (S.inr t , z , p) Z φ miss (inr (inr tt)) = refl
vanish (P ∷ ps) (suc s) (S.inr u) (S.inr t , z , p) Z φ miss (inr (push x k)) j =
  vanish ps s u (t , z) (Ω Z) (λ w → φ (w , p)) (λ i e → miss (F.suc i) (cong S.inr e)) x j k
vanish (P ∷ ps) (suc s) (S.inr u) (S.inr t , z , p) Z φ miss (push x k) = refl
