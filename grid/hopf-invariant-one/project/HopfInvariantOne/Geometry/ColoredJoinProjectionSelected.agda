{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinProjectionSelected where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
import HopfInvariantOne.Geometry.ColoredJoinProjectionNull as Q
import HopfInvariantOne.Geometry.CofiberCounit as C

-- The reduced radial normal form of the selected component. Each new
-- color is the actual suspension adjunction unit on the previous
-- component smashed with its parameter. This also computes all tracks
-- where the preceding face was identified with its basepoint.
raw : (ps : Colors) (s : ℕ) (u : Face ps s) (z : parameter ps s u) → Disk s → typ (chart ps s u)
raw ps s u z d = value (projection ps s u) (cell ps s u z d)

trace : (ps : Colors) (s : ℕ) (u : Face ps s) (z : parameter ps s u) (b : boundary (pair s)) →
  pt (chart ps s u) ≡ raw ps s u z (into (pair s) b)
trace ps zero u z ()
trace (P ∷ ps) (suc s) (S.inl u) z b = trace ps (suc s) u z b
trace (P ∷ ps) (suc s) (S.inr u) (z , p) (inl d) = refl
trace (P ∷ ps) (suc s) (S.inr u) (z , p) (inr (inl b)) = refl
trace (P ∷ ps) (suc s) (S.inr u) (z , p) (inr (inr tt)) = refl
trace (P ∷ ps) (suc s) (S.inr u) (z , p) (inr (push b t)) j =
  (WithColor.based (chart ps s u) P p ∙ cong (WithColor.letter (chart ps s u) P p) (trace ps s u z b)) j t
trace (P ∷ ps) (suc s) (S.inr u) (z , p) (push b t) = refl

private
  compatible : (ps : Colors) (s : ℕ) (u : Face ps s) (z : parameter ps s u) (b : boundary (pair s)) →
    PathP (λ i → pt (chart ps s u) ≡ value (projection ps s u) (square (attachment ps s (u , z)) b i))
      (trace ps s u z b) (null (projection ps s u) (attach (attachment ps s (u , z)) b))
  compatible ps zero u z ()
  compatible (P ∷ ps) (suc s) (S.inl u) z b = compatible ps (suc s) u z b
  compatible (P ∷ ps) (suc s) (S.inr u) (z , p) (inl d) = refl
  compatible (P ∷ ps) (suc s) (S.inr u) (z , p) (inr (inl b)) = refl
  compatible (P ∷ ps) (suc s) (S.inr u) (z , p) (inr (inr tt)) = refl
  compatible (P ∷ ps) (suc s) (S.inr u) (z , p) (inr (push b t)) i j =
    (WithColor.based (chart ps s u) P p ∙ cong (WithColor.letter (chart ps s u) P p) (compatible ps s u z b i)) j t
  compatible (P ∷ ps) (suc s) (S.inr u) (z , p) (push b t) = refl

module At (ps : Colors) (s : ℕ) (u : Face ps s) (z : parameter ps s u) where
  private
    module T = Q.At ps s u (u , z)
    v = value T.q
  selected : cofib∙ T.f →∙ T.Z
  selected = C.cofiber-extension∙ T.f (pt T.Z) (raw ps s u z) (trace ps s u z)
  component : T.restriction ≡ selected
  component = cong (_∘∙ C.cofiber-map∙ T.f T.g (attach T.a) (cell ps s u z) (square T.a)) first
    ∙ C.extension-after-cofiber-map∙ T.f T.g (attach T.a) (cell ps s u z) (square T.a) (pt T.Z) v (null T.q)
    ∙ cong (C.cofiber-extension∙ T.f (pt T.Z) (raw ps s u z)) (funExt repair)
    where
    first : on-layer T.q ≡ C.cofiber-extension∙ T.g (pt T.Z) v (null T.q)
    first = ΣPathP (funExt (λ { (inl tt) → refl ; (inr x) → refl ; (push x i) → refl }) , refl)
    repair : (b : boundary (pair s)) → null T.q (attach T.a b) ∙ cong v (sym (square T.a b)) ≡ trace ps s u z b
    repair b = (λ i → compatible ps s u z b (~ i) ∙ (λ j → v (square T.a b ((~ i) ∧ ~ j))))
      ∙ sym (rUnit (trace ps s u z b))
