{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseIncidenceSum where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
open import HopfInvariantOne.Geometry.StaircaseCellAttachment using (edgeOfSlot)
import HopfInvariantOne.Geometry.StaircaseIncidence as Edge
open import HopfInvariantOne.Geometry.SmashExteriorAllSourceCells using (before)
open import HopfInvariantOne.Geometry.SmashInnerAllSourceCells using (after)

module Sum {ℓ : Level} (A : AbGroup ℓ) where
  private module G = AbGroupStr (A .snd)

  total : (n : ℕ) → (Slot n → A .fst) → A .fst
  total zero v = v tt
  total (suc n) v = v (left tt) G.+ total n (λ a → v (right a))

  zero-sum : (n : ℕ) (v : Slot n → A .fst) → ((k : Slot n) → v k ≡ G.0g) → total n v ≡ G.0g
  zero-sum zero v z = z tt
  zero-sum (suc n) v z = cong₂ G._+_ (z (left tt)) (zero-sum n _ (λ k → z (right k))) ∙ G.+IdL G.0g

  incident : (n : ℕ) (a : Slot n) (v : Slot (suc n) → A .fst)
    → ((k : Slot (suc n)) → Edge.Miss (suc n) k (edgeOfSlot n a) → v k ≡ G.0g)
    → total (suc n) v ≡ v (before n a) G.+ v (after n a)
  incident zero tt v z = refl
  incident (suc n) (left tt) v z = cong (G._+_ (v (left tt)))
    (cong (G._+_ (v (right (left tt)))) (zero-sum n _ (λ k → z (right (right k)) (Edge.past k)))
    ∙ G.+IdR (v (right (left tt))))
  incident (suc n) (right a) v z =
    cong₂ G._+_ (z (left tt) (Edge.head (edgeOfSlot n a))) (incident n a _ (λ k m → z (right k) (Edge.later m)))
    ∙ G.+IdL _

map-sum : ∀ {ℓ ℓ'} {A : AbGroup ℓ} {B : AbGroup ℓ'} (h : AbGroupHom A B)
  (n : ℕ) (v : Slot n → A .fst) → h .fst (Sum.total A n v) ≡ Sum.total B n (λ k → h .fst (v k))
map-sum h zero v = refl
map-sum {A = A} {B = B} h (suc n) v = IsGroupHom.pres· (h .snd) (v (left tt)) (Sum.total A n _)
  ∙ cong (AbGroupStr._+_ (B .snd) (h .fst (v (left tt)))) (map-sum h n (λ k → v (right k)))
