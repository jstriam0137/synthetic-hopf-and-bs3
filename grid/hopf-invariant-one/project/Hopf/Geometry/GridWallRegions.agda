{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridWallRegions where

-- Ordinary decidable wall regions.  Overlapping unions are propositional
-- truncations, not raw sums or strictly proof-irrelevant kernel types.
-- Decidability supplies the explicit binary selectors used by excision.
open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.List using (List; []; _∷_; _++_)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; Dec×; yes; no)
import Cubical.HITs.PropositionalTruncation as PT

module Construction {ℓ : Level} (Cell : Type ℓ) (Face : Cell → Cell → Type ℓ) where

  record Region : Type (ℓ-suc ℓ) where
    field
      holds : Cell → Type ℓ
      prop : (p : Cell) → isProp (holds p)
      dec : (p : Cell) → Dec (holds p)
      down : {p q : Cell} → Face p q → holds q → holds p
  open Region public

  Inclusion : Region → Region → Type ℓ
  Inclusion U V = (p : Cell) → holds U p → holds V p

  inclusion-prop : (U V : Region) → isProp (Inclusion U V)
  inclusion-prop U V = isPropΠ λ p → isPropΠ λ _ → prop V p

  full empty : Region
  holds full p = Unit*
  prop full p = isPropUnit*
  dec full p = yes tt*
  down full h x = tt*
  holds empty p = Empty.⊥*
  prop empty p = Empty.isProp⊥*
  dec empty p = no Empty.rec*
  down empty h x = Empty.rec* x

  clip : Region → Region → Region
  holds (clip U V) p = holds U p × holds V p
  prop (clip U V) p = isProp× (prop U p) (prop V p)
  dec (clip U V) p = Dec× (dec U p) (dec V p)
  down (clip U V) h x = down U h (fst x) , down V h (snd x)

  clip-inclusion : {U V : Region} → Inclusion U V → (W : Region) → Inclusion (clip U W) (clip V W)
  clip-inclusion j W p x = j p (fst x) , snd x

  union : Region → Region → Region
  holds (union U V) p = PT.∥ holds U p ⊎ holds V p ∥₁
  prop (union U V) p = PT.squash₁
  dec (union U V) p with dec U p | dec V p
  ... | yes u | _ = yes PT.∣ inl u ∣₁
  ... | no nu | yes v = yes PT.∣ inr v ∣₁
  ... | no nu | no nv = no (PT.rec Empty.isProp⊥ λ { (inl u) → nu u ; (inr v) → nv v })
  down (union U V) h = PT.map λ { (inl u) → inl (down U h u) ; (inr v) → inr (down V h v) }

  union-left : (U V : Region) → Inclusion U (union U V)
  union-left U V p u = PT.∣ inl u ∣₁

  union-right : (U V : Region) → Inclusion V (union U V)
  union-right U V p v = PT.∣ inr v ∣₁

  union-select : (U V : Region) (p : Cell) → holds (union U V) p → holds U p ⊎ holds V p
  union-select U V p h with dec U p
  ... | yes u = inl u
  ... | no nu = inr (PT.rec (prop V p) (λ { (inl u) → Empty.rec (nu u) ; (inr v) → v }) h)

  record FacetPair : Type (ℓ-suc ℓ) where
    field
      positive negative : Region
      opposed : (p : Cell) → holds positive p → holds negative p → Empty.⊥
  open FacetPair public

  wall-support : List FacetPair → Region
  wall-support [] = empty
  wall-support (f ∷ fs) = union (union (wall-support fs) (positive f)) (negative f)

  walls : List FacetPair → Region → Region
  walls fs b = clip b (wall-support fs)

  positive-step : List FacetPair → Region → FacetPair → Region
  positive-step fs b f = clip b (union (wall-support fs) (positive f))

  record CoverData (U L R O : Region) : Type ℓ where
    field
      leftIn : Inclusion L U
      rightIn : Inclusion R U
      overlapLeft : Inclusion O L
      overlapRight : Inclusion O R
      overlapMember : (p : Cell) → holds L p → holds R p → holds O p
      covered : (p : Cell) → holds U p → holds L p ⊎ holds R p
  open CoverData public

  overlap-path : {U L R O : Region} (d : CoverData U L R O) →
    (p : Cell) (x : holds O p) → leftIn d p (overlapLeft d p x) ≡ rightIn d p (overlapRight d p x)
  overlap-path {U} d p x = prop U p _ _

  overlap-inclusion-path : {U L R O : Region} (d : CoverData U L R O) →
    (λ p x → leftIn d p (overlapLeft d p x)) ≡ (λ p x → rightIn d p (overlapRight d p x))
  overlap-inclusion-path d = funExt λ p → funExt (overlap-path d p)

  positive-cover : (fs : List FacetPair) (b : Region) (f : FacetPair) →
    CoverData (positive-step fs b f) (walls fs b) (clip b (positive f)) (walls fs (clip b (positive f)))
  leftIn (positive-cover fs b f) p x = fst x , PT.∣ inl (snd x) ∣₁
  rightIn (positive-cover fs b f) p x = fst x , PT.∣ inr (snd x) ∣₁
  overlapLeft (positive-cover fs b f) p x = fst (fst x) , snd x
  overlapRight (positive-cover fs b f) p x = fst x
  overlapMember (positive-cover fs b f) p l r = r , snd l
  covered (positive-cover fs b f) p x with union-select (wall-support fs) (positive f) p (snd x)
  ... | inl w = inl (fst x , w)
  ... | inr w = inr (fst x , w)

  negative-cover : (fs : List FacetPair) (b : Region) (f : FacetPair) →
    CoverData (walls (f ∷ fs) b) (positive-step fs b f) (clip b (negative f)) (walls fs (clip b (negative f)))
  leftIn (negative-cover fs b f) p x = fst x , PT.∣ inl (snd x) ∣₁
  rightIn (negative-cover fs b f) p x = fst x , PT.∣ inr (snd x) ∣₁
  overlapLeft (negative-cover fs b f) p x = fst (fst x) , PT.∣ inl (snd x) ∣₁
  overlapRight (negative-cover fs b f) p x = fst x
  overlapMember (negative-cover fs b f) p l r = r ,
    PT.rec (prop (wall-support fs) p)
      (λ { (inl w) → w ; (inr w) → Empty.rec (opposed f p w (snd r)) }) (snd l)
  covered (negative-cover fs b f) p x with union-select (union (wall-support fs) (positive f)) (negative f) p (snd x)
  ... | inl w = inl (fst x , w)
  ... | inr w = inr (fst x , w)

  -- A named indexed head keeps the three branches from becoming an
  -- eagerly unfolded ternary product type at a concrete dimension.
  data AllClips {ℓQ : Level} (Q : Region → Type ℓQ) : List FacetPair → Region → Type (ℓ-max (ℓ-suc ℓ) ℓQ) where
    clips-empty : {b : Region} → Q b → AllClips Q [] b
    clips-step : {f : FacetPair} {fs : List FacetPair} {b : Region} →
      AllClips Q fs b → AllClips Q fs (clip b (positive f)) →
      AllClips Q fs (clip b (negative f)) → AllClips Q (f ∷ fs) b

  all-clips-here : ∀ {ℓQ} {Q : Region → Type ℓQ} {fs b} → AllClips Q fs b → Q b
  all-clips-here (clips-empty q) = q
  all-clips-here (clips-step unchanged positive negative) = all-clips-here unchanged

  unchanged-clips : ∀ {ℓQ} {Q : Region → Type ℓQ} {f fs b} → AllClips Q (f ∷ fs) b → AllClips Q fs b
  unchanged-clips (clips-step unchanged positive negative) = unchanged

  positive-clips : ∀ {ℓQ} {Q : Region → Type ℓQ} {f fs b} →
    AllClips Q (f ∷ fs) b → AllClips Q fs (clip b (positive f))
  positive-clips (clips-step unchanged positive negative) = positive

  negative-clips : ∀ {ℓQ} {Q : Region → Type ℓQ} {f fs b} →
    AllClips Q (f ∷ fs) b → AllClips Q fs (clip b (negative f))
  negative-clips (clips-step unchanged positive negative) = negative

  map-all-clips : ∀ {ℓQ ℓR} {Q : Region → Type ℓQ} {R : Region → Type ℓR} →
    ((b : Region) → Q b → R b) → {fs : List FacetPair} {b : Region} → AllClips Q fs b → AllClips R fs b
  map-all-clips h (clips-empty q) = clips-empty (h _ q)
  map-all-clips h (clips-step u p n) = clips-step (map-all-clips h u) (map-all-clips h p) (map-all-clips h n)

  consecutive-clips : ∀ {ℓQ} {Q : Region → Type ℓQ} (fs gs : List FacetPair) {b : Region} →
    AllClips Q (fs ++ gs) b → AllClips (AllClips Q gs) fs b
  consecutive-clips [] gs h = clips-empty h
  consecutive-clips (f ∷ fs) gs (clips-step u p n) = clips-step
    (consecutive-clips fs gs u) (consecutive-clips fs gs p) (consecutive-clips fs gs n)
