{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ChamberIncidence where

-- Every literal signed flag edge lies in a chamber.  Filling a missing
-- sign uses only its stated mere inhabitance; no global frame is chosen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as Flags
open import SyntheticGeometry.BS3.Physical.FlagRanks

data Side : Type where
  first last long : Side

module Signed {ℓ : Level} (I : Type ℓ) (L : I → Type ℓ) (discrete : Discrete I)
  (signs : (i : I) → PT.∥ L i ∥₁)
  (others : (i : I) → PT.∥ S.OtherAxis I i ∥₁) where
  module Flag = Flags.Signed I L using (presentation; Triangles; Edges; source; target)
  subedge : Flag.Triangles → Side → Flag.Edges
  subedge t first = F.Presentation.first Flag.presentation t
  subedge t last = F.Presentation.last Flag.presentation t
  subedge t long = F.Presentation.long Flag.presentation t
  endrank : Side → Bool → Rank
  endrank first true = corner
  endrank first false = middle
  endrank last true = middle
  endrank last false = face
  endrank long true = corner
  endrank long false = face
  endpoint : Flag.Edges → Bool → S.Incidence.Vertex I L
  endpoint e true = Flag.source e
  endpoint e false = Flag.target e
  restriction : (t : Flag.Triangles) (s : Side) (b : Bool)
    → rank-vertex Flag.presentation t (endrank s b) ≡ endpoint (subedge t s) b
  restriction t first true = refl
  restriction t first false = refl
  restriction t last true = refl
  restriction t last false = refl
  restriction t long true = refl
  restriction t long false = refl

  fill-face : (m : I) → L m → ((j : S.OtherAxis I m) → L (fst j)) → (k : I) → L k
  fill-face m x u k with discrete k m
  ... | yes p = subst L (sym p) x
  ... | no n = u (k , n)

  private
    refill-at : (m : I) (x : L m) (u : (j : S.OtherAxis I m) → L (fst j))
      (j : I) (n : j ≡ m → Empty.⊥) → fill-face m x u j ≡ u (j , n)
    refill-at m x u j n with discrete j m
    ... | yes p = Empty.rec (n p)
    ... | no n′ = cong (λ n → u (j , n)) (isPropΠ (λ _ → Empty.isProp⊥) n′ n)

  refill : (m : I) (x : L m) (u : (j : S.OtherAxis I m) → L (fst j))
    → (λ j → fill-face m x u (fst j)) ≡ u
  refill m x u = funExt λ j → refill-at m x u (fst j) (snd j)

  private
    first-edge : (m : I) (j : S.OtherAxis I m) → ((j : S.OtherAxis I m) → L (fst j)) → Flag.Edges
    first-edge m j u = inl ((m , u) , j)

  in-chamber : (e : Flag.Edges) → PT.∥ Σ[ t ∈ Flag.Triangles ] Σ[ s ∈ Side ] subedge t s ≡ e ∥₁
  in-chamber (inl ((m , u) , j)) = PT.map
    (λ x → ((fill-face m x u , m) , j) , first , cong (first-edge m j) (refill m x u)) (signs m)
  in-chamber (inr (inl (f , m))) = PT.map (λ j → ((f , m) , j) , last , refl) (others m)
  in-chamber (inr (inr (f , j))) = PT.map
    (λ { (m , n) → ((f , m) , (j , λ p → n (sym p))) , long , refl }) (others j)
