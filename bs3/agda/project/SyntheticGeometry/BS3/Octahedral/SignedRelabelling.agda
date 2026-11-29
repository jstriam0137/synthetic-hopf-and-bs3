{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SignedRelabelling where

-- Ordinary-univalence relabelling of the actual cone presentation,
-- retaining the literal transported chamber formula.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (isProp¬)
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.FlagCoordinates as F

relabel-triangle : {I J : Type₀} (e : I ≃ J) {L : I → Type₀} {M : J → Type₀}
  → ((j : J) → L (invEq e j) ≃ M j)
  → F.Signed.Triangles I L → F.Signed.Triangles J M
relabel-triangle e h ((f , m) , j , apart) =
  ((λ k → h k .fst (f (invEq e k))) , e .fst m) ,
  e .fst j , (λ p → apart (invEq (congEquiv {x = j} {y = m} e) p))

private
  same-axes : (J : Type₀) (L M : J → Type₀) (h : (j : J) → L j ≃ M j)
    → Σ[ p ∈ F.Signed.presentation J L ≡ F.Signed.presentation J M ]
      ((t : F.Signed.Triangles J L) → transport (cong P.Presentation.Triangle p) t
        ≡ relabel-triangle (idEquiv J) h t)
  same-axes J L M h .fst = cong (F.Signed.presentation J) (funExt (λ j → ua (h j)))
  same-axes J L M h .snd ((f , m) , j , apart) =
    fromPathP motion ∙ difference
    where
    simple : F.Signed.Triangles J M
    simple = ((λ k → h k .fst (f k)) , m) , j , apart

    motion : PathP (λ i → F.Signed.Triangles J (λ k → ua (h k) i))
      ((f , m) , j , apart) simple
    motion i = ((λ k → ua-gluePt (h k) i (f k)) , m) , j , apart

    difference : simple ≡ relabel-triangle (idEquiv J) h ((f , m) , j , apart)
    difference i = ((λ k → h k .fst (f k)) , m) , j ,
      isProp¬ (j ≡ m) apart (λ p → apart (invEq (congEquiv (idEquiv J)) p)) i

signed-relabel-path : {I J : Type₀} (e : I ≃ J)
  (L : I → Type₀) (M : J → Type₀) (h : (j : J) → L (invEq e j) ≃ M j)
  → Σ[ p ∈ F.Signed.presentation I L ≡ F.Signed.presentation J M ]
    ((t : F.Signed.Triangles I L) → transport (cong P.Presentation.Triangle p) t
      ≡ relabel-triangle e h t)
signed-relabel-path {J = J} e = EquivJ
  (λ I e → (L : I → Type₀) (M : J → Type₀) (h : (j : J) → L (invEq e j) ≃ M j)
    → Σ[ p ∈ F.Signed.presentation I L ≡ F.Signed.presentation J M ]
      ((t : F.Signed.Triangles I L) → transport (cong P.Presentation.Triangle p) t
        ≡ relabel-triangle e h t)) (same-axes J) e
