{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.SignedAntipode where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates

module Signed (A : Type) (L : A → Type) (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  module Flip (j : A) = Two.Swap (L j) (signs j)

  reversal : L ≡ L
  reversal = funExt (λ j → ua (Flip.equivalence j))

  reversal-twice : reversal ∙ reversal ≡ refl
  reversal-twice k i j =
    (congFunct (λ M → M j) reversal reversal
      ∙ sym (uaCompEquiv (Flip.equivalence j) (Flip.equivalence j))
      ∙ cong ua (Flip.square j) ∙ uaIdEquiv) k i

  antipode : F.Signed.ConeRealization A L ≃ F.Signed.ConeRealization A L
  antipode = pathToEquiv (cong (F.Signed.ConeRealization A) reversal)

  antipode-involution : (x : F.Signed.ConeRealization A L)
    → fst antipode (fst antipode x) ≡ x
  antipode-involution x = sym (substComposite (F.Signed.ConeRealization A) reversal reversal x)
    ∙ cong (λ p → subst (F.Signed.ConeRealization A) p x) reversal-twice
    ∙ transportRefl x

  flip-vertex : S.Incidence.Vertex A L → S.Incidence.Vertex A L
  flip-vertex (inl (j , s)) = inl (j , Flip.flip j s)
  flip-vertex (inr (inl (m , w))) = inr (inl (m , (λ j → Flip.flip (fst j) (w j))))
  flip-vertex (inr (inr f)) = inr (inr (λ j → Flip.flip j (f j)))

  vertex-along : (v : S.Incidence.Vertex A L)
    → PathP (λ i → S.Incidence.Vertex A (reversal i)) v (flip-vertex v)
  vertex-along (inl (j , s)) i = inl (j , ua-gluePath (Flip.equivalence j) {x = s} refl i)
  vertex-along (inr (inl (m , w))) i = inr (inl
    (m , (λ j → ua-gluePath (Flip.equivalence (fst j)) {x = w j} refl i)))
  vertex-along (inr (inr f)) i = inr (inr
    (λ j → ua-gluePath (Flip.equivalence j) {x = f j} refl i))

  antipode-vertex : (v : S.Incidence.Vertex A L)
    → fst antipode (P.realization-vertex v) ≡ P.realization-vertex (flip-vertex v)
  antipode-vertex v = fromPathP (λ i → P.realization-vertex {P = F.Signed.presentation A (reversal i)}
    (vertex-along v i))

  flip-triangle : F.Signed.Triangles A L → F.Signed.Triangles A L
  flip-triangle ((f , m) , j) = ((λ i → Flip.flip i (f i)) , m) , j

  triangle-along : (t : F.Signed.Triangles A L)
    → PathP (λ i → F.Signed.Triangles A (reversal i)) t (flip-triangle t)
  triangle-along ((f , m) , j) i =
    ((λ k → ua-gluePath (Flip.equivalence k) {x = f k} refl i) , m) , j

  antipode-apex : (t : F.Signed.Triangles A L)
    → fst antipode (P.realization-apex t) ≡ P.realization-apex (flip-triangle t)
  antipode-apex t = fromPathP (λ i → P.realization-apex {P = F.Signed.presentation A (reversal i)}
    (triangle-along t i))

reflection : (U : Base) → FlagFamily U ≃ FlagFamily U
reflection U = Signed.antipode (Axes U) (Signs U) (signs-locally U)

reflection-involution : (U : Base) (x : FlagFamily U)
  → fst (reflection U) (fst (reflection U) x) ≡ x
reflection-involution U = Signed.antipode-involution (Axes U) (Signs U) (signs-locally U)
