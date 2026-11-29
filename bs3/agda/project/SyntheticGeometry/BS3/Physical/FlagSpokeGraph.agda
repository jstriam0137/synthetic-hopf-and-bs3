{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.FlagSpokeGraph where

-- Every actual signed edge has a chamber certificate. Bounded shared
-- codes and full sector laws then normalize the whole equatorial graph.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Discrete)
import Cubical.HITs.Join as Jn
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.BS3.Physical.ChamberIncidence as Incidence
import SyntheticGeometry.BS3.Physical.SharedAngularCode as C
import SyntheticGeometry.BS3.Physical.AngularSector as A
import SyntheticGeometry.BS3.Physical.SpokeEdgeReduction as Spoke
open import SyntheticGeometry.BS3.Physical.FlagRanks

Bounded : {V : Type} → Bool → V → Bool ⊎ V → Type
Bounded n d (inl k) = k ≡ n
Bounded n d (inr x) = x ≡ d
incident : {V : Type} (n : Bool) (d : V) (x y : Bool ⊎ V)
  → Bounded n d x → Bounded n d y → Spoke.Adjacent x y
incident n d (inl x) (inl y) p q = p ∙ sym q
incident n d (inr x) (inr y) p q = p ∙ sym q
incident n d (inl x) (inr y) p q = tt
incident n d (inr x) (inl y) p q = tt

module Certificates (P : P.Presentation ℓ-zero) (D : R.Diagram ℓ-zero)
  (physical : R.Vertices D → P.Presentation.Vertex P) where
  Certificate : R.Edges D → Type
  Certificate e = Σ[ t ∈ P.Presentation.Triangle P ] Σ[ a ∈ Rank ] Σ[ b ∈ Rank ]
    (physical (R.source D e) ≡ rank-vertex P t a) × (physical (R.target D e) ≡ rank-vertex P t b)

module SignedCertificates (I : Type) (L : I → Type) (discrete : Discrete I)
  (signs : (i : I) → PT.∥ L i ∥₁) (others : (i : I) → PT.∥ S.OtherAxis I i ∥₁)
  (D : R.Diagram ℓ-zero)
  (physical : R.Vertices D → S.Incidence.Vertex I L)
  (index : R.Edges D → F.Signed.Edges I L)
  (src : (e : R.Edges D) → physical (R.source D e) ≡ F.Signed.source I L (index e))
  (dst : (e : R.Edges D) → physical (R.target D e) ≡ F.Signed.target I L (index e)) where
  module Inc = Incidence.Signed I L discrete signs others using (subedge; endrank; restriction; in-chamber)
  module Cert = Certificates (F.Signed.presentation I L) D physical using (Certificate)
  cover : (e : R.Edges D) → PT.∥ Cert.Certificate e ∥₁
  cover e = PT.map (λ { (t , side , p) → t , Inc.endrank side true , Inc.endrank side false ,
    (src e ∙ cong (F.Signed.source I L) (sym p) ∙ sym (Inc.restriction t side true)) ,
    (dst e ∙ cong (F.Signed.target I L) (sym p) ∙ sym (Inc.restriction t side false)) }) (Inc.in-chamber (index e))

module Graph {V : Type} (P : P.Presentation ℓ-zero) (D : R.Diagram ℓ-zero)
  (setV : isSet V) (physical : R.Vertices D → P.Presentation.Vertex P)
  (cover : (e : R.Edges D) → PT.∥ Certificates.Certificate P D physical e ∥₁)
  (read : R.Realization D → Jn.join Bool V) (code : C.Code D read)
  (normal : P.Presentation.Triangle P → Bool) (angle : P.Presentation.Triangle P → V)
  (half : (t : P.Presentation.Triangle P) → A.Sector {ℓM = ℓ-zero} D read (Jn.inl (normal t)))
  (valid : (t : P.Presentation.Triangle P) → C.Valid D read code (normal t) (half t))
  (labels : (t : P.Presentation.Triangle P) (k : Rank) (v : R.Vertices D)
    → physical v ≡ rank-vertex P t k → Bounded (normal t) (angle t) (code v .fst))
  (member : (t : P.Presentation.Triangle P) (k : Rank) (v : R.Vertices D)
    → physical v ≡ rank-vertex P t k → A.member (half t) v) where
  adjacency : (e : R.Edges D) → Spoke.Adjacent (code (R.source D e) .fst) (code (R.target D e) .fst)
  adjacency e = PT.rec (Spoke.adjacent-prop setV _ _)
    (λ { (t , a , b , p , q) → incident (normal t) (angle t) _ _
      (labels t a (R.source D e) p) (labels t b (R.target D e) q) }) (cover e)
  module Drawing = Spoke.Graph D setV read code adjacency using (drawing; Authorized; module Normalize)
  authorized : (e : R.Edges D) → PT.∥ Drawing.Authorized e ∥₁
  authorized e = PT.map (λ { (t , a , b , p , q) → normal t , half t , valid t ,
    member t a (R.source D e) p , member t b (R.target D e) q }) (cover e)
  module Normalize (one : isGroupoid (Jn.join Bool V)) = Drawing.Normalize one authorized
    using (normalizes; on-edge; at-node)
