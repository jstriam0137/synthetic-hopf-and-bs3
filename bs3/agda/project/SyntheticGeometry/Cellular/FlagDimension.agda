{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.FlagDimension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.S1.Base as C
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.DimensionFibrations as DF

private
  variable
    ℓI ℓCell ℓQ ℓP : Level

-- Dimension refers to the actual total spaces of points over each cell
-- orbit. There is no choice of a uniform local fibre coordinate here.
module FiberwisePushout (I : Type ℓI) (A B C : I → Type ℓCell)
  (f : (t : I) → A t → B t) (g : (t : I) → A t → C t)
  (Q : (t : I) → P.Pushout (f t) (g t) → Type ℓQ) where
  Total = Σ[ t ∈ I ] Σ[ x ∈ P.Pushout (f t) (g t) ] Q t x
  Left = Σ[ t ∈ I ] Σ[ b ∈ B t ] Q t (P.inl b)
  Right = Σ[ t ∈ I ] Σ[ c ∈ C t ] Q t (P.inr c)
  Seam = Σ[ t ∈ I ] Σ[ a ∈ A t ] Q t (P.inr (g t a))

  dimension : (d : ℕ)
    → D.Dimension ℓP (suc d) Left → D.Dimension ℓP (suc d) Right
    → D.Dimension ℓP d Seam → D.Dimension ℓP (suc d) Total
  dimension d dl dr ds H connected = PT.rec PT.squash₁
    (λ left → PT.rec PT.squash₁ (build left)
      (dr (λ { (t , c , q) → H (t , P.inr c , q) })
        (λ { (t , c , q) → connected (t , P.inr c , q) })))
    (dl (λ { (t , b , q) → H (t , P.inl b , q) })
      (λ { (t , b , q) → connected (t , P.inl b , q) }))
    where
    Values : (t : I) → P.Pushout (f t) (g t) → Type _
    Values t x = (q : Q t x) → H (t , x , q)
    build : ((z : Left) → H (z .fst , P.inl (z .snd .fst) , z .snd .snd))
      → ((z : Right) → H (z .fst , P.inr (z .snd .fst) , z .snd .snd))
      → PT.∥ ((z : Total) → H z) ∥₁
    build left right = PT.map assemble (ds Matching matching-connected)
      where
      Matching : Seam → Type _
      Matching (t , a , q) = subst (Values t) (P.push a)
        (λ w → left (t , f t a , w)) q ≡ right (t , g t a , q)
      matching-connected : (z : Seam) → isConnected (suc d) (Matching z)
      matching-connected (t , a , q) = isConnectedPath (suc d)
        (connected (t , P.inr (g t a) , q)) _ _
      assemble : ((z : Seam) → Matching z) → (z : Total) → H z
      assemble m (t , x , q) = section t x q
        where
        section : (t : I) (x : P.Pushout (f t) (g t)) → Values t x
        section t (P.inl b) q = left (t , b , q)
        section t (P.inr c) q = right (t , c , q)
        section t (P.push a i) = toPathP {A = λ j → Values t (P.push a j)}
          {x = λ q → left (t , f t a , q)} {y = λ q → right (t , g t a , q)}
          (funExt λ q → m (t , a , q)) i

module FiberwiseGraph (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Graph (presentation t) → Type ℓQ) where
  module Cells (t : I) = F.Presentation (presentation t)
  Total = Σ[ t ∈ I ] Σ[ x ∈ F.Graph (presentation t) ] Q t x
  Nodes = Σ[ t ∈ I ] Σ[ v ∈ Cells.Vertex t ] Q t (F.point v)
  Ends = Σ[ t ∈ I ] Σ[ e ∈ Cells.Edge t ] Q t (F.point (Cells.target t e))

  dimension : (d : ℕ) → D.Dimension ℓP (suc d) Nodes
    → D.Dimension ℓP d Ends → D.Dimension ℓP (suc d) Total
  dimension d dv de H connected = PT.rec PT.squash₁ build
    (dv (λ { (t , v , q) → H (t , F.point v , q) })
      (λ { (t , v , q) → connected (t , F.point v , q) }))
    where
    Values : (t : I) → F.Graph (presentation t) → Type _
    Values t x = (q : Q t x) → H (t , x , q)
    build : ((z : Nodes) → H (z .fst , F.point (z .snd .fst) , z .snd .snd))
      → PT.∥ ((z : Total) → H z) ∥₁
    build values = PT.map assemble (de Matching matching-connected)
      where
      Matching : Ends → Type _
      Matching (t , e , q) = subst (Values t) (F.edge e)
        (λ w → values (t , Cells.source t e , w)) q ≡ values (t , Cells.target t e , q)
      matching-connected : (z : Ends) → isConnected (suc d) (Matching z)
      matching-connected (t , e , q) = isConnectedPath (suc d)
        (connected (t , F.point (Cells.target t e) , q)) _ _
      assemble : ((z : Ends) → Matching z) → (z : Total) → H z
      assemble m (t , x , q) = section t x q
        where
        section : (t : I) (x : F.Graph (presentation t)) → Values t x
        section t (F.point v) q = values (t , v , q)
        section t (F.edge e i) = toPathP {A = λ j → Values t (F.edge e j)}
          {x = λ q → values (t , Cells.source t e , q)}
          {y = λ q → values (t , Cells.target t e , q)}
          (funExt λ q → m (t , e , q)) i

module FlagFrames (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ) where
  module Cells (t : I) = F.Presentation (presentation t)
  Total = Σ[ t ∈ I ] Σ[ x ∈ F.Realization (presentation t) ] Q t x
  Corners = Σ[ t ∈ I ] Σ[ v ∈ Cells.Vertex t ] Q t (F.realization-vertex v)
  Edges = Σ[ t ∈ I ] Σ[ e ∈ Cells.Edge t ] Q t (F.realization-vertex (Cells.target t e))
  Faces = Σ[ t ∈ I ] Σ[ a ∈ Cells.Triangle t ] Q t (F.realization-apex a)
  module Graph = FiberwiseGraph I presentation (λ t x → Q t (P.inl x))
  module Cone = FiberwisePushout I
    (λ t → Cells.Triangle t × C.S¹) (λ t → F.Graph (presentation t))
    (λ t → Cells.Triangle t) (λ t → F.boundary-map (presentation t)) (λ t → fst) Q

  boundary-circle : (Faces × C.S¹) ≃ Cone.Seam
  boundary-circle = isoToEquiv isom
    where
    isom : Iso (Faces × C.S¹) Cone.Seam
    Iso.fun isom ((t , a , q) , z) = t , (a , z) , q
    Iso.inv isom (t , (a , z) , q) = (t , a , q) , z
    Iso.sec isom _ = refl
    Iso.ret isom _ = refl

  dimension : D.Dimension ℓP 3 Corners → D.Dimension ℓP 2 Edges
    → D.Dimension ℓP 1 Faces → D.Dimension ℓP 3 Total
  dimension dv de df = Cone.dimension 2 (Graph.dimension 2 dv de)
    (D.weaken (D.weaken df))
    (D.along-equiv boundary-circle (DF.sigma-dimension 1 1 df (λ _ → D.circle)))
