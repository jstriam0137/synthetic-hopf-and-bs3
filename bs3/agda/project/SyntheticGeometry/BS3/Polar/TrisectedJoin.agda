{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Polar.TrisectedJoin where

-- Each join edge is the literal zigzag n -> f <- c -> m.  Both
-- intermediate vertices collapse to the right endpoint.  This is the
-- finite hexagon compression used below, with its full edge homotopies.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R

data Three : Type₀ where
  first middle last : Three

module Construction (A B : Type₀) where
  Corner = A ⊎ (A × B)
  Face = B ⊎ (A × B)
  Node = Corner ⊎ Face
  Dart = (A × B) × Three
  corner : Dart → Corner
  corner ((a , b) , first) = inl a
  corner ((a , b) , middle) = inr (a , b)
  corner ((a , b) , last) = inr (a , b)
  face : Dart → Face
  face ((a , b) , first) = inr (a , b)
  face ((a , b) , middle) = inr (a , b)
  face ((a , b) , last) = inl b
  source target : Dart → Node
  source e = inl (corner e)
  target e = inr (face e)
  diagram : R.Diagram ℓ-zero
  R.Vertices diagram = Node
  R.Edges diagram = Dart
  R.source diagram = source
  R.target diagram = target
  Graph = R.Realization diagram

  forward : Graph → J.join A B
  forward (G.vertex (inl (inl a))) = J.inl a
  forward (G.vertex (inr (inl b))) = J.inr b
  forward (G.vertex (inr (inr (a , b)))) = J.inr b
  forward (G.vertex (inl (inr (a , b)))) = J.inr b
  forward (G.edge ((a , b) , first) i) = J.push a b i
  forward (G.edge ((a , b) , middle) i) = J.inr b
  forward (G.edge ((a , b) , last) i) = J.inr b

  tail : (a : A) (b : B)
    → Path Graph (G.vertex (inr (inr (a , b)))) (G.vertex (inr (inl b)))
  tail a b = sym (G.edge ((a , b) , middle)) ∙ G.edge ((a , b) , last)

  backward : J.join A B → Graph
  backward (J.inl a) = G.vertex (inl (inl a))
  backward (J.inr b) = G.vertex (inr (inl b))
  backward (J.push a b i) = (G.edge ((a , b) , first) ∙ tail a b) i

  forward-tail : (a : A) (b : B) → cong forward (tail a b) ≡ refl
  forward-tail a b = cong-∙ forward (sym (G.edge ((a , b) , middle))) (G.edge ((a , b) , last))
    ∙ sym (rUnit refl)

  forward-backward : (x : J.join A B) → forward (backward x) ≡ x
  forward-backward (J.inl a) = refl
  forward-backward (J.inr b) = refl
  forward-backward (J.push a b i) j =
    (cong-∙ forward (G.edge ((a , b) , first)) (tail a b)
      ∙ cong (J.push a b ∙_) (forward-tail a b) ∙ sym (rUnit (J.push a b))) j i

  backward-forward : (x : Graph) → backward (forward x) ≡ x
  backward-forward (G.vertex (inl (inl a))) = refl
  backward-forward (G.vertex (inr (inl b))) = refl
  backward-forward (G.vertex (inr (inr (a , b)))) = sym (tail a b)
  backward-forward (G.vertex (inl (inr (a , b)))) = sym (G.edge ((a , b) , last))
  backward-forward (G.edge ((a , b) , first) i) j = compPath→Square
    (compPathr-cancel (sym (tail a b)) (G.edge ((a , b) , first))
      ∙ lUnit (G.edge ((a , b) , first))) i j
  backward-forward (G.edge ((a , b) , middle) i) j = compPath→Square
    (sym (lUnit (sym (tail a b)))
      ∙ symDistr (sym (G.edge ((a , b) , middle))) (G.edge ((a , b) , last))) i j
  backward-forward (G.edge ((a , b) , last) i) j = compPath→Square
    (sym (rUnit refl) ∙ sym (lCancel (G.edge ((a , b) , last)))) i j

  equivalence : Graph ≃ J.join A B
  equivalence = isoToEquiv (iso forward backward forward-backward backward-forward)
