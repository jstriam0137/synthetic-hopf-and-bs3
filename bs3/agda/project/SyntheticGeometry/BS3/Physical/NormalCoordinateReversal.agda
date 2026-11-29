{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.NormalCoordinateReversal where

-- The finite coordinate calculation is independent of the actual torsor
-- model. Its specialization uses the literal normal labels and transfers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Physical.SquareLabels as S

module Coordinates (Other Sign : Type) (L : Other → Type)
  (signs : PT.∥ Sign ≃ Bool ∥₁) (others : (j : Other) → PT.∥ L j ≃ Bool ∥₁)
  (labels : Other ≃ Sign) (transfer : (j : Other) → Sign ≃ L j) where
  module Swap = Two.Swap Sign signs using (flip; involution)
  module Labels = S.Labels Sign signs using (flip; label)
  Corner = Σ Other L
  Side = (j : Other) → L j
  Node = Corner ⊎ Side
  Dart = Side × Other
  corner : Bool × Sign → Corner
  corner (b , x) = invEq labels (Labels.flip b x) , transfer (invEq labels (Labels.flip b x)) .fst x
  side : Bool ⊎ Sign → Side
  side z j = transfer j .fst (Labels.label z (labels .fst j))
  node : (Bool × Sign) ⊎ (Bool ⊎ Sign) → Node
  node (inl z) = inl (corner z)
  node (inr z) = inr (side z)
  dart : (Bool × Sign) × Bool → Dart
  dart ((b , x) , true) = side (inl b) , invEq labels (Labels.flip b x)
  dart ((b , x) , false) = side (inr x) , invEq labels (Labels.flip b x)
  flip-corner : Corner → Corner
  flip-corner (j , x) = j , Two.Swap.flip (L j) (others j) x
  flip-side : Side → Side
  flip-side u j = Two.Swap.flip (L j) (others j) (u j)
  flip-node : Node → Node
  flip-node (inl z) = inl (flip-corner z)
  flip-node (inr z) = inr (flip-side z)
  flip-dart : Dart → Dart
  flip-dart (u , j) = flip-side u , j
  turn-side : Bool ⊎ Sign → Bool ⊎ Sign
  turn-side (inl b) = inl (not b)
  turn-side (inr x) = inr (Swap.flip x)
  turn-node : (Bool × Sign) ⊎ (Bool ⊎ Sign) → (Bool × Sign) ⊎ (Bool ⊎ Sign)
  turn-node (inl (b , x)) = inl (not b , Swap.flip x)
  turn-node (inr z) = inr (turn-side z)
  turn-dart : (Bool × Sign) × Bool → (Bool × Sign) × Bool
  turn-dart ((b , x) , t) = (not b , Swap.flip x) , t
  flip-negative : (b : Bool) (x : Sign) → Labels.flip (not b) (Swap.flip x) ≡ Labels.flip b x
  flip-negative true x = Swap.involution x
  flip-negative false x = refl
  flip-relabel : (b : Bool) (x : Sign) → Swap.flip (Labels.flip b x) ≡ Labels.flip (not b) x
  flip-relabel true x = refl
  flip-relabel false x = Swap.involution x

  corner-commutes : (b : Bool) (x : Sign) → flip-corner (corner (b , x)) ≡ corner (not b , Swap.flip x)
  corner-commutes b x = cong (λ y → j , y) (sym (Two.flip-natural signs (others j) (transfer j) x))
    ∙ sym (cong (λ y → invEq labels y , transfer (invEq labels y) .fst (Swap.flip x)) (flip-negative b x))
    where j = invEq labels (Labels.flip b x)
  side-commutes : (z : Bool ⊎ Sign) → flip-side (side z) ≡ side (turn-side z)
  side-commutes (inl b) = funExt λ j → sym (Two.flip-natural signs (others j) (transfer j) (Labels.flip b (labels .fst j)))
    ∙ cong (transfer j .fst) (flip-relabel b (labels .fst j))
  side-commutes (inr x) = funExt λ j → sym (Two.flip-natural signs (others j) (transfer j) x)
  node-commutes : (v : (Bool × Sign) ⊎ (Bool ⊎ Sign)) → flip-node (node v) ≡ node (turn-node v)
  node-commutes (inl (b , x)) = cong inl (corner-commutes b x)
  node-commutes (inr z) = cong inr (side-commutes z)
  dart-commutes : (e : (Bool × Sign) × Bool) → flip-dart (dart e) ≡ dart (turn-dart e)
  dart-commutes ((b , x) , true) = cong₂ _,_ (side-commutes (inl b))
    (cong (invEq labels) (sym (flip-negative b x)))
  dart-commutes ((b , x) , false) = cong₂ _,_ (side-commutes (inr x))
    (cong (invEq labels) (sym (flip-negative b x)))
