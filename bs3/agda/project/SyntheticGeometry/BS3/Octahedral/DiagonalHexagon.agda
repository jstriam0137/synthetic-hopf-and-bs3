{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalHexagon where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Data.Bool using (Bool; true; false; not; true≢false; false≢true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.Data.Empty as Empty
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.Octahedral.FiniteCoordinates
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.TriangleCircle as C
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M

-- The actual mixed-edge / mixed-face polygon, with no enumeration or
-- decision procedure retained in its type.
module Actual = M.Model S.Axis Bool (λ _ → Bool) (λ _ b → b)

not-different : (b : Bool) → ¬ (not b ≡ b)
not-different false = true≢false
not-different true = false≢true
other-bit : (b c : Bool) → ¬ (b ≡ c) → c ≡ not b
other-bit false false n = Empty.rec (n refl)
other-bit false true n = refl
other-bit true false n = refl
other-bit true true n = Empty.rec (n refl)

all-two : (m : S.Axis) (w : S.OtherAxis S.Axis m → Bool) (b : Bool)
  → w (other m false) ≡ b → w (other m true) ≡ b
  → (j : S.OtherAxis S.Axis m) → w j ≡ b
all-two m w b p q j = sym (cong w (other-retraction m j)) ∙ cases (other-index m j)
  where
  cases : (s : Bool) → w (other m s) ≡ b
  cases false = p
  cases true = q
all-three : (f : S.Axis → Bool) (b : Bool)
  → f S.x₀ ≡ b → f S.x₁ ≡ b → f S.x₂ ≡ b → (j : S.Axis) → f j ≡ b
all-three f b p q r S.x₀ = p
all-three f b p q r S.x₁ = q
all-three f b p q r S.x₂ = r

CornerLabel FaceLabel : Type
CornerLabel = S.Axis × Bool
FaceLabel = S.Axis × Bool
DartLabel : Type
DartLabel = FaceLabel × Bool
NodeLabel : Type
NodeLabel = CornerLabel ⊎ FaceLabel

corner-to : CornerLabel → Actual.Corner
corner-to (m , b) = (m , edge-signs m b (not b)) , λ { (s , h) →
  not-different b (sym (cong (choose b (not b)) (other-section m true))
    ∙ h (other m true) ∙ sym (h (other m false))
    ∙ cong (choose b (not b)) (other-section m false)) }
corner-from : Actual.Corner → CornerLabel
corner-from ((m , u) , n) = m , u (other m false)
corner-section : (c : CornerLabel) → corner-from (corner-to c) ≡ c
corner-section (S.x₀ , b) = refl
corner-section (S.x₁ , b) = refl
corner-section (S.x₂ , b) = refl
corner-retraction : (c : Actual.Corner) → corner-to (corner-from c) ≡ c
corner-retraction ((m , u) , n) = Σ≡Prop (λ _ → isProp¬ _) (λ i → m , path i)
  where
  second : u (other m true) ≡ not (u (other m false))
  second = other-bit (u (other m false)) (u (other m true))
    (λ p → n (u (other m false) , all-two m u (u (other m false)) refl (sym p)))
  path : edge-signs m (u (other m false)) (not (u (other m false))) ≡ u
  path = cong (edge-signs m (u (other m false))) (sym second) ∙ edge-eta m u

face-to : FaceLabel → Actual.Face
face-to (S.x₀ , b) = (face b (not b) (not b)) , λ { (s , h) → not-different b (h S.x₁ ∙ sym (h S.x₀)) }
face-to (S.x₁ , b) = (face (not b) b (not b)) , λ { (s , h) → not-different b (h S.x₀ ∙ sym (h S.x₁)) }
face-to (S.x₂ , b) = (face (not b) (not b) b) , λ { (s , h) → not-different b (h S.x₀ ∙ sym (h S.x₂)) }

face-from : Actual.Face → FaceLabel
face-from (f , n) with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
... | false | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (n (false , all-three f false p q r))
... | false | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = (S.x₂ , true)
... | false | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = (S.x₁ , true)
... | false | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = (S.x₀ , false)
... | true | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = (S.x₀ , true)
... | true | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = (S.x₁ , false)
... | true | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = (S.x₂ , false)
... | true | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (n (true , all-three f true p q r))

face-retraction : (f : Actual.Face) → face-to (face-from f) ≡ f
face-retraction (f , n) with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
... | false | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (n (false , all-three f false p q r))
... | false | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Σ≡Prop (λ _ → isProp¬ _) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r })
... | false | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Σ≡Prop (λ _ → isProp¬ _) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r })
... | false | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Σ≡Prop (λ _ → isProp¬ _) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r })
... | true | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Σ≡Prop (λ _ → isProp¬ _) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r })
... | true | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Σ≡Prop (λ _ → isProp¬ _) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r })
... | true | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Σ≡Prop (λ _ → isProp¬ _) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r })
... | true | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (n (true , all-three f true p q r))

face-section : (f : FaceLabel) → face-from (face-to f) ≡ f
face-section (S.x₀ , false) = refl
face-section (S.x₀ , true) = refl
face-section (S.x₁ , false) = refl
face-section (S.x₁ , true) = refl
face-section (S.x₂ , false) = refl
face-section (S.x₂ , true) = refl

node-to : NodeLabel → Actual.Node
node-to (inl c) = inl (corner-to c)
node-to (inr f) = inr (face-to f)
node-from : Actual.Node → NodeLabel
node-from (inl c) = inl (corner-from c)
node-from (inr f) = inr (face-from f)
node-section : (v : Actual.Node) → node-to (node-from v) ≡ v
node-section (inl c) = cong inl (corner-retraction c)
node-section (inr f) = cong inr (face-retraction f)
node-retraction : (v : NodeLabel) → node-from (node-to v) ≡ v
node-retraction (inl c) = cong inl (corner-section c)
node-retraction (inr f) = cong inr (face-section f)

dart-to : DartLabel → Actual.Dart
dart-to ((S.x₀ , false) , false) = ((face false true true) , S.x₁) , (λ { (s , h) → not-different false (h (other S.x₁ true) ∙ sym (h (other S.x₁ false))) }) , snd (face-to (S.x₀ , false))
dart-to ((S.x₀ , false) , true) = ((face false true true) , S.x₂) , (λ { (s , h) → not-different false (h (other S.x₂ true) ∙ sym (h (other S.x₂ false))) }) , snd (face-to (S.x₀ , false))
dart-to ((S.x₀ , true) , false) = ((face true false false) , S.x₁) , (λ { (s , h) → not-different true (h (other S.x₁ true) ∙ sym (h (other S.x₁ false))) }) , snd (face-to (S.x₀ , true))
dart-to ((S.x₀ , true) , true) = ((face true false false) , S.x₂) , (λ { (s , h) → not-different true (h (other S.x₂ true) ∙ sym (h (other S.x₂ false))) }) , snd (face-to (S.x₀ , true))
dart-to ((S.x₁ , false) , false) = ((face true false true) , S.x₀) , (λ { (s , h) → not-different false (h (other S.x₀ true) ∙ sym (h (other S.x₀ false))) }) , snd (face-to (S.x₁ , false))
dart-to ((S.x₁ , false) , true) = ((face true false true) , S.x₂) , (λ { (s , h) → not-different false (h (other S.x₂ false) ∙ sym (h (other S.x₂ true))) }) , snd (face-to (S.x₁ , false))
dart-to ((S.x₁ , true) , false) = ((face false true false) , S.x₀) , (λ { (s , h) → not-different true (h (other S.x₀ true) ∙ sym (h (other S.x₀ false))) }) , snd (face-to (S.x₁ , true))
dart-to ((S.x₁ , true) , true) = ((face false true false) , S.x₂) , (λ { (s , h) → not-different true (h (other S.x₂ false) ∙ sym (h (other S.x₂ true))) }) , snd (face-to (S.x₁ , true))
dart-to ((S.x₂ , false) , false) = ((face true true false) , S.x₀) , (λ { (s , h) → not-different false (h (other S.x₀ false) ∙ sym (h (other S.x₀ true))) }) , snd (face-to (S.x₂ , false))
dart-to ((S.x₂ , false) , true) = ((face true true false) , S.x₁) , (λ { (s , h) → not-different false (h (other S.x₁ false) ∙ sym (h (other S.x₁ true))) }) , snd (face-to (S.x₂ , false))
dart-to ((S.x₂ , true) , false) = ((face false false true) , S.x₀) , (λ { (s , h) → not-different true (h (other S.x₀ false) ∙ sym (h (other S.x₀ true))) }) , snd (face-to (S.x₂ , true))
dart-to ((S.x₂ , true) , true) = ((face false false true) , S.x₁) , (λ { (s , h) → not-different true (h (other S.x₁ false) ∙ sym (h (other S.x₁ true))) }) , snd (face-to (S.x₂ , true))

dart-from : Actual.Dart → DartLabel
dart-from ((f , S.x₀) , en , fn) with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
... | false | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (fn (false , all-three f false p q r))
... | false | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = ((S.x₂ , true) , false)
... | false | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = ((S.x₁ , true) , false)
... | false | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (en (true , all-two S.x₀ (λ j → f (fst j)) true q r))
... | true | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (en (false , all-two S.x₀ (λ j → f (fst j)) false q r))
... | true | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = ((S.x₁ , false) , false)
... | true | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = ((S.x₂ , false) , false)
... | true | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (fn (true , all-three f true p q r))
dart-from ((f , S.x₁) , en , fn) with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
... | false | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (fn (false , all-three f false p q r))
... | false | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = ((S.x₂ , true) , true)
... | false | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (en (false , all-two S.x₁ (λ j → f (fst j)) false p r))
... | false | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = ((S.x₀ , false) , false)
... | true | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = ((S.x₀ , true) , false)
... | true | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (en (true , all-two S.x₁ (λ j → f (fst j)) true p r))
... | true | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = ((S.x₂ , false) , true)
... | true | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (fn (true , all-three f true p q r))
dart-from ((f , S.x₂) , en , fn) with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
... | false | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (fn (false , all-three f false p q r))
... | false | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (en (false , all-two S.x₂ (λ j → f (fst j)) false p q))
... | false | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = ((S.x₁ , true) , true)
... | false | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = ((S.x₀ , false) , true)
... | true | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = ((S.x₀ , true) , true)
... | true | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = ((S.x₁ , false) , true)
... | true | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (en (true , all-two S.x₂ (λ j → f (fst j)) true p q))
... | true | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (fn (true , all-three f true p q r))

dart-section : (d : Actual.Dart) → dart-to (dart-from d) ≡ d
dart-section ((f , S.x₀) , en , fn) with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
... | false | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (fn (false , all-three f false p q r))
... | false | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₀) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | false | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₀) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | false | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (en (true , all-two S.x₀ (λ j → f (fst j)) true q r))
... | true | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (en (false , all-two S.x₀ (λ j → f (fst j)) false q r))
... | true | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₀) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | true | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₀) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | true | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (fn (true , all-three f true p q r))
dart-section ((f , S.x₁) , en , fn) with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
... | false | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (fn (false , all-three f false p q r))
... | false | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₁) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | false | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (en (false , all-two S.x₁ (λ j → f (fst j)) false p r))
... | false | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₁) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | true | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₁) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | true | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (en (true , all-two S.x₁ (λ j → f (fst j)) true p r))
... | true | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₁) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | true | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (fn (true , all-three f true p q r))
dart-section ((f , S.x₂) , en , fn) with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
... | false | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (fn (false , all-three f false p q r))
... | false | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (en (false , all-two S.x₂ (λ j → f (fst j)) false p q))
... | false | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₂) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | false | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₂) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | true | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₂) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | true | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) (cong (λ g → g , S.x₂) (funExt λ { S.x₀ → sym p ; S.x₁ → sym q ; S.x₂ → sym r }))
... | true | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = Empty.rec (en (true , all-two S.x₂ (λ j → f (fst j)) true p q))
... | true | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = Empty.rec (fn (true , all-three f true p q r))

dart-retraction : (d : DartLabel) → dart-from (dart-to d) ≡ d
dart-retraction ((S.x₀ , false) , false) = refl
dart-retraction ((S.x₀ , false) , true) = refl
dart-retraction ((S.x₀ , true) , false) = refl
dart-retraction ((S.x₀ , true) , true) = refl
dart-retraction ((S.x₁ , false) , false) = refl
dart-retraction ((S.x₁ , false) , true) = refl
dart-retraction ((S.x₁ , true) , false) = refl
dart-retraction ((S.x₁ , true) , true) = refl
dart-retraction ((S.x₂ , false) , false) = refl
dart-retraction ((S.x₂ , false) , true) = refl
dart-retraction ((S.x₂ , true) , false) = refl
dart-retraction ((S.x₂ , true) , true) = refl

source target : DartLabel → NodeLabel
source ((S.x₀ , false) , false) = inl (S.x₁ , false)
source ((S.x₀ , false) , true) = inl (S.x₂ , false)
source ((S.x₀ , true) , false) = inl (S.x₁ , true)
source ((S.x₀ , true) , true) = inl (S.x₂ , true)
source ((S.x₁ , false) , false) = inl (S.x₀ , false)
source ((S.x₁ , false) , true) = inl (S.x₂ , true)
source ((S.x₁ , true) , false) = inl (S.x₀ , true)
source ((S.x₁ , true) , true) = inl (S.x₂ , false)
source ((S.x₂ , false) , false) = inl (S.x₀ , true)
source ((S.x₂ , false) , true) = inl (S.x₁ , true)
source ((S.x₂ , true) , false) = inl (S.x₀ , false)
source ((S.x₂ , true) , true) = inl (S.x₁ , false)
target (f , t) = inr f

diagram : R.Diagram ℓ-zero
R.Vertices diagram = NodeLabel
R.Edges diagram = DartLabel
R.source diagram = source
R.target diagram = target

source-natural : (d : DartLabel) → node-to (source d) ≡ Actual.source (dart-to d)
source-natural ((S.x₀ , false) , false) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₁ , edge-eta S.x₁ (λ j → (face false true true) (fst j)) i))
source-natural ((S.x₀ , false) , true) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₂ , edge-eta S.x₂ (λ j → (face false true true) (fst j)) i))
source-natural ((S.x₀ , true) , false) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₁ , edge-eta S.x₁ (λ j → (face true false false) (fst j)) i))
source-natural ((S.x₀ , true) , true) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₂ , edge-eta S.x₂ (λ j → (face true false false) (fst j)) i))
source-natural ((S.x₁ , false) , false) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₀ , edge-eta S.x₀ (λ j → (face true false true) (fst j)) i))
source-natural ((S.x₁ , false) , true) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₂ , edge-eta S.x₂ (λ j → (face true false true) (fst j)) i))
source-natural ((S.x₁ , true) , false) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₀ , edge-eta S.x₀ (λ j → (face false true false) (fst j)) i))
source-natural ((S.x₁ , true) , true) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₂ , edge-eta S.x₂ (λ j → (face false true false) (fst j)) i))
source-natural ((S.x₂ , false) , false) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₀ , edge-eta S.x₀ (λ j → (face true true false) (fst j)) i))
source-natural ((S.x₂ , false) , true) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₁ , edge-eta S.x₁ (λ j → (face true true false) (fst j)) i))
source-natural ((S.x₂ , true) , false) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₀ , edge-eta S.x₀ (λ j → (face false false true) (fst j)) i))
source-natural ((S.x₂ , true) , true) = cong inl (Σ≡Prop (λ _ → isProp¬ _) (λ i → S.x₁ , edge-eta S.x₁ (λ j → (face false false true) (fst j)) i))

target-natural : (d : DartLabel) → node-to (target d) ≡ Actual.target (dart-to d)
target-natural ((S.x₀ , false) , false) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₀ , false) , true) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₀ , true) , false) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₀ , true) , true) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₁ , false) , false) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₁ , false) , true) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₁ , true) , false) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₁ , true) , true) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₂ , false) , false) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₂ , false) , true) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₂ , true) , false) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
target-natural ((S.x₂ , true) , true) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)

module Cells = R.Relabel diagram Actual.diagram
  (isoToEquiv (iso node-to node-from node-section node-retraction))
  (isoToEquiv (iso dart-to dart-from dart-section dart-retraction)) source-natural target-natural

cycle-node : NodeLabel → C.Dodecagon.Node
cycle-node (inl (S.x₀ , false)) = inl (inl C.z)
cycle-node (inl (S.x₂ , true)) = inl (inr C.z)
cycle-node (inl (S.x₁ , true)) = inl (inl C.o)
cycle-node (inl (S.x₀ , true)) = inl (inr C.o)
cycle-node (inl (S.x₂ , false)) = inl (inl C.t)
cycle-node (inl (S.x₁ , false)) = inl (inr C.t)
cycle-node (inr (S.x₁ , false)) = inr (C.z , false)
cycle-node (inr (S.x₀ , true)) = inr (C.z , true)
cycle-node (inr (S.x₂ , false)) = inr (C.o , false)
cycle-node (inr (S.x₁ , true)) = inr (C.o , true)
cycle-node (inr (S.x₀ , false)) = inr (C.t , false)
cycle-node (inr (S.x₂ , true)) = inr (C.t , true)

uncycle-node : C.Dodecagon.Node → NodeLabel
uncycle-node (inl (inl C.z)) = inl (S.x₀ , false)
uncycle-node (inl (inr C.z)) = inl (S.x₂ , true)
uncycle-node (inl (inl C.o)) = inl (S.x₁ , true)
uncycle-node (inl (inr C.o)) = inl (S.x₀ , true)
uncycle-node (inl (inl C.t)) = inl (S.x₂ , false)
uncycle-node (inl (inr C.t)) = inl (S.x₁ , false)
uncycle-node (inr (C.z , false)) = inr (S.x₁ , false)
uncycle-node (inr (C.z , true)) = inr (S.x₀ , true)
uncycle-node (inr (C.o , false)) = inr (S.x₂ , false)
uncycle-node (inr (C.o , true)) = inr (S.x₁ , true)
uncycle-node (inr (C.t , false)) = inr (S.x₀ , false)
uncycle-node (inr (C.t , true)) = inr (S.x₂ , true)

cycle-node-section : (v : C.Dodecagon.Node) → cycle-node (uncycle-node v) ≡ v
cycle-node-section (inl (inl C.z)) = refl
cycle-node-section (inl (inr C.z)) = refl
cycle-node-section (inl (inl C.o)) = refl
cycle-node-section (inl (inr C.o)) = refl
cycle-node-section (inl (inl C.t)) = refl
cycle-node-section (inl (inr C.t)) = refl
cycle-node-section (inr (C.z , false)) = refl
cycle-node-section (inr (C.z , true)) = refl
cycle-node-section (inr (C.o , false)) = refl
cycle-node-section (inr (C.o , true)) = refl
cycle-node-section (inr (C.t , false)) = refl
cycle-node-section (inr (C.t , true)) = refl

cycle-node-retraction : (v : NodeLabel) → uncycle-node (cycle-node v) ≡ v
cycle-node-retraction (inl (S.x₀ , false)) = refl
cycle-node-retraction (inl (S.x₂ , true)) = refl
cycle-node-retraction (inl (S.x₁ , true)) = refl
cycle-node-retraction (inl (S.x₀ , true)) = refl
cycle-node-retraction (inl (S.x₂ , false)) = refl
cycle-node-retraction (inl (S.x₁ , false)) = refl
cycle-node-retraction (inr (S.x₁ , false)) = refl
cycle-node-retraction (inr (S.x₀ , true)) = refl
cycle-node-retraction (inr (S.x₂ , false)) = refl
cycle-node-retraction (inr (S.x₁ , true)) = refl
cycle-node-retraction (inr (S.x₀ , false)) = refl
cycle-node-retraction (inr (S.x₂ , true)) = refl

cycle-dart : DartLabel → C.Dodecagon.Dart
cycle-dart ((S.x₀ , false) , false) = ((C.t , false) , true)
cycle-dart ((S.x₀ , false) , true) = ((C.t , false) , false)
cycle-dart ((S.x₀ , true) , false) = ((C.z , true) , false)
cycle-dart ((S.x₀ , true) , true) = ((C.z , true) , true)
cycle-dart ((S.x₁ , false) , false) = ((C.z , false) , false)
cycle-dart ((S.x₁ , false) , true) = ((C.z , false) , true)
cycle-dart ((S.x₁ , true) , false) = ((C.o , true) , true)
cycle-dart ((S.x₁ , true) , true) = ((C.o , true) , false)
cycle-dart ((S.x₂ , false) , false) = ((C.o , false) , true)
cycle-dart ((S.x₂ , false) , true) = ((C.o , false) , false)
cycle-dart ((S.x₂ , true) , false) = ((C.t , true) , false)
cycle-dart ((S.x₂ , true) , true) = ((C.t , true) , true)

uncycle-dart : C.Dodecagon.Dart → DartLabel
uncycle-dart ((C.t , false) , true) = ((S.x₀ , false) , false)
uncycle-dart ((C.t , false) , false) = ((S.x₀ , false) , true)
uncycle-dart ((C.z , true) , false) = ((S.x₀ , true) , false)
uncycle-dart ((C.z , true) , true) = ((S.x₀ , true) , true)
uncycle-dart ((C.z , false) , false) = ((S.x₁ , false) , false)
uncycle-dart ((C.z , false) , true) = ((S.x₁ , false) , true)
uncycle-dart ((C.o , true) , true) = ((S.x₁ , true) , false)
uncycle-dart ((C.o , true) , false) = ((S.x₁ , true) , true)
uncycle-dart ((C.o , false) , true) = ((S.x₂ , false) , false)
uncycle-dart ((C.o , false) , false) = ((S.x₂ , false) , true)
uncycle-dart ((C.t , true) , false) = ((S.x₂ , true) , false)
uncycle-dart ((C.t , true) , true) = ((S.x₂ , true) , true)

cycle-dart-section : (d : C.Dodecagon.Dart) → cycle-dart (uncycle-dart d) ≡ d
cycle-dart-section ((C.t , false) , true) = refl
cycle-dart-section ((C.t , false) , false) = refl
cycle-dart-section ((C.z , true) , false) = refl
cycle-dart-section ((C.z , true) , true) = refl
cycle-dart-section ((C.z , false) , false) = refl
cycle-dart-section ((C.z , false) , true) = refl
cycle-dart-section ((C.o , true) , true) = refl
cycle-dart-section ((C.o , true) , false) = refl
cycle-dart-section ((C.o , false) , true) = refl
cycle-dart-section ((C.o , false) , false) = refl
cycle-dart-section ((C.t , true) , false) = refl
cycle-dart-section ((C.t , true) , true) = refl

cycle-dart-retraction : (d : DartLabel) → uncycle-dart (cycle-dart d) ≡ d
cycle-dart-retraction ((S.x₀ , false) , false) = refl
cycle-dart-retraction ((S.x₀ , false) , true) = refl
cycle-dart-retraction ((S.x₀ , true) , false) = refl
cycle-dart-retraction ((S.x₀ , true) , true) = refl
cycle-dart-retraction ((S.x₁ , false) , false) = refl
cycle-dart-retraction ((S.x₁ , false) , true) = refl
cycle-dart-retraction ((S.x₁ , true) , false) = refl
cycle-dart-retraction ((S.x₁ , true) , true) = refl
cycle-dart-retraction ((S.x₂ , false) , false) = refl
cycle-dart-retraction ((S.x₂ , false) , true) = refl
cycle-dart-retraction ((S.x₂ , true) , false) = refl
cycle-dart-retraction ((S.x₂ , true) , true) = refl

cycle-source : (d : DartLabel) → cycle-node (source d) ≡ C.Dodecagon.source (cycle-dart d)
cycle-source ((S.x₀ , false) , false) = refl
cycle-source ((S.x₀ , false) , true) = refl
cycle-source ((S.x₀ , true) , false) = refl
cycle-source ((S.x₀ , true) , true) = refl
cycle-source ((S.x₁ , false) , false) = refl
cycle-source ((S.x₁ , false) , true) = refl
cycle-source ((S.x₁ , true) , false) = refl
cycle-source ((S.x₁ , true) , true) = refl
cycle-source ((S.x₂ , false) , false) = refl
cycle-source ((S.x₂ , false) , true) = refl
cycle-source ((S.x₂ , true) , false) = refl
cycle-source ((S.x₂ , true) , true) = refl

cycle-target : (d : DartLabel) → cycle-node (target d) ≡ C.Dodecagon.target (cycle-dart d)
cycle-target ((S.x₀ , false) , false) = refl
cycle-target ((S.x₀ , false) , true) = refl
cycle-target ((S.x₀ , true) , false) = refl
cycle-target ((S.x₀ , true) , true) = refl
cycle-target ((S.x₁ , false) , false) = refl
cycle-target ((S.x₁ , false) , true) = refl
cycle-target ((S.x₁ , true) , false) = refl
cycle-target ((S.x₁ , true) , true) = refl
cycle-target ((S.x₂ , false) , false) = refl
cycle-target ((S.x₂ , false) , true) = refl
cycle-target ((S.x₂ , true) , false) = refl
cycle-target ((S.x₂ , true) , true) = refl

module Cycle = R.Relabel diagram C.Dodecagon.diagram
  (isoToEquiv (iso cycle-node uncycle-node cycle-node-section cycle-node-retraction))
  (isoToEquiv (iso cycle-dart uncycle-dart cycle-dart-section cycle-dart-retraction)) cycle-source cycle-target

abstract
  actual-hexagon-circle : Actual.Polygon ≃ Circle.S¹
  actual-hexagon-circle = compEquiv (invEquiv Cells.equivalence)
    (compEquiv Cycle.equivalence C.dodecagon-circle)
