{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyCalibratedRoot where

-- A calibration allows a realization, a corrected fifth observation
-- and the desired reading in H⁶³(D). Equality is tested on actual maps.
-- Only the resulting class on γ is selected, with no choice of tower.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T

private module CalibratedChoice where
  -- A connected family of tests determines a point of a set. It suffices
  -- to give a local reading, to realize every reading and to show that
  -- all admissible readings determine the same point in a fixed fibre.
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  import ConnectedChoice

  module Two {X : Type₀} (shift : X → X) where
    -- In a two-point fibre the agreement of calibrated readings can be
    -- checked at a single auxiliary point.
    abstract
      compare : (x y z w : X) → (x ≡ z) ⊎ (x ≡ shift z) → (y ≡ w) ⊎ (y ≡ shift w) →
        z ≡ w → (z ≡ x → w ≡ y) → (w ≡ y → z ≡ x) → x ≡ y
      compare x y z w (inl a) _ e f g = a ∙ e ∙ f (sym a)
      compare x y z w (inr _) (inl b) e f g = sym (g (sym b)) ∙ e ∙ sym b
      compare x y z w (inr a) (inr b) e f g = a ∙ cong shift e ∙ sym b

  module On {ℓ : Level} {I : Type ℓ} {X Label : Type₀}
    (inhabited : T.∥ I ∥₁)
    (connected : (s t : I) → T.∥ s ≡ t ∥₁)
    (set : isSet X)
    (Test : I → Type₀)
    (Branch : (t : I) → Test t → Type₀)
    (read : (t : I) (i : Test t) → Branch t i → Label)
    (tag : (t : I) (i : Test t) → Branch t i → X)
    (realize : (t : I) (i : Test t) (y : Label) → T.∥ Σ[ b ∈ Branch t i ] read t i b ≡ y ∥₁)
    (admit : (t : I) → Test t → Label → Type₀) where

    module At (t : I) where
      Calibrated = Σ[ i ∈ Test t ] Σ[ y ∈ Label ] admit t i y

      Coherent = (i j : Test t) (b : Branch t i) (c : Branch t j) →
        admit t i (read t i b) → admit t j (read t j c) → tag t i b ≡ tag t j c

      Chosen : X → Type₀
      Chosen x = T.∥ Σ[ i ∈ Test t ] Σ[ b ∈ Branch t i ] admit t i (read t i b) × (tag t i b ≡ x) ∥₁

      abstract
        hit : T.∥ Calibrated ∥₁ → T.∥ Σ[ x ∈ X ] Chosen x ∥₁
        hit = T.rec T.squash₁ (λ { (i , y , a) → T.map
          (λ { (b , p) → tag t i b , T.∣ i , b , subst (admit t i) (sym p) a , refl ∣₁ })
          (realize t i y) })

        unique : Coherent → (x y : X) → Chosen x → Chosen y → x ≡ y
        unique u x y = T.rec2 (set _ _) λ { (i , b , p , g) (j , c , q , h) →
          sym g ∙ u i j b c p q ∙ h }

    module With (exists : (t : I) → T.∥ At.Calibrated t ∥₁) (same : (t : I) → At.Coherent t) where
      private
        module C = ConnectedChoice.Family inhabited connected set At.Chosen (λ _ _ → T.squash₁)
          using (Holds; on; select)

        abstract
          singleton : isContr (Σ[ x ∈ X ] C.Holds x)
          singleton = C.select (λ t → At.unique t (same t)) (T.rec T.squash₁
            (λ t → T.map (λ { (x , m) → x , T.∣ t , m ∣₁ }) (At.hit t (exists t))) inhabited)

      point : X
      point = fst (fst singleton)

      abstract
        realizes : (t : I) → At.Chosen t point
        realizes t = C.on t point (snd (fst singleton))

        satisfies : (P : X → Type₀) → ((x : X) → isProp (P x)) →
          ((t : I) (i : Test t) (b : Branch t i) → P (tag t i b)) → P point
        satisfies P prop marked = T.rec (prop point) (λ t → T.rec (prop point)
          (λ { (i , b , _ , p) → subst P p (marked t i b) }) (realizes t)) inhabited

open import Cubical.Algebra.Group.Base using (GroupStr)
open import StableTower using (T₁₂; exists₁₂)
open import DyadicPowers using (dyadic)
open import KappaNuSquare using (X; κν²)
open import TwentyChosenHalf using (half)
import TwentyChosenHalf
import StableTowerUniqueness

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import DyadicScale using (doubles)
open import TwentyRelativeSelection using (Line)
import TwentyRelativeSelection as Select

module Over (t : T₁₂) where
  open Select.Over t using (module At)
  open Select.Over t public using (Test)
  Branch : Test → Type₀
  Branch i = At.Branch (fst i)

  read : (i : Test) → Branch i → Line
  read i = At.read (fst i) (snd (snd i))

  tag : (i : Test) → Branch i → fst X
  tag i = At.tag (fst i)

  abstract
    realize : (i : Test) (y : Line) → T.∥ Σ[ b ∈ Branch i ] read i b ≡ y ∥₁
    realize i y = T.map (λ { (z , p , _) → z , p }) (snd (At.With.choose (fst i) (snd (snd i)) (fst (snd i)) y))

    same : (i : Test) (b c : Branch i) → tag i b ≡ tag i c → read i b ≡ read i c
    same i = At.With.same (fst i) (snd (snd i))

    separate : (i : Test) (b c : Branch i) → read i b ≡ read i c → tag i b ≡ tag i c
    separate i = At.R.equal (fst i) (snd (snd i))

    double : (i : Test) (b : Branch i) → dyadic X 1 (tag i b) ≡ half
    double i b = snd (snd (fst b))

Calibration : Type₁
Calibration = (t : T₁₂) → Over.Test t → Line → Type₀

module Given (admit : Calibration) where
  private module G = GroupStr (snd X)
  module C = CalibratedChoice.On {I = T₁₂} {X = fst X} {Label = Line}
    exists₁₂ StableTowerUniqueness.step₁₂ G.is-set
    Over.Test Over.Branch Over.read Over.tag Over.realize admit
  module On (t : T₁₂) where
    open Over t
    open C.At t public using (Calibrated; Coherent; Chosen; hit; unique)

    Reference = (i j : Test) (b : Branch i) (c : Branch j) →
      admit t i (read i b) → admit t j (read j c) →
      T.∥ Σ[ w ∈ Branch j ] (tag i b ≡ tag j w) × (read j w ≡ read j c) ∥₁

    abstract
      coherent : Reference → Coherent
      coherent ref i j b c u v = T.rec (G.is-set _ _)
        (λ { (w , e , a) → e ∙ separate j w c a }) (ref i j b c u v)

  module With (exists : (t : T₁₂) → T.∥ On.Calibrated t ∥₁) (same : (t : T₁₂) → On.Coherent t) where
    module A = C.With exists same
    open A public using (realizes) renaming (point to generator)

    abstract
      double : dyadic X 1 generator ≡ half
      double = A.satisfies (λ x → dyadic X 1 x ≡ half) (λ _ → G.is-set _ _) Over.double

      fourth : dyadic X 2 generator ≡ κν²
      fourth = cong (dyadic X 1) double ∙ TwentyChosenHalf.double

    root : Σ[ x ∈ fst X ] pos 2 ℤ[ X ]· x ≡ half
    root = generator , sym (doubles X 1 generator) ∙ double
