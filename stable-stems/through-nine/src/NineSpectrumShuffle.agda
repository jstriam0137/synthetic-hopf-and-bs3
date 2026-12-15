{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSpectrumShuffle where

-- For compatible choices the two adjacent brackets give opposite
-- composites. On the common middle composite use the same nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; cong-∙; symDistr)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere'≡; invSphere')
open import Cubical.HITs.Susp using (north; south; merid; invSusp)
import Cubical.HITs.Pushout as P
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (-Π; -π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import SuspendedClasses using (pointed)
import StemSeven.EtaPre as Pre
import Toda

module At {ℓ m n : ℕ} {B D : Pointed₀} (f : B →∙ D)
  (g : S₊∙ (suc ℓ) →∙ B) (h : S₊∙ (suc m) →∙ S₊∙ (suc ℓ))
  (k : S₊∙ (suc n) →∙ S₊∙ (suc m)) where
  module L = Toda.Triple f g h
  module R = Toda.Triple g h k

  module With (p : L.Left) (q : R.Left) (r : R.Right) where
    private
      a = pt (S₊∙ (suc ℓ))
      X = S₊∙ (suc (suc n))
      left : X →∙ D
      left = (L.extension p ∘∙ L.coextension q) ∘∙ Pre.With.straight k
      right : X →∙ D
      right = f ∘∙ (R.extension q ∘∙ R.coextension r)

      P₀ : (x : S₊ (suc ℓ)) → pt D ≡ fst f (fst g x)
      P₀ x = sym (cong (λ u → fst u x) p)

      Q₀ : (x : S₊ (suc n)) → fst g (fst h (fst k x)) ≡ pt B
      Q₀ x = cong (λ u → fst u (fst k x)) q

      R₀ : (x : S₊ (suc n)) → fst h (fst k x) ≡ a
      R₀ x = cong (λ u → fst u x) r

      F : S₊ (suc ℓ) → typ D
      F y = fst f (fst g y)

      abstract
        -- Slide the endpoint of P₀ along R₀. The remaining two
        -- paths are precisely the reversed meridian of the other bracket.
        slide : (x : S₊ (suc n)) → cong (fst left) (merid x) ≡
          P₀ a ∙ sym (cong (fst right) (merid x))
        slide x =
            cong-∙ (fst (L.extension p)) (P.push (fst h (fst k x)))
              (cong (P.inr {f = λ _ → tt} {g = fst g}) (Q₀ x))
          ∙ cong (_∙ cong (fst f) (Q₀ x)) move
          ∙ sym (assoc (P₀ a) (sym (cong F (R₀ x))) (cong (fst f) (Q₀ x)))
          ∙ cong (P₀ a ∙_) (sym reverse)
          where
          move : P₀ (fst h (fst k x)) ≡ P₀ a ∙ sym (cong F (R₀ x))
          move = rUnit _ ∙ (λ i → P₀ (R₀ x i) ∙ (λ j → F (R₀ x (i ∧ ~ j))))
          reverse : sym (cong (fst right) (merid x)) ≡
            sym (cong F (R₀ x)) ∙ cong (fst f) (Q₀ x)
          reverse = cong sym (cong-∙ (λ t → fst f (fst (R.extension q) t)) (P.push (fst k x))
            (cong (P.inr {f = λ _ → tt} {g = fst h}) (R₀ x)))
            ∙ symDistr (sym (cong (fst f) (Q₀ x))) (cong F (R₀ x))

      compare : (x : typ X) → fst left x ≡ fst right (invSusp x)
      compare north = P₀ a
      compare south = refl
      compare (merid x i) j = square j i
        where
        u = sym (cong (fst right) (merid x))
        square : PathP (λ t → P₀ a t ≡ fst f (pt B)) (cong (fst left) (merid x)) u
        square = subst (λ v → PathP (λ t → P₀ a t ≡ fst f (pt B)) v u)
          (sym (slide x)) (symP (compPath-filler' (P₀ a) u))

      inverse : (x : typ X) → fst (-Π right) x ≡ fst right (invSphere' x)
      inverse north = refl
      inverse south = refl
      inverse (merid x i) = refl

    abstract
      shuffle : isConnected 3 (typ D) →
        ST.map (_∘∙ suspMap n k) (L.value p q) ≡ -π' (suc n) (ST.map (f ∘∙_) (R.value q r))
      shuffle con = cong ∣_∣₂ (cong ((L.extension p ∘∙ L.coextension q) ∘∙_) (sym (Pre.With.to-normal k)))
        ∙ pointed con left (-Π right) (funExt λ x → compare x
          ∙ cong (fst right) (sym (invSphere'≡ x)) ∙ sym (inverse x))

  -- Having a member of the left bracket and a singleton right
  -- bracket suffices. All choices remain under truncation.
  abstract
    on-classes : isConnected 3 (typ D) → (x : L.Target) (z : R.Target)
      → L.InBracket x → PT.∥ R.Right ∥₁
      → ((q : R.Left) (r : R.Right) → R.value q r ≡ z)
      → ST.map (_∘∙ suspMap n k) x ≡ -π' (suc n) (ST.map (f ∘∙_) z)
    on-classes conn x z a b same = PT.rec2 (ST.squash₂ _ _)
      (λ { (p , q , e) r → cong (ST.map (_∘∙ suspMap n k)) (sym e)
        ∙ With.shuffle p q r conn ∙ cong (-π' (suc n)) (cong (ST.map (f ∘∙_)) (same q r)) }) a b
